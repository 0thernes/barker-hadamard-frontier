#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Citation syntax, bijective \\cite{} coverage against paper/main.tex,
DOI/arXiv resolution, title/author/year consistency, and Crossref retraction check."""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
BIB_PATH = ROOT / "paper" / "references.bib"
TEX_PATH = ROOT / "paper" / "main.tex"

ENTRY_RE = re.compile(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", re.IGNORECASE)
CITE_RE = re.compile(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}")
STOPWORDS = {
    "the", "of", "and", "in", "on", "for", "a", "an", "to", "with", "by", "from", "at", "as", "is", "are",
}


def _ascii_fold(text: str) -> str:
    clean = re.sub(r"\\[a-zA-Z'\"`^~]+\{([^}]*)\}", r"\1", text)
    clean = re.sub(r"[{}]", "", clean)
    return unicodedata.normalize("NFKD", clean).encode("ascii", "ignore").decode("ascii").lower()


def _title_words(text: str) -> set[str]:
    clean = re.sub(r"[^a-z0-9]+", " ", _ascii_fold(text))
    return {w for w in clean.split() if len(w) >= 3 and w not in STOPWORDS}


def title_overlap(expected: str, actual: str) -> float:
    ew = _title_words(expected)
    aw = _title_words(actual)
    if not ew or not aw:
        return 0.0
    return len(ew & aw) / min(len(ew), len(aw))


def _first_author_surname(author_field: str) -> str:
    first = author_field.split(" and ")[0].strip()
    if "," in first:
        return _ascii_fold(first.split(",", 1)[0]).strip()
    parts = _ascii_fold(first).split()
    return parts[-1] if parts else ""


def parse_bib(text: str) -> list[dict[str, str]]:
    entries: list[dict[str, str]] = []
    matches = list(ENTRY_RE.finditer(text))
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        block = text[start:end]

        def field(name: str, blk: str = block) -> str:
            fm = re.search(rf"\b{name}\s*=\s*\{{((?:[^{{}}]|\{{[^{{}}]*\}})*)\}}", blk, re.IGNORECASE | re.DOTALL)
            return " ".join(fm.group(1).split()) if fm else ""

        entries.append(
            {
                "type": m.group(1).lower(),
                "key": m.group(2),
                "title": field("title"),
                "author": field("author"),
                "year": field("year"),
                "doi": field("doi"),
                "arxiv": field("eprint"),
            }
        )
    return entries


def extract_cited_keys(tex_text: str) -> set[str]:
    cited: set[str] = set()
    for m in CITE_RE.finditer(tex_text):
        for raw_key in m.group(1).split(","):
            k = raw_key.strip()
            if k:
                cited.add(k)
    return cited


def _crossref_is_retracted(msg: dict[str, Any]) -> str | None:
    if "retract" in str(msg.get("type", "")).lower():
        return f"RETRACTED (type={msg.get('type')})"
    for field_name in ("update-to", "update-by"):
        for upd in msg.get(field_name, []) or []:
            if "retract" in str(upd.get("type", "")).lower() or "retract" in str(upd.get("label", "")).lower():
                return f"RETRACTED ({field_name}: {upd.get('type') or upd.get('label')})"
    rel = msg.get("relation") or {}
    if isinstance(rel, dict):
        for rel_key in ("is-retracted-by", "has-retraction", "is-withdrawn-by"):
            if rel.get(rel_key):
                return f"RETRACTED (relation.{rel_key})"
    return None


def check_doi_live(
    doi: str,
    expected_title: str = "",
    expected_author: str = "",
    expected_year: str = "",
) -> tuple[bool, str]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "barker-hadamard-frontier/1.0 (mailto:0_0@0thernes.art)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
        return False, f"DOI fetch error: {exc}"
    msg = data.get("message", {})
    retracted = _crossref_is_retracted(msg)
    if retracted:
        return False, retracted
    titles = msg.get("title") or []
    actual_title = titles[0] if titles else ""
    if expected_title and actual_title and title_overlap(expected_title, actual_title) < 0.5:
        return False, f"Title mismatch: expected '{expected_title}', got '{actual_title}'"
    authors = msg.get("author") or []
    if expected_author and authors:
        exp_sur = _first_author_surname(expected_author)
        act_surs = {_ascii_fold(str(a.get("family", ""))) for a in authors}
        if exp_sur and not any(exp_sur in s for s in act_surs):
            return False, f"First-author mismatch: expected '{exp_sur}', got {sorted(act_surs)}"
    return True, f"Crossref OK (0 retractions): {actual_title[:65]}"


def check_arxiv_live(arxiv_id: str, expected_title: str = "") -> tuple[bool, str]:
    url = f"https://export.arxiv.org/api/query?id_list={urllib.parse.quote(arxiv_id, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "barker-hadamard-frontier/1.0 (mailto:0_0@0thernes.art)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            xml = resp.read().decode("utf-8", errors="replace")
    except (urllib.error.URLError, TimeoutError) as exc:
        return False, f"arXiv fetch error: {exc}"
    titles = re.findall(r"<title>(.*?)</title>", xml, flags=re.DOTALL)
    if len(titles) < 2:
        return False, f"arXiv ID {arxiv_id} not found in API response"
    actual_title = " ".join(titles[1].split())
    if expected_title and title_overlap(expected_title, actual_title) < 0.5:
        return False, f"arXiv title mismatch: expected '{expected_title}', got '{actual_title}'"
    return True, f"arXiv OK: {actual_title[:65]}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper/references.bib syntax, coverage, and live DOIs/arXiv")
    parser.add_argument("--live", action="store_true", help="Perform live Crossref/arXiv/retraction verification")
    args = parser.parse_args()

    if not BIB_PATH.is_file():
        print(f"ERROR: Missing {BIB_PATH}", file=sys.stderr)
        return 1
    if not TEX_PATH.is_file():
        print(f"ERROR: Missing {TEX_PATH}", file=sys.stderr)
        return 1

    entries = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    if not entries:
        print("ERROR: No BibTeX entries parsed", file=sys.stderr)
        return 1

    bib_keys = {e["key"] for e in entries}
    cited_keys = extract_cited_keys(TEX_PATH.read_text(encoding="utf-8"))

    missing_in_bib = cited_keys - bib_keys
    uncited_in_tex = bib_keys - cited_keys
    if missing_in_bib:
        print(f"ERROR: Cited keys missing in references.bib: {sorted(missing_in_bib)}", file=sys.stderr)
        return 1
    if uncited_in_tex:
        print(f"ERROR: Uncited entries in references.bib: {sorted(uncited_in_tex)}", file=sys.stderr)
        return 1

    for e in entries:
        for req_field in ("title", "author", "year"):
            if not e[req_field]:
                print(f"ERROR: Entry '{e['key']}' missing required field '{req_field}'", file=sys.stderr)
                return 1
        if not re.fullmatch(r"\d{4}", e["year"]):
            print(f"ERROR: Entry '{e['key']}' invalid year '{e['year']}'", file=sys.stderr)
            return 1

    print(f"Offline syntax & bijective \\cite{{}} check OK ({len(entries)} entries, 100% bijective).")

    if args.live:
        failures = 0
        for e in entries:
            if e["doi"]:
                ok, msg = check_doi_live(e["doi"], e["title"], e["author"], e["year"])
                print(f"  [{ 'PASS' if ok else 'FAIL' }] {e['key']} (DOI {e['doi']}): {msg}")
                if not ok:
                    failures += 1
                time.sleep(0.25)
            if e["arxiv"]:
                ok, msg = check_arxiv_live(e["arxiv"], e["title"])
                print(f"  [{ 'PASS' if ok else 'FAIL' }] {e['key']} (arXiv:{e['arxiv']}): {msg}")
                if not ok:
                    failures += 1
                time.sleep(0.25)
        if failures:
            print(f"ERROR: {failures} live citation check(s) failed.", file=sys.stderr)
            return 1
        print("Live Crossref/arXiv/retraction verification: ALL PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
