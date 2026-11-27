<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Examples (`examples/`)

Runnable, self-contained demonstrations of `barker-hadamard-frontier` with zero external services or secrets required.

## `quickstart_demo.py`
Validates all eight canonical Barker witnesses ($n \in \{1,2,3,4,5,7,11,13\}$), odd-length Turyn–Storer / Schmidt–Willms run decompositions, $n = 4$ Circulant Hadamard 2-coset balance (`T1f`) & quotient folding (`T1g`), and the $n = 15$ adversarial threshold-sharpness witness ($\max |C_k| = 2$):

```bash
PYTHONPATH=src:. python examples/quickstart_demo.py
```
