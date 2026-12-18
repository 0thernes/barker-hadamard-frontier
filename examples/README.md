<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Examples (`examples/`)

Runnable, self-contained demonstrations of `barker-hadamard-frontier` with zero external services or secrets required.

## `quickstart_demo.py`
Validates all eight canonical Barker witnesses ($n \in \{1,2,3,4,5,7,11,13\}$), odd-length Turyn–Storer / Schmidt–Willms run decompositions, $n = 4$ Circulant Hadamard 2-coset balance (`T1f`) & quotient folding (`T1g`), and the $n = 15$ adversarial threshold-sharpness witness ($\max |C_k| = 2$):

```bash
PYTHONPATH=src:. python examples/quickstart_demo.py
```

## `hadamard16.py`

```bash
PYTHONPATH=src:. python examples/hadamard16.py
```

Which rows of [Sloane’s five order-16 matrices](https://neilsloane.com/hadamard/) have the smallest aperiodic sidelobe energy $E=\sum_{k=1}^{15}C_k^2$? In the published column order, Had.16.3 has three minimizers (rows 10, 13 and 15, counting from zero). Their merit factor $128/E=16/15$ is $31/15$ times the best Sylvester value $16/31$. Had.16.2 ties Had.16.3 and Had.16.4 reaches $16/11$. Permuting columns can change these numbers.

For the degree-15 Littlewood polynomial $P$ with those row entries as coefficients, Parseval gives $\|P\|_4^4/256=1+E/128$ with normalized circle measure. This gives a lower bound on $\|P\|_\infty^4/256$ in the flatness question of [Erdős 1150](https://www.erdosproblems.com/1150).

The same 8,008 six-element sets arise in two checks.

- In [Qianghao Wu’s six-column comparison](https://github.com/KenWuqianghao/kenwu-lab/tree/colt-hadamard-boosting-gap-v1/results/colt-hadamard-boosting-gap), drop row zero and minimize the largest absolute row sum over probability weights on the selected columns. The script certifies each peak by matching pairs of columns and prints its negative on $S=(0,1,2,4,8,15)$. Sylvester gives $-1/3$ and Had.16.3 gives $-3/7$.
- For a perfect sign word the square sum law gives six minus signs up to negation. Exactly the 448 sets attaining the Sylvester peak $1/3$ give zero autocorrelation at every nonzero binary (XOR) shift. None work for cyclic shifts modulo 16, agreeing with `T1h`.
