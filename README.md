# Resolution of the Gioan, Sol, and Subsol Conjectures on Simplex Orientations from Coordinate Orderings

Author: Lluis Eriksson

Complete unconditional resolution across all dimensions $d \ge 1$ ($n = d + 1 \ge 2$) of Conjectures 1 and 2 of Emeric Gioan, Kevin Sol, and Gerard Subsol (*Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, `arXiv:1602.01641`, 2016; preliminary version CCCG 2011):

1. **Conjecture 1 proved in all dimensions $d \ge 1$ (Theorem 2.1):** Via an exact adjacent-gap multilinear expansion of $\det(M_{\mathcal{E},\mathcal{B}})$, a linear ordering configuration $\mathcal{C}$ is fixed if and only if all nonzero $(0,1)$ cut-matrix determinants $c_{\mathcal{C}}(t)$ ($t \in \{1,\dots,d\}^d$) share a common strict sign, which is equivalent to $\mathcal{C}$ being formally fixed.
2. **Conjecture 2 disproved in all dimensions $d \ge 4$ (Theorem 3.2):** Sharp dimension threshold $d \le 3$ (true) versus $d \ge 4$ (false), via the explicit cycle-contraction infinite family $\mathcal{C}_d$ ($d = m+4 \ge 4$) whose every cut determinant reduces by Schur complement to $\{0,1,2,3\}$ with witness $+1$.
3. **Exact projection spectrum of $\mathcal{C}_d$ (Theorem 4.1):** Exactly $2d+2$ out of $d(d+1)$ induced $(d-1)$-dimensional projections are fixed (at most $3$ per vertex) and all remaining $d^2-d-2$ are non-fixed.
4. **Exhaustive dimension-4 classification (Theorem 5.1):** Across all $5{,}097$ equivalence classes in dimension $d=4$ (OEIS A201973), exactly $36$ are fixed ($19$ expansion-fixed, $17$ Conjecture 2 counterexamples), $\mathcal{C}_4$ is the unique fixed class attaining $10/20$ fixed projections, and $5$ non-fixed classes (witnessed by $\mathcal{N}_4$) have all $8$ extreme projections fixed.

## Reproducing All Five Verification Layers

```bash
./check.sh
```

Or step by step:

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -v -W error tests/
python3 scripts/make_figures.py
python3 scripts/check_tex_parity.py
(cd lean && lake build --wfail && lake env lean AuditAxioms.lean)
sha256sum --check SHA256SUMS
```
