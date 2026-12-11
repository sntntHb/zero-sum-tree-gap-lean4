# Unbounded Zero-Sum vs. 2-Color Ramsey Separation for Subdivided Stars (`arXiv:2608.01206`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR](https://img.shields.io/badge/unsolved--science-PR_%234793-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4793)
[![Verify Lean 4](https://github.com/sntntHb/zero-sum-tree-gap-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/zero-sum-tree-gap-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076124.svg)](https://doi.org/10.5281/zenodo.25076124)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) proof of an **unbounded zero-sum vs. 2-color Ramsey separation** for subdivided stars $T_{a,b}$, quantitatively strengthening Theorem 1.6 of Chi, He, and Sun, *On three open problems in zero-sum Ramsey numbers* (`arXiv:2608.01206`, `ARXM-30162`).

## Main Results

1. **Multi-Apex Zero-Sum Lower Bound (`ZeroSumTreeGap.zeroSum_lower_bound`):** For all $b \ge 5$, $a > b$, and $6k \le b + 1$, $R(T_{a,b}, \mathbb{Z}_{a+b}) \ge 2a - 1 + k$ (yielding $2a - 1 + \lfloor (b+1)/6 \rfloor$ at $k = \lfloor (b+1)/6 \rfloor$).
2. **Exact Sharpness (`ZeroSumTreeGap.zeroSum_multiApex_sharp`):** At $k = \lfloor (b+1)/6 \rfloor + 1$ ($a \ge 2b + 1$), the same 3-part multi-apex labeling on $K_{2a - 2 + k}$ contains an explicit zero-sum copy of $T_{a,b}$.
3. **First-Principles 2-Color Ramsey Number (`ramsey2_lower_bound`, `ramsey2_upper_bound`):** Proves $R(T_{a,b}, 2) = 2a - 1$ for all $b \ge 5$ and even $a \ge 2(b-1)^2 + 2$, including a self-contained augmenting-path proof of Kőnig's theorem (`konig_bipartite`) and the handshake lemma (`handshake_even`).
4. **Unbounded Separation (`unbounded_zeroSum_ramsey_gap`, `exists_arbitrary_gap`):** For every $C \ge 1$, there exist infinitely many trees $T_{a,b}$ with $R(T_{a,b}, \mathbb{Z}_{a+b}) - R(T_{a,b}, 2) \ge C$.

*Scope note:* Completely disjoint from open PR `#3203` (zero-sum matching multiplicities / spanning sunflower families).

## Files

- [`ZeroSumTreeGap.lean`](ZeroSumTreeGap.lean) — 4,279-line standalone pure Lean 4 (`Init`-only) formalization (7 main exported theorems audited to standard axioms only).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (arm inequalities, exact DP zero-sum checks, sharpness witnesses, quadratic loss identities, and Lean hygiene).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean ZeroSumTreeGap.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
