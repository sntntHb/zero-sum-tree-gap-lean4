# ARXM-30162: Unbounded Zero-Sum vs. 2-Color Ramsey Separation for Subdivided Stars

## Status

**`SOLVED_PART`** (genuinely new quantitative strengthening and unbounded-gap resolution arising directly from `arXiv:2608.01206`, completely disjoint from PR `#3203` on delta-systems/matchings/sunflowers, and 100% formally verified end-to-end in standalone pure Lean 4).

## Problem Context and Literature Verification

In `arXiv:2608.01206` (*On three open problems in zero-sum Ramsey numbers*, August 2026), all three historical questions referenced in the title were settled by the authors:
1. Theorem 1.2 settles the Caro–Provstgaard conjecture on $R(S(r, q, \ell), \mathbb{Z}_2)$ for even $\ell$.
2. Theorem 1.4 disproves Caro's conjecture on multiple copies $R(tF, \mathbb{Z}/mt\mathbb{Z}) = R(tF, 2)$ using double stars $D_{a,b}$ ($a, b \ge 5$), obtaining a gap of at least $1$:

$$
R(t D_{a,b}, \mathbb{Z}_{(a+b+1)t}) \ge (a+b+4)t + 1 = R(t D_{a,b}, 2) + 1.
$$

3. Theorem 1.6 answers Caro's tree question affirmatively by showing that for the subdivided star $T_{a,b}$ (obtained from $K_{1,a}$ by subdividing $b$ edges once, so $e(T_{a,b}) = a + b$), whenever $b \ge 5$ and $a$ is even with $a \ge 2(b-1)^2 + 2$:

$$
R(T_{a,b}, \mathbb{Z}_{a+b}) \ge 2a = R(T_{a,b}, 2) + 1.
$$

A thorough literature check through December 2026 confirms that no prior work establishes an **unbounded separation** $R(T, \mathbb{Z}/e(T)\mathbb{Z}) - R(T, 2) \to \infty$ for trees $T$, nor strengthens the single-apex lower bound $R(T_{a,b}, \mathbb{Z}_{a+b}) \ge 2a$ of `arXiv:2608.01206` Proposition 5.1 to a growing quantitative bound in $b$.

## Main Results

Let $T_{a,b}$ ($a \ge b \ge 1$) be the subdivided star with center $c$ of degree $a$, $b$ subdivided arms $c - u_i - w_i$, and $a - b$ direct leaves $\ell_j$, so $v(T_{a,b}) = a + b + 1$ and $e(T_{a,b}) = a + b$.

### Theorem 1 (Multi-Apex Zero-Sum Lower Bound — `ZeroSumTreeGap.zeroSum_lower_bound`)

For all integers $b \ge 5$, $a > b$, and $k \ge 0$ satisfying $6k \le b + 1$:

$$
R(T_{a,b}, \mathbb{Z}_{a+b}) \ge 2a - 1 + k.
$$

In particular, setting $k = \lfloor (b+1)/6 \rfloor$:

$$
R(T_{a,b}, \mathbb{Z}_{a+b}) \ge 2a - 1 + \left\lfloor \frac{b+1}{6} \right\rfloor.
$$

**Construction and Proof Sketch.** Partition $V(K_{2a - 2 + k}) = P \mathbin{\dot\cup} Q \mathbin{\dot\cup} Z$ with $\lvert P \rvert = \lvert Q \rvert = a - 1$ and $\lvert Z \rvert = k$. Define the symmetric labeling $f : E(K_{2a-2+k}) \to \mathbb{Z}_{a+b}$ by:

$$
f(e) = \begin{cases} 1, & e \text{ is incident to } Z, \\ a + b - 1, & e \in E(P, Q), \\ 0, & e \in \binom{P}{2} \cup \binom{Q}{2}. \end{cases}
$$

For any embedding $E$ of $T_{a,b}$, let $e_1$ count edges incident to $Z$ and $r_0$ count edges in $E(P, Q)$. Then $e_1 + r_0 \le a + b$, and $f(E) \equiv e_1 - r_0 \equiv 0 \pmod{a+b}$ forces one of three cases:
- $e_1 = 0, r_0 = a + b$: all $a$ neighbors of $c$ lie in the opposite part ($P$ or $Q$) of size $a - 1$, impossible.
- $e_1 = a + b, r_0 = 0$: $Z$ is a vertex cover of $T_{a,b}$, forcing $\lvert Z \rvert \ge \min(a, b + 1) = b + 1$, contradicting $6k \le b + 1$.
- $e_1 = r_0$: if $c \in Z$, then $e_1 \ge d(c) = a > b \ge r_0$, impossible. If $c \in P$ (symmetrically $c \in Q$), an exact arm-by-arm analysis over all $3^3$ part triples for $(c, u_i, w_i)$ and $3^2$ pairs for $(c, \ell_j)$ shows that the number of vertices of $E$ outside $P$ is at most $2 \lvert V(E) \cap Z \rvert + 2r_0$, while $e_1 \le 2 \lvert V(E) \cap Z \rvert$. Hence at most $6k$ vertices of $E$ lie outside $P$, leaving at least $(a + b + 1) - 6k \ge a$ vertices in $P$, contradicting $\lvert P \rvert = a - 1$.

### Theorem 2 (Exact Sharpness of the Multi-Apex Threshold — `ZeroSumTreeGap.zeroSum_multiApex_sharp`)

For every $b \ge 5$, $k = \lfloor (b+1)/6 \rfloor + 1$ (so $6k \ge b + 2$), and every $a \ge 2b + 1$, the exact same 3-part labeling $f$ on $K_{2a - 2 + k}$ **contains** a zero-sum copy of $T_{a,b}$. Thus the threshold $k = \lfloor (b+1)/6 \rfloor$ is 100% sharp for the multi-apex construction.

### Theorem 3 (Self-Contained Exact 2-Color Ramsey Number — `ramsey2_lower_bound`, `ramsey2_upper_bound`)

For every $b \ge 5$ and every even integer $a \ge 2(b-1)^2 + 2$:

$$
R(T_{a,b}, 2) = 2a - 1.
$$

Formalized completely from first principles in `Init`-only Lean 4, including a self-contained augmenting-path proof of Kőnig's bipartite matching/vertex-cover theorem (`konig_bipartite`) and the handshake lemma (`handshake_even`).

### Theorem 4 (Unbounded Separation Theorem — `unbounded_zeroSum_ramsey_gap`, `exists_arbitrary_gap`)

For every $b \ge 5$ and every even $a \ge 2(b-1)^2 + 2$:

$$
R(T_{a,b}, \mathbb{Z}_{a+b}) - R(T_{a,b}, 2) \ge \left\lfloor \frac{b+1}{6} \right\rfloor.
$$

Consequently, for every integer $C \ge 1$ and every $t \ge 0$, setting $b = 6C - 1$ and $a = 2(b-1)^2 + 2 + 2t$ yields infinitely many trees $T_{a,b}$ with $m = a + b$ edges satisfying $R(T_{a,b}, 2) = 2a - 1$ and $R(T_{a,b}, \mathbb{Z}_m) \ge R(T_{a,b}, 2) + C$.

| Target gap $C$ | Tree $T_{a,b}$ | Edges $m = a + b$ | $R(T_{a,b}, 2)$ | Lower bound on $R(T_{a,b}, \mathbb{Z}_m)$ |
| :---: | :---: | :---: | :---: | :---: |
| $1$ | $T_{34,5}$ | $39$ | $67$ | $\ge 68$ |
| $2$ | $T_{202,11}$ | $213$ | $403$ | $\ge 405$ |
| $3$ | $T_{514,17}$ | $531$ | $1027$ | $\ge 1030$ |
| $4$ | $T_{970,23}$ | $993$ | $1939$ | $\ge 1943$ |
| $5$ | $T_{1570,29}$ | $1599$ | $3139$ | $\ge 3144$ |

## Verification Summary

- **Lean 4 formalization:** `ZeroSumTreeGap.lean` (4,279 lines, Lean `v4.36.0`, `Init`-only, zero external imports, zero warnings, zero errors).
- **Axiom audit (`#print axioms`):**
  - `ZeroSumTreeGap.zeroSum_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `ZeroSumTreeGap.zeroSum_multiApex_sharp`: `[propext, Classical.choice, Quot.sound]`
  - `ZeroSumTreeGap.konig_bipartite`: `[propext, Classical.choice, Quot.sound]`
  - `ZeroSumTreeGap.ramsey2_lower_bound`: `[propext, Quot.sound]`
  - `ZeroSumTreeGap.ramsey2_upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `ZeroSumTreeGap.unbounded_zeroSum_ramsey_gap`: `[propext, Classical.choice, Quot.sound]`
  - `ZeroSumTreeGap.exists_arbitrary_gap`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification:** `verify_all.py` (stdlib-only) passes all checks: 27 + 9 arm inequalities, 48 exact DP zero-sum checks, 16 explicit sharpness witnesses, quadratic loss identities for $5 \le b \le 40$, and automated Lean source hygiene checks.
