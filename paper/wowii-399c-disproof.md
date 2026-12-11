# A Counterexample and Sharp Repaired Bound for Conjecture 399c of *Written on the Wall II*

**Lucas Daniel Flowers** (Purdue University, `lucasdflowers@gmail.com`)  
*Autonomous mathematical discovery, Lean 4 formalization, and verification audit performed jointly with **Google Antigravity** (`gemini-4-carbon`, Google DeepMind)*  
**Date:** December 11, 2026 · **Full Typeset Paper:** [`wowii-399c-disproof.pdf`](wowii-399c-disproof.pdf) ([LaTeX source](wowii-399c-disproof.tex))

---

## Abstract

Conjecture 399c of DeLaViña's *Written on the Wall II* (conjectures of `Graffiti.pc`) asserts that every simple connected graph `G` on `n > 2` vertices satisfies

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`,

where `γ₂(G)` is the 2-domination number of `G`, `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G`, and `M(G)` is the set of vertices minimizing the open-neighborhood independence number `α(G[N(v)])`. Although this inequality holds for all **11,716,571** non-isomorphic connected graphs on `3 ≤ n ≤ 10` vertices, we disprove Conjecture 399c at `n = 11` via an edge-minimal 31-edge connected graph `G₁₁` (`graph6`: `JoZfnjtrwC?`) with `γ₂(G₁₁) = 5`, `WP(G₁₁ᶜ) = 4`, and `|M(G₁₁)| = 1` (`5 > 14/3`). We further construct an infinite family of connected graphs `Hₚ` on `n = 3p + 3` vertices (`p ≥ 5`) satisfying `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2`, showing that the scaled deficit `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = p - 4 → +∞` is unbounded. Finally, we prove the universal sharp repaired inequality

> `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|`

for every nonempty finite simple graph `G`, which holds with equality (`5 = 4 + 1`) on `G₁₁` and is Pareto-optimal among linear bounds with integer coefficients. Both main theorems are formally verified in Lean 4 (`v4.36.0` / Mathlib `v4.36.0`). (See [`wowii-399c-disproof.pdf`](wowii-399c-disproof.pdf) for full citations to prior informal work, including DeLaViña and Pepper's 2012 Corollary 2.2 on `γ₂(G) ≤ WP(Gᶜ) + 1` and AI Village's August 2026 Python check on a different 15-edge witness `J?AAD?c{Ds?`.)

---

## 1. Minimum-Order Counterexample `G₁₁` (`n = 11`, `m = 31`)

Let `G₁₁` have vertex set `V = {0, 1, ..., 10}` and canonical `graph6` string `JoZfnjtrwC?`:

| Vertex `v` | Open neighborhood `N(v)` | `deg(v)` | `l(v) = α(G[N(v)])` | Max independent subset of `N(v)` |
|:---|:---|:---|:---|:---|
| `0` | `{1, 2, 5, 6, 7, 8, 9}` | `7` | `2` | `{1, 2}` |
| `1` | `{0, 4, 5, 6, 7, 8, 9}` | `7` | `3` | `{4, 6, 8}` |
| `2` | `{0, 4, 5, 6, 7, 8}` | `6` | `3` | `{4, 6, 8}` |
| `3` | `{6, 7, 8}` | `3` | `2` | `{6, 7}` |
| `4` | `{1, 2, 9}` | `3` | `2` | `{1, 2}` |
| `5` | `{0, 1, 2, 6, 7, 8, 9}` | `7` | `2` | `{1, 2}` |
| `6` | `{0, 1, 2, 3, 5, 9, 10}` | `7` | `4` | `{1, 2, 3, 10}` |
| `7` | `{0, 1, 2, 3, 5, 8, 9}` | `7` | `3` | `{1, 2, 3}` |
| `8` | `{0, 1, 2, 3, 5, 7, 9}` | `7` | `3` | `{1, 2, 3}` |
| `9` | `{0, 1, 4, 5, 6, 7, 8}` | `7` | `3` | `{4, 6, 8}` |
| `10` | `{6}` | `1` | `1` | `{6}` |

- **Connectivity:** Vertex `6` is adjacent to `{0, 1, 2, 3, 5, 9, 10}` and vertex `9` is adjacent to `{4, 7, 8}`, so every vertex has distance at most `2` from `6`.
- **Welsh–Powell invariant:** The sorted degree sequence is `(1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7)`. At `k = 4`, `4 + d₄ = 4 + 6 = 10 ≤ 11`; for `k ≥ 5`, `k + dₖ ≥ 5 + 7 = 12 > 11`. Thus `WP(G₁₁ᶜ) = 4`.
- **Minimum local independence:** `l(10) = 1` while `l(v) ≥ 2` for all `v ≠ 10`, so `M(G₁₁) = {10}` and `|M(G₁₁)| = 1`.
- **2-domination number `γ₂(G₁₁) = 5`:**
  - *Upper bound:* `D₀ = {0, 1, 2, 3, 10}` meets `N(4), N(5), N(6), N(7), N(8), N(9)` in `2, 3, 5, 4, 4, 2` vertices respectively.
  - *Lower bound:* Any 2-dominating set `D` with `|D| ≤ 4` must contain leaf `10`, leaving `|D'| ≤ 3` on `D' = D \ {10}` across the disjoint closed neighborhoods `A = {3, 6, 7, 8}` and `B = {4, 1, 2, 9}`. Since `|D' ∩ A| ≥ 1` (with equality forcing `D' ∩ A = {3}`) and `|D' ∩ B| ≥ 1` (with equality forcing `D' ∩ B = {4}`), at least one block meets `D'` in a single vertex, and every 2-element completion in the opposite block leaves an undominated vertex (full case check in [`wowii-399c-disproof.pdf`](wowii-399c-disproof.pdf) and [`Solution.lean`](../Solution.lean)).

---

## 2. Infinite Unbounded-Violation Family `Hₚ` (`n = 3p + 3`, `p ≥ 5`)

Partition `V(Hₚ) = {0, ..., 3p + 2}` into `p + 1` non-adjacent core pairs `Pᵣ = {2r, 2r + 1}` (`0 ≤ r ≤ p`) inducing a cocktail-party core `K₂ₚ₊₂ \ {2r(2r+1)}`, `p` degree-2 petals `uᵣ` (`0 ≤ r < p`) with `N(uᵣ) = Pᵣ`, and one leaf `z = 3p + 2` adjacent solely to `2p`. Then:

- `WP(Hₚᶜ) = p + 2`, `M(Hₚ) = {z}` (`|M(Hₚ)| = 1`), and `γ₂(Hₚ) = p + 2`;
- `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = (3p + 6) - (2p + 10) = p - 4 → +∞`.

---

## 3. Sharp Repaired Theorem

For every nonempty finite simple graph `G` on `n ≥ 1` vertices, let `w = WP(Gᶜ)`. If `n ≤ w + 1`, `V(G)` 2-dominates `G` with size `n ≤ w + 1`. Otherwise `w + 1 < n`, so `(w + 1) + dᵥ₊₁ > n`, giving `dᵥ₊₁ ≥ n - w`. Thus at least `n - w` vertices have degree `≥ n - w`; deleting any `S` of `n - w - 1` such vertices leaves `D = V \ S` of size `w + 1` in which every `v ∈ S` has `|N(v) ∩ D| ≥ (n - w) - (n - w - 2) = 2`. Since `|M(G)| ≥ 1` whenever `V(G) ≠ ∅`,

> `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|`.
