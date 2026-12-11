# A Counterexample and Sharp Repaired Bound for Conjecture 399c of *Written on the Wall II*

**Lucas Daniel Flowers** (Purdue University, `lucasdflowers@gmail.com`)  
*Autonomous mathematical discovery, Lean 4 formalization, and verification checks performed jointly with **Google Antigravity** (`gemini-4-carbon`, Google DeepMind)*  
**Date:** December 11, 2026 · **Full Typeset Paper:** [`wowii-399c-disproof.pdf`](wowii-399c-disproof.pdf) ([LaTeX source](wowii-399c-disproof.tex))

---

## Abstract

Conjecture 399c of DeLaViña's *Written on the Wall II* (conjectures of `Graffiti.pc`) asserts that every simple connected graph `G` on `n > 2` vertices satisfies

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`,

where `γ₂(G)` is the 2-domination number of `G`, `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G`, and `M(G)` is the set of vertices minimizing the open-neighborhood independence number `α(G[N(v)])`. Although an external `nauty` census confirms this inequality on all **11,716,571** connected graphs on `3 ≤ n ≤ 10` vertices, Conjecture 399c fails at `n = 11`: AI Village's `graffiti-verification` archive computationally exhibited a 15-edge triangle-free counterexample (`J?AAD?c{Ds?`) in August 2026, and here we construct a 31-edge connected 11-vertex graph `G₁₁` (`graph6`: `JoZfnjtrwC?`) with `γ₂(G₁₁) = 5`, `WP(G₁₁ᶜ) = 4`, and `|M(G₁₁)| = 1` (`5 > 14/3`). We also construct an infinite family `Hₚ` (`n = 3p + 3`, `p ≥ 5`) with `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2` (`3γ₂ - (2 WP + 6|M|) = p - 4 → +∞`), give a direct proof of the universal repaired inequality

> `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|`

(cf. DeLaViña and Pepper, 2012, Corollary 2.2) which holds with equality (`5 = 4 + 1`) on `G₁₁`, and show that `(1, 1)` and `(2, 0)` are the two Pareto-minimal integer coefficient pairs `(c, C) ∈ ℤ²` for bounds `γ₂(G) ≤ c WP(Gᶜ) + C|M(G)|` on connected graphs of order `n > 2`. In the accompanying Lean 4 package (`v4.36.0` / Mathlib `v4.36.0`), `Solution.lean` formally proves both `conjecture399c` (the negation) and `repaired_conjecture399c` together with the invariant values on `G₁₁`, while the `n ≤ 10` census and the family `Hₚ` remain companion results in the paper.

---

## 1. The 11-Vertex Equality Witness `G₁₁` (`n = 11`, `m = 31`)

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
- **Welsh–Powell invariant:** The sorted degree sequence is `(1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7)`, giving `WP(G₁₁ᶜ) = 4`.
- **Minimum local independence:** `l(10) = 1` while `l(v) ≥ 2` for all `v ≠ 10`, so `M(G₁₁) = {10}` and `|M(G₁₁)| = 1`.
- **2-domination number:** `γ₂(G₁₁) = 5` (attained by `{0, 1, 2, 3, 10}`), refuting Conjecture 399c (`5 > 14/3`) and attaining equality `5 = 4 + 1` in `γ₂(G) ≤ WP(Gᶜ) + |M(G)|`.

---

## 2. Infinite Unbounded-Violation Family `Hₚ` (`n = 3p + 3`, `p ≥ 5`, Companion Result)

Partition `V(Hₚ) = {0, ..., 3p + 2}` into `p + 1` non-adjacent core pairs `Pᵣ = {2r, 2r + 1}` (`0 ≤ r ≤ p`) inducing a cocktail-party core `K₂ₚ₊₂ \ {2r(2r+1)}`, `p` degree-2 petals `uᵣ` (`0 ≤ r < p`) with `N(uᵣ) = Pᵣ`, and one leaf `z = 3p + 2` adjacent solely to `2p`. Then `WP(Hₚᶜ) = p + 2`, `M(Hₚ) = {z}` (`|M(Hₚ)| = 1`), `γ₂(Hₚ) = p + 2`, and `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = p - 4 → +∞`.

---

## 3. Repaired Bound and Integer Pareto Frontier

For every nonempty finite simple graph `G` on `n ≥ 1` vertices, `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|` (proved in [`Solution.lean`](../Solution.lean)). Among integer pairs `(c, C) ∈ ℤ²` such that `γ₂(G) ≤ c WP(Gᶜ) + C|M(G)|` holds for all connected simple graphs on `n > 2` vertices:
- `Kₙ` (`n → ∞`, where `γ₂(Kₙ) = 2`, `WP(Ḱₙ) = 1`, `|M(Kₙ)| = n`) forces `C ≥ 0`;
- `Hₚ` (`p → ∞`, where `γ₂ = WP = p + 2`, `|M| = 1`) forces `c ≥ 1`;
- `G₁₁` (`γ₂ = 5`, `WP = 4`, `|M| = 1`) forces `4c + C ≥ 5`, ruling out `(1, 0)`;
- since `WP(Gᶜ) ≥ 1`, both `(1, 1)` and `(2, 0)` (`γ₂ ≤ WP + 1 ≤ 2 WP`) are valid, so `{(1, 1), (2, 0)}` is the exact set of coordinatewise minimal feasible integer pairs (with `C = 1` optimal at the leading slope `c = 1`).
