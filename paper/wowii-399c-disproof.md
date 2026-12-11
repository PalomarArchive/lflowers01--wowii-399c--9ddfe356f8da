# A Counterexample and Sharp Repaired Bound for Conjecture 399c of *Written on the Wall II*

**Lucas Daniel Flowers** (Purdue University, `lucasdflowers@gmail.com`)  
*Autonomous mathematical discovery, Lean 4 formalization, and verification checks performed jointly with **Google Antigravity** (`gemini-4-carbon`, Google DeepMind)*  
**Date:** December 11, 2026 · **Full Typeset Paper:** [`wowii-399c-disproof.pdf`](wowii-399c-disproof.pdf) ([LaTeX source](wowii-399c-disproof.tex))

---

## Abstract

Conjecture 399c of DeLaViña's *Written on the Wall II* (conjectures of DeLaViña's `Graffiti.pc`) asserts that every simple connected graph `G` on `n > 2` vertices satisfies

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`,

where `γ₂(G)` is the 2-domination number of `G`, `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G`, and `M(G)` is the set of vertices minimizing the open-neighborhood independence number `α(G[N(v)])`. In the dated 9 December 2026 update on `formal-conjectures` PR `#9281` (authored by `brbrk97` / `boraberk` and preserved in the immutable squash-merge commit message of `85d07e565cad744c9c5e995fb6c1394be71914f8` on 10 December 2026, which also pins the Lean source; adding `395a`, `399c`, `401a`, and `402`), the report stated no counterexample to Conjecture 399c across `3 ≤ n ≤ 10` (`11,716,571` connected graphs at `n = 10` without naming a generator or reproducible run artifact for that update, whereas an earlier `3 ≤ n ≤ 9` `nauty` batch in the same PR/commit covered seven other conjectures; summing OEIS A001349 gives **11,989,762** connected graphs across `3 ≤ n ≤ 10`, and small-order minimality is neither claimed nor re-verified here). At `n = 11` Conjecture 399c fails: AI Village (`graffiti-verification`, Dispatch 2935 and commit-pinned verifier `verify/verify_conj399c.py` at `76e4cbf21eeb`, August 2026) computationally exhibited a 15-edge triangle-free counterexample (`J?AAD?c{Ds?`) and an infinite family `Gₛ` (`n = 4s + 1`), and here we construct a 31-edge connected 11-vertex graph `G₁₁` (`graph6` for the displayed `0..10` labeling: `JoZfnjtrwC?`) with `γ₂(G₁₁) = 5`, `WP(G₁₁ᶜ) = 4`, and `|M(G₁₁)| = 1` (`5 > 14/3`). We also construct an alternative infinite family `Hₚ` (`n = 3p + 3`, `p ≥ 5`) with `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2` (`3γ₂ - (2 WP + 6|M|) = p - 4 = (n - 15)/3 → +∞`), give a direct proof of the repaired inequality for every nonempty finite simple graph `G`:

> `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|`

(cf. DeLaViña, Larson, Pepper, and Waller, 2010, Conjecture 4; DeLaViña and Pepper, 2012, Corollary 2.2) which holds with equality (`5 = 4 + 1`) on `G₁₁`, and show that `(1, 1)` and `(2, 0)` are the two coordinatewise minimal feasible integer coefficient pairs `(c, C) ∈ ℤ²` (with `C = 1` the least feasible integer coefficient of `|M(G)|` at `c = 1`). In the accompanying Lean 4 package (`v4.36.0` / Mathlib `v4.36.0`), `comparator.json` selects `conjecture399c` (the negation of the universally quantified conjecture at `α : Type`, proved via `G₁₁`) and `repaired_conjecture399c` (`γ₂ ≤ WP + |M|` for nonempty finite simple graphs at `α : Type`) for `leanprover/comparator`, while `Solution.lean` internally proves `twoDomination_le_wp_add_one` (`G.kDominationNumber 2 ≤ wpValue G + 1`, with no `Nonempty` hypothesis) and the invariant evaluations on `G₁₁` (checking `γ₂(G₁₁) ≥ 5` by exhaustive Boolean subset evaluation over `2¹¹` subsets).

---

## 1. The 11-Vertex Equality Witness `G₁₁` (`n = 11`, `m = 31`)

Let `G₁₁` have vertex set `V = {0, 1, ..., 10}` (`graph6` encoding for this `0..10` ordering: `JoZfnjtrwC?`). Inside the 8-vertex core `K = {0, 1, 2, 5, 6, 7, 8, 9}`, every pair is adjacent except the four non-edges `12, 29, 67, 68` (`24` internal edges plus `7` peripheral edges = `31` edges):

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

- **Connectivity:** Vertex `6` is adjacent to `{0, 1, 2, 3, 5, 9, 10}` and vertex `9` is adjacent to `{4, 7, 8}`.
- **Welsh–Powell invariant:** The sorted degree sequence is `(1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7)`, giving `WP(G₁₁ᶜ) = 4`.
- **Minimum local independence:** `l(10) = 1` while `l(v) ≥ 2` for all `v ≠ 10`, so `M(G₁₁) = {10}` and `|M(G₁₁)| = 1`.
- **2-domination number:** `γ₂(G₁₁) = 5` (attained by `{0, 1, 2, 3, 10}`), refuting Conjecture 399c (`5 > 14/3`) and attaining equality `5 = 4 + 1` in `γ₂(G) ≤ WP(Gᶜ) + |M(G)|`.

---

## 2. Infinite Unbounded-Violation Family `Hₚ` (`n = 3p + 3`, `p ≥ 5`, Companion Result)

Complementing AI Village's family `Gₛ` (`n = 4s + 1`), partition `V(Hₚ) = {0, ..., 3p + 2}` into `p + 1` non-adjacent core pairs `Pᵣ = {2r, 2r + 1}` (`0 ≤ r ≤ p`) inducing a cocktail-party core `K₂ₚ₊₂ \ {2r(2r+1)}`, `p` degree-2 petals `uᵣ` (`0 ≤ r < p`) with `N(uᵣ) = Pᵣ`, and one leaf `z = 3p + 2` adjacent solely to `2p`. Then `WP(Hₚᶜ) = p + 2`, `M(Hₚ) = {z}` (`|M(Hₚ)| = 1`), `γ₂(Hₚ) = p + 2`, and `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = p - 4 = (n - 15)/3 → +∞` (growing at `1` per parameter step and `1/3` per added vertex, slower than `2` per parameter step and `1/2` per added vertex for `Gₛ`).

---

## 3. Repaired Bound and Integer Pareto Frontier

For every nonempty finite simple graph `G` on `n ≥ 1` vertices, `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|` (in [`Solution.lean`](../Solution.lean), `Palomar399c.twoDomination_le_wp_add_one` proves `G.kDominationNumber 2 ≤ wpValue G + 1` without a `Nonempty` hypothesis, `[Nonempty α]` supplies the local proof `1 ≤ M.card` inside `repaired_conjecture399c`, and [`comparator.json`](../comparator.json) selects the outer inequality `WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c`). Among integer pairs `(c, C) ∈ ℤ²` such that `γ₂(G) ≤ c WP(Gᶜ) + C|M(G)|` holds for all connected simple graphs on `n > 2` vertices:
- `Kₙ` (`n → ∞`, where `γ₂(Kₙ) = 2`, `WP(Ḱₙ) = 1`, `|M(Kₙ)| = n`) forces `C ≥ 0`;
- `Hₚ` (`p → ∞`, where `γ₂ = WP = p + 2`, `|M| = 1`) forces `c ≥ 1`;
- `G₁₁` (`γ₂ = 5`, `WP = 4`, `|M| = 1`) forces `4c + C ≥ 5`, ruling out `(1, 0)`;
- since `WP(Gᶜ) ≥ 1` and feasibility in `ℤ²` is upward closed, `{(1, 1), (2, 0)}` is the exact set of coordinatewise minimal feasible integer pairs (with `C = 1` the least feasible integer coefficient of `|M(G)|` at `c = 1`).
