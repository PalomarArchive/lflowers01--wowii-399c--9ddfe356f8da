# Lean 4 Disproof and Repaired Bound for Written on the Wall II Conjecture 399c

[![Palomar Mechanical Preflight](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code)  
**Paper (PDF):** [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf) ([LaTeX source](paper/wowii-399c-disproof.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` · Zero `native_decide`

---

## At a Glance (Plain-English Summary)

- **Background & status:** Conjecture 399c from Ermelinda DeLaViña's *Written on the Wall II* catalogue proposed a universal upper bound on how many vertices are needed to "2-dominate" any connected graph on more than 2 vertices. Although still labeled `open` in the UHD register and tagged `@[category research open]` when added to Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean) benchmark (where an exhaustive `nauty` census tested all **11,716,571** connected graphs on 3 to 10 vertices without finding a counterexample), the inequality had already been refuted computationally in August 2026 by AI Village's `graffiti-verification` project using a 15-edge, 11-vertex graph.
- **Contribution of this repository:** **Lucas Daniel Flowers** and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind) provide a machine-checked **Lean 4** formalization of both the disproof of Conjecture 399c and the repaired inequality `γ₂(G) ≤ WP(Gᶜ) + |M(G)|` (derived from `γ₂(G) ≤ WP(Gᶜ) + 1`, first proved via 2-independence by DeLaViña and Pepper in 2012), using a new 31-edge, 11-vertex connected witness `G₁₁` (`JoZfnjtrwC?`) that simultaneously violates Conjecture 399c (`5 > 14/3`) and attains equality (`5 = 4 + 1`) in the repaired bound.
- **What is formally verified vs. companion results:** [`leanprover/comparator`](https://github.com/leanprover/comparator) verifies the two Challenge declarations (`conjecture399c` and `repaired_conjecture399c`), and [`Solution.lean`](Solution.lean) formally proves the invariant values on `G₁₁` (`γ₂ = 5`, `WP = 4`, `|M| = 1`) establishing tightness of the repaired bound. Vertex-order minimality (`n = 11`) rests on the external `nauty` census on `3 ≤ n ≤ 10` (`formal-conjectures` PR `#9281` and `graffiti-verification`), and the unbounded-deficit family `Hₚ` and integer Pareto analysis appear in the companion paper [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf).

---

## Mathematical Statement and Scope of Evidence

**Conjecture 399c** of *Written on the Wall II* (conjectures of `Graffiti.pc`; formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean)) asserts that for every simple connected graph `G` on `n > 2` vertices:

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`

where:
- `γ₂(G)` is the **2-domination number** of `G` (`SimpleGraph.kDominationNumber G 2`): the minimum size of a vertex set `D` such that every vertex outside `D` has at least 2 neighbors in `D`;
- `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G` (`SimpleGraph.degreeSequence G`);
- `M(G)` is the set of vertices `v` minimizing open-neighborhood independence `α(G[N(v)])` (`SimpleGraph.indepNeighborsCard G v`).

*Prior literature and catalogue status:* DeLaViña and Pepper (*Congressus Numerantium* 213, 2012, Corollary 2.2) proved `γ₂(G) ≤ WP(Gᶜ) + 1` via 2-independence without connecting it to Conjecture 399c or `|M(G)|`. In August 2026, AI Village's `graffiti-verification` archive computationally refuted Conjecture 399c using a 15-edge, 11-vertex triangle-free witness (`J?AAD?c{Ds?`, where `γ₂ = 7`, `WP = 7`, `|M| = 1`, which has slack `7 < 8` in `γ₂ ≤ WP + |M|`). At the time of this formalization (December 2026), both the UHD *Written on the Wall II* register and `google-deepmind/formal-conjectures` (PR `#9281`) still carried `open` catalogue labels for Conjecture 399c.

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. **`WrittenOnTheWallII.GraphConjecture399c.conjecture399c` (Formal Disproof):**  
   Proves the exact negation of the `formal-conjectures` statement in Lean 4 via the **11-vertex, 31-edge** connected graph `G₁₁` (`graph6`: `JoZfnjtrwC?`). [`Solution.lean`](Solution.lean) kernel-verifies:
   - `Palomar399c.G11_connected`: `G₁₁` is connected;
   - `Palomar399c.wpValue_G11`: `WP(G₁₁ᶜ) = 4` (from degree sequence `[1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7]`);
   - `Palomar399c.minLocalIndepSet_G11`: `M(G₁₁) = {10}`, so `|M(G₁₁)| = 1`;
   - `Palomar399c.kDominationNumber_G11`: `γ₂(G₁₁) = 5` (attained by `{0, 1, 2, 3, 10}`);
   - Refutation: `5 > 14/3 = (2/3) · 4 + 2 · 1`, while simultaneously attaining equality `5 = 4 + 1` in the repaired bound below.

2. **`WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c` (Formal Repaired Bound):**  
   Proves universally for **every** nonempty finite simple graph `G` (via a direct degree-threshold proof of `γ₂(G) ≤ WP(Gᶜ) + 1` together with `|M(G)| ≥ 1`) that:

   > `γ₂(G) ≤ WP(Gᶜ) + |M(G)|`

### 2. Companion Results Outside `comparator.json`

- **Minimum counterexample order (`n = 11`):** Established by the separate exhaustive `nauty` computational censuses over `3 ≤ n ≤ 10` reported in `google-deepmind/formal-conjectures` PR `#9281` and `graffiti-verification` (not formalized in Lean).
- **Unbounded violation & integer Pareto frontier ([`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf)):** Constructs an infinite connected family `Hₚ` (`n = 3p + 3`, `p ≥ 5`) with `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2`, so `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = p - 4 → +∞`. For linear bounds `γ₂(G) ≤ c · WP(Gᶜ) + C · |M(G)|` with integer coefficients `(c, C) ∈ ℤ²` valid on all connected graphs with `n > 2`, `Kₙ` (`WP = 1`, `|M| = n`, `γ₂ = 2`) forces `C ≥ 0`, `Hₚ` forces `c ≥ 1`, and `G₁₁` rules out `(1, 0)`; since `γ₂ ≤ WP + 1 ≤ 2 WP`, the coordinatewise minimal feasible integer pairs are `(1, 1)` and `(2, 0)`.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Verbatim helper definitions and negated/repaired theorem targets (`sorry` placeholders only) |
| [`Solution.lean`](Solution.lean) | Complete `sorry`-free, `native_decide`-free Lean 4 proofs of both Challenge theorems |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf) | Compiled mathematical paper (`G₁₁`, infinite family `Hₚ`, repaired bound, and integer Pareto frontier) |
| [`paper/wowii-399c-disproof.tex`](paper/wowii-399c-disproof.tex) | LaTeX source for `wowii-399c-disproof.pdf` |
| [`paper/wowii-399c-disproof.md`](paper/wowii-399c-disproof.md) | Markdown companion summary of the mathematical note |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |

---

## Building and Verifying Locally

```bash
lake exe cache get
lake build Challenge Solution
```

Both proved theorems in [`Solution.lean`](Solution.lean) depend exclusively on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

This formalization and companion paper were produced jointly by **Lucas Daniel Flowers** (human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which autonomously executed the candidate survey, witness construction, Lean 4 formalization, and verification checks. In compliance with Mathlib and Palomar Registry authorship policies, `project.authors` in [`formalization.yaml`](formalization.yaml) lists the responsible human author while `automation` and `review` document Antigravity's full contributions.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
