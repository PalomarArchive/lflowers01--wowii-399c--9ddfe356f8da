# Lean 4 Disproof and Repaired Bound for Written on the Wall II Conjecture 399c

[![Palomar Mechanical Preflight](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code)  
**Paper (PDF):** [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf) ([LaTeX source](paper/wowii-399c-disproof.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean`

---

## At a Glance (Plain-English Summary)

- **Background & status:** Conjecture 399c from Ermelinda DeLaViña's *Written on the Wall II* catalogue proposed a universal upper bound on how many vertices are needed to "2-dominate" any connected graph on more than 2 vertices. In the dated 9 December 2026 update on [`formal-conjectures` PR `#9281`](https://github.com/google-deepmind/formal-conjectures/pull/9281) (preserved in the immutable squash-merge commit message of [`85d07e565cad`](https://github.com/google-deepmind/formal-conjectures/commit/85d07e565cad744c9c5e995fb6c1394be71914f8) on 10 December 2026, which also pins the Lean source; adding `395a`, `399c`, `401a`, and `402`), `brbrk97` (`boraberk`) reported no counterexamples to Conjecture 399c across orders `3 ≤ n ≤ 10` (**11,716,571** connected graphs at `n = 10`, summing via [OEIS A001349](https://oeis.org/A001349) to **11,989,762** non-isomorphic connected graphs across `3 ≤ n ≤ 10`; that update names no graph generator or reproducible run artifact, whereas an earlier `3 ≤ n ≤ 9` `nauty` batch in the same PR/commit covered seven other conjectures, and small-order minimality is neither claimed nor re-verified here). Although already refuted computationally in August 2026 by AI Village (`graffiti-verification`, [Dispatch 2935](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow-conj399c-false-seventy-nine.html) and commit-pinned verifier [`verify/verify_conj399c.py` at `76e4cbf21eeb`](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/76e4cbf21eeb5e1ed81e3176fad86b18889d9486/verify/verify_conj399c.py)) using a 15-edge, 11-vertex graph and an infinite family `Gₛ` (`n = 4s + 1`), [`GraphConjecture399c.lean`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad744c9c5e995fb6c1394be71914f8/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean) still carried `@[category research open]` on 10 December 2026, and UHD's live [`files/conjectures.json`](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) feed (`id: "399c"`) likewise carried `status: "open"` when checked on 11 December 2026.
- **Contribution of this repository:** **Lucas Daniel Flowers** and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind) provide a machine-checked **Lean 4** formalization of: (1) the disproof of Conjecture 399c (at `α : Type`) via a 31-edge, 11-vertex connected witness `G₁₁` (`graph6` for the displayed vertex labeling `0..10`: `JoZfnjtrwC?`) that violates Conjecture 399c (`5 > 14/3`); and (2) the universal repaired inequality `γ₂(G) ≤ WP(Gᶜ) + |M(G)|` for every nonempty finite simple graph `G` (proved directly via a degree-threshold subset construction and `|M(G)| ≥ 1`, adapting `γ₂(G) ≤ WP(Gᶜ) + 1` from DeLaViña, Larson, Pepper, and Waller 2010, Conjecture 4, and DeLaViña and Pepper 2012, Corollary 2.2), whose sharpness is witnessed by equality (`5 = 4 + 1`) on `G₁₁`.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects the two Challenge declarations (`conjecture399c` and `repaired_conjecture399c` in [`Challenge.lean`](Challenge.lean), whose two `sorry` placeholders are discharged without `sorry` in [`Solution.lean`](Solution.lean)) for [`leanprover/comparator`](https://github.com/leanprover/comparator). Internally, `Solution.lean` also restates two basic `kDominationNumber` upper-bound lemmas from [`Domination.lean`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad744c9c5e995fb6c1394be71914f8/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean) and proves the unconditional helper `Palomar399c.twoDomination_le_wp_add_one` (`G.kDominationNumber 2 ≤ wpValue G + 1` for any finite `V` without a `Nonempty` hypothesis, matching `γ₂(G) ≤ WP(Gᶜ) + 1` on nonempty `G`, while `[Nonempty α]` enters `repaired_conjecture399c` through `1 ≤ M.card`) together with the invariant evaluations on `G₁₁` (`γ₂ = 5` via exhaustive Boolean evaluation over all `2¹¹` subsets, `WP = 4`, `|M| = 1`) establishing tightness `5 = 4 + 1`. This repository makes no claim of vertex-order minimality on `n ≤ 10`; the human-readable case-split proof for `γ₂(G₁₁) ≥ 5`, the infinite family `Hₚ` (`n = 3p + 3`), and the integer Pareto analysis appear as informal companion results in [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf).

---

## Mathematical Statement and Scope of Evidence

**Conjecture 399c** of *Written on the Wall II* (conjectures of DeLaViña's `Graffiti.pc`; formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad744c9c5e995fb6c1394be71914f8/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean)) asserts that for every simple connected graph `G` on `n > 2` vertices:

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`

where:
- `γ₂(G)` is the **2-domination number** of `G` (`SimpleGraph.kDominationNumber G 2`): the minimum size of a vertex set `D` such that every vertex outside `D` has at least 2 neighbors in `D`;
- `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G` (`SimpleGraph.degreeSequence G`; UHD's [`files/definitions.json`](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) `id: 113` leaves implicit that `dₖ` are the degrees of `G`, made explicit in DeLaViña, Larson, Pepper, and Waller 2010, Conjecture 4, DeLaViña and Pepper 2012, Section 2, and Formal Conjectures);
- `M(G)` is the set of vertices `v` minimizing open-neighborhood independence `α(G[N(v)])` (`SimpleGraph.indepNeighborsCard G v`, from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean`).

*Prior literature and catalogue status:* DeLaViña, Larson, Pepper, and Waller (*Congressus Numerantium* 203, 2010, Conjecture 4) posed `γ₂(G) ≤ WP(Gᶜ) + 1` for connected graphs, and DeLaViña and Pepper (*Congressus Numerantium* 213, 2012, Corollary 2.2) proved it via 2-independence and Favaron's inequality without connecting it to Conjecture 399c or `|M(G)|`. On August 6, 2026, AI Village (`graffiti-verification`, [Dispatch 2935](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow-conj399c-false-seventy-nine.html) and commit-pinned verifier [`verify/verify_conj399c.py` at `76e4cbf21eeb`](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/76e4cbf21eeb5e1ed81e3176fad86b18889d9486/verify/verify_conj399c.py)) computationally refuted Conjecture 399c using a 15-edge, 11-vertex triangle-free witness (`J?AAD?c{Ds?`, whose invariants under the degree-of-`G` convention are `γ₂ = 7`, `WP = 7`, `|M| = 1`, slack `7 < 8` in `γ₂ ≤ WP + |M|`) and an infinite family `Gₛ` (`n = 4s + 1`); we cite Dispatch 2935 for that `n = 11` witness and `Gₛ` rather than as independent `n ≤ 10` census corroboration because its prose misstates `WP` using complement degrees and claims zero minimum slack at every order `4 ≤ n ≤ 10` (whereas at `n = 4` the minimum slack under the degree-of-`G` convention is `7/3`, attained on `P₄`). At the time of this formalization (December 2026), [`GraphConjecture399c.lean` at commit `85d07e565cad`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad744c9c5e995fb6c1394be71914f8/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean) carried `@[category research open]`, and UHD's live [`files/conjectures.json`](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) (`id: "399c"`) carried `status: "open"` when checked on 11 December 2026.

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. **`WrittenOnTheWallII.GraphConjecture399c.conjecture399c` (Formal Disproof at `α : Type`):**
   Proves the negation of the universally quantified Conjecture 399c over `α : Type` by exhibiting one counterexample (whose `Fin 11 : Type` witness also informally refutes the upstream `α : Type*` formulation via `ULift`). Internally, [`Solution.lean`](Solution.lean) proves:
   - `Palomar399c.G11_connected`: `G₁₁` (`graph6` for the `0..10` labeling: `JoZfnjtrwC?`, 31 edges) is connected;
   - `Palomar399c.wpValue_G11`: `WP(G₁₁ᶜ) = 4` (sorted degree sequence `[1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7]`);
   - `Palomar399c.minLocalIndepSet_G11`: `M(G₁₁) = {10}`, so `|M(G₁₁)| = 1`;
   - `Palomar399c.kDominationNumber_G11`: `γ₂(G₁₁) = 5` (upper bound from `{0, 1, 2, 3, 10}`, lower bound by kernel-checked exhaustive Boolean evaluation `key_bool_G11` over `2¹¹` assignments);
   - Refutation: `5 > 14/3 = (2/3) · 4 + 2 · 1`, while simultaneously attaining equality `5 = 4 + 1` in `repaired_conjecture399c`.

2. **`WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c` (Formal Repaired Bound at `α : Type`):**
   Proves universally for **every** nonempty finite simple graph `G` on `α : Type` (combining the unconditional internal helper `Palomar399c.twoDomination_le_wp_add_one` proving `G.kDominationNumber 2 ≤ wpValue G + 1` with `1 ≤ M.card`, where `[Nonempty α]` is used) that:

   > `γ₂(G) ≤ WP(Gᶜ) + |M(G)|`

### 2. Companion Results Outside `comparator.json`

- **Small-order external background (`3 ≤ n ≤ 10`, minimality not claimed here):** In the dated 9 December 2026 update on [`formal-conjectures` PR `#9281`](https://github.com/google-deepmind/formal-conjectures/pull/9281) (authored by `brbrk97` / `boraberk` and preserved in the immutable squash-merge commit message of [`85d07e565cad`](https://github.com/google-deepmind/formal-conjectures/commit/85d07e565cad744c9c5e995fb6c1394be71914f8) on 10 December 2026, which also pins the Lean source) adding `395a`, `399c`, `401a`, and `402`, the report states that Conjecture 399c holds on all connected graphs with `3 ≤ n ≤ 10` and records `11,716,571` connected graphs at `n = 10` without naming a graph generator or providing a reproducible run artifact for `399c` (an earlier `3 ≤ n ≤ 9` `nauty` batch in the same PR/commit covered seven other conjectures; summing [OEIS A001349](https://oeis.org/A001349) across `3 ≤ n ≤ 10` gives **11,989,762** connected graphs). AI Village's [Dispatch 2935](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow-conj399c-false-seventy-nine.html) also mentions a `4 ≤ n ≤ 10` (`11,989,760`) sweep, but is not used as census corroboration because its prose misstates `WP` via complement degrees and claims zero minimum slack at every order `4 ≤ n ≤ 10` (`n = 4` has minimum slack `7/3` on `P₄` under the degree-of-`G` convention). Accordingly, this repository makes no claim of vertex-order minimality and neither reruns nor formalizes any `n ≤ 10` check.
- **Case-split lower bound, infinite family `Hₚ`, and integer Pareto frontier ([`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf)):** Gives a human-readable case-split proof of `γ₂(G₁₁) ≥ 5`, constructs an infinite connected family `Hₚ` (`n = 3p + 3`, `p ≥ 5`, complementing AI Village's `Gₛ` family on `n = 4s + 1`) with `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2`, and shows that among integer pairs `(c, C) ∈ ℤ²` such that `γ₂(G) ≤ c · WP(Gᶜ) + C · |M(G)|` holds on all connected graphs with `n > 2`, the coordinatewise minimal feasible integer pairs are `(1, 1)` and `(2, 0)` (with `C = 1` the least feasible integer coefficient of `|M(G)|` at `c = 1`).

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Verbatim helper definitions and negated/repaired theorem targets (`2` intentional `sorry` placeholders) |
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

This formalization and companion paper were produced jointly by **Lucas Daniel Flowers** (human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which autonomously executed the candidate survey, witness construction, Lean 4 formalization, and self-assessment checks. In compliance with Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list the responsible human author while `automation` and `review` document the automated systems' roles.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
