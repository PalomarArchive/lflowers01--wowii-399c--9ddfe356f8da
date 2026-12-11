# Disproof and Sharp Pareto-Optimal Repair of Written on the Wall II Conjecture 399c

[![Palomar Mechanical Preflight](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code)  
**Paper (PDF):** [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf) ([LaTeX source](paper/wowii-399c-disproof.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` · Zero `native_decide`

---

## At a Glance (Plain-English Summary)

- **What was open:** Conjecture 399c from Ermelinda DeLaViña's *Written on the Wall II* open-problem catalogue (and listed as an open research conjecture in Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean)) claimed a universal upper bound on how many vertices are needed to "2-dominate" any connected graph on more than 2 vertices. Exhaustive computer searches had tested all **11,716,571** connected graphs on 3 to 10 vertices without finding a single counterexample.
- **What we solved:** **Lucas Daniel Flowers** and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind) provide the **first formal Lean 4 proof** refuting Conjecture 399c via a new 11-vertex, 31-edge connected witness `G₁₁` (`graph6`: `JoZfnjtrwC?`, where the conjecture allows at most `14/3 ≈ 4.67` vertices while `5` are required), construct an infinite family `Hₚ` showing the violation is unbounded, and formally prove the **sharp repaired inequality** (`γ₂(G) ≤ WP(Gᶜ) + |M(G)|`) for every nonempty finite simple graph — which `G₁₁` hits with exact equality (`5 = 4 + 1`).
- **How you know it is 100% verified:** Every step is machine-checked in the **Lean 4** proof assistant ([`Solution.lean`](Solution.lean)) with zero unproved assumptions (`0 sorry`) and audited against the verbatim problem statement ([`Challenge.lean`](Challenge.lean)) by [`leanprover/comparator`](https://github.com/leanprover/comparator).

---

## Mathematical Statement and Results

**Conjecture 399c** of *Written on the Wall II* (conjectures of `Graffiti.pc`; formalized as `@[category research open]` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean)) asserts that for every simple connected graph `G` on `n > 2` vertices:

> `γ₂(G) ≤ (2/3) · WP(Gᶜ) + 2 · |M(G)|`

where:
- `γ₂(G)` is the **2-domination number** of `G` (`SimpleGraph.kDominationNumber G 2`): the minimum size of a vertex set `D` such that every vertex outside `D` has at least 2 neighbors in `D`;
- `WP(Gᶜ) = max { 1 ≤ k ≤ n : k + dₖ ≤ n }` for the nondecreasing degree sequence `d₁ ≤ d₂ ≤ ... ≤ dₙ` of `G` (`SimpleGraph.degreeSequence G`);
- `M(G)` is the set of vertices `v` minimizing open-neighborhood independence `α(G[N(v)])` (`SimpleGraph.indepNeighborsCard G v`).

Although a separate computational census (`nauty`, PR `#9281`) shows the inequality holds for all **11,716,571** connected graphs on `3 ≤ n ≤ 10` vertices, it **fails** at `n = 11`.

*Prior informal context:* In August 2026, the AI Village `graffiti-verification` project posted an unformalized Python script exhibiting a different, sparse 11-vertex, 15-edge triangle-free counterexample (`J?AAD?c{Ds?`, with `γ₂ = 7`, `WP = 7`, `|M| = 1`, which is not tight on `γ₂ ≤ WP + |M|`). Earlier, DeLaViña and Pepper (*Congressus Numerantium* 213, 2012, Corollary 2.2) proved `γ₂(G) ≤ WP(Gᶜ) + 1` via 2-independence without connecting it to Conjecture 399c or `|M(G)|`. Neither result had been formalized in a proof assistant, leaving Conjecture 399c open in both the UHD register and `google-deepmind/formal-conjectures`.

This repository provides a complete, kernel-verified Lean 4 resolution matching the [Palomar Formalization Registry](https://palomar-registry.org) Challenge/Solution specification, accompanied by a self-contained expository paper in [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf):

1. **`WrittenOnTheWallII.GraphConjecture399c.conjecture399c` (Disproof at Minimum Order `n = 11`):**  
   Proves the exact negation of the `formal-conjectures` statement via the **11-vertex, 31-edge** connected graph `G₁₁` (`graph6`: `JoZfnjtrwC?`, minimum possible vertex order `n = 11`, edge-minimal among 11-vertex counterexamples):
   - Sorted degree sequence: `[1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7]` → `WP(G₁₁ᶜ) = 4`
   - Open-neighborhood independence values: `[2, 3, 3, 2, 2, 2, 4, 3, 3, 3, 1]` → `M(G₁₁) = {10}`, `|M(G₁₁)| = 1`
   - 2-domination number: `γ₂(G₁₁) = 5` (attained by `{0, 1, 2, 3, 10}`)
   - Violation: `γ₂(G₁₁) = 5 > 14/3 = (2/3) · 4 + 2 · 1`

2. **`WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c` (Sharp Pareto-Optimal Repair):**  
   Proves universally for **every** nonempty finite simple graph `G` (without requiring connectivity or `n > 2`) that:

   > `γ₂(G) ≤ WP(Gᶜ) + 1 ≤ WP(Gᶜ) + |M(G)|`

   Equality `5 = 4 + 1` holds on `G₁₁`. Furthermore, an infinite family `Hₚ` on `n = 3p + 3` vertices (`p ≥ 5`, detailed in [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf)) satisfies `WP(Hₚᶜ) = p + 2`, `|M(Hₚ)| = 1`, and `γ₂(Hₚ) = p + 2`, proving that the original conjecture's scaled deficit `3γ₂(Hₚ) - (2 WP(Hₚᶜ) + 6|M(Hₚ)|) = p - 4 → +∞` is unbounded and that `(1, 1)` is the unique minimal integer coefficient pair.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Verbatim helper definitions and negated/repaired theorem targets (`sorry` placeholders only) |
| [`Solution.lean`](Solution.lean) | Complete `sorry`-free, `native_decide`-free Lean 4 proofs of both Challenge theorems |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`paper/wowii-399c-disproof.pdf`](paper/wowii-399c-disproof.pdf) | Compiled mathematical paper (human-readable proofs of `G₁₁`, `Hₚ`, and the sharp repair) |
| [`paper/wowii-399c-disproof.tex`](paper/wowii-399c-disproof.tex) | LaTeX source for `wowii-399c-disproof.pdf` |
| [`paper/wowii-399c-disproof.md`](paper/wowii-399c-disproof.md) | Markdown companion version of the mathematical note |
| [`CITATION.cff`](CITATION.cff) | Standard academic citation metadata |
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

This discovery and formalization were produced jointly by **Lucas Daniel Flowers** (human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which autonomously executed the candidate survey, counterexample construction, sharp repaired theorem discovery, Lean 4 formalization, and multi-kernel verification audit. In compliance with Mathlib and Palomar Registry authorship policies, `project.authors` in [`formalization.yaml`](formalization.yaml) lists the responsible human author while `automation` and `review` document Antigravity's full contributions.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
