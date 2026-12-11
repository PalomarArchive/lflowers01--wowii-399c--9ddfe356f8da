# Disproof and Sharp Pareto-Optimal Repair of Written on the Wall II Conjecture 399c

[![Palomar Mechanical Preflight](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/wowii-399c/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code)  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` · Zero `native_decide`

---

## Overview

**Conjecture 399c** of Ermelinda DeLaViña's *Written on the Wall II* (conjectures of `Graffiti.pc`; formalized as `@[category research open]` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/85d07e565cad/FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean)) proposes that for every simple connected graph $G$ on $n > 2$ vertices,

$$\gamma_2(G) \le \frac{2}{3}\,\mathrm{WP}(\overline{G}) + 2|M(G)|,$$

where:
- $\gamma_2(G)$ is the **2-domination number** of $G$ (`SimpleGraph.kDominationNumber G 2`),
- $\mathrm{WP}(\overline{G}) = \max\{1 \le k \le n : k + d_k \le n\}$ for the nondecreasing degree sequence $d_1 \le d_2 \le \dots \le d_n$ of $G$ (`SimpleGraph.degreeSequence G`), and
- $M(G) = \arg\min_{v \in V(G)} \alpha(G[N(v)])$ is the set of vertices minimizing open-neighborhood independence (`SimpleGraph.indepNeighborsCard G v`).

Exhaustive `nauty` enumeration over all $11{,}716{,}571$ connected graphs on $3 \le n \le 10$ vertices finds zero counterexamples. At $n = 11$, however, the conjecture **fails**.

This repository provides a complete, kernel-verified Lean 4 resolution matching the [Palomar Formalization Registry](https://palomar-registry.org) Challenge/Solution specification:

1. **`WrittenOnTheWallII.GraphConjecture399c.conjecture399c` (Disproof):** Proves the exact negation of the `formal-conjectures` statement on an **11-vertex, 31-edge** connected graph $G_{11}$ (graph6 `JoZfnjtrwC?`, minimum possible vertex order $n = 11$, edge-minimal among 11-vertex counterexamples):
   - Degree sequence: $[1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7]$ $\implies$ $\mathrm{WP}(\overline{G_{11}}) = 4$,
   - Neighborhood independence values: $[2, 3, 3, 2, 2, 2, 4, 3, 3, 3, 1]$ $\implies$ $M(G_{11}) = \{10\}$, $|M(G_{11})| = 1$,
   - 2-domination number: $\gamma_2(G_{11}) = 5$ (attained by $\{0, 1, 2, 3, 10\}$),
   - Violation: $\gamma_2(G_{11}) = 5 > \frac{14}{3} = \frac{2}{3}(4) + 2(1)$.
2. **`WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c` (Sharp Pareto-Optimal Repair):** Proves universally for **every** nonempty finite simple graph $G$ (without even requiring connectivity or $n > 2$) that
   $$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + 1 \le \mathrm{WP}(\overline{G}) + |M(G)|.$$
   Moreover, equality $5 = 4 + 1$ holds on $G_{11}$, and an infinite family $H_p$ ($n = 3p + 3$, $p \ge 5$) documented in [`paper/wowii-399c-disproof.md`](paper/wowii-399c-disproof.md) satisfies $\mathrm{WP}(\overline{H_p}) = p + 2$, $|M(H_p)| = 1$, and $\gamma_2(H_p) \ge p + 2$, showing that the original conjecture's deficit grows without bound ($3\gamma_2(H_p) - (2\,\mathrm{WP}(\overline{H_p}) + 6|M(H_p)|) \ge p - 4 \to +\infty$) and that any linear bound $\gamma_2(G) \le c\,\mathrm{WP}(\overline{G}) + C|M(G)|$ valid for all connected graphs must have $c \ge 1$ and $c + C \ge 5/4$ (with $(1, 1)$ optimal in integers).

---

## Repository Layout

| Path | Description |
|---|---|
| `Challenge.lean` | Verbatim helper definitions and negated/repaired theorem targets (`sorry` placeholders only) |
| `Solution.lean` | Complete `sorry`-free, `native_decide`-free Lean 4 proofs of both Challenge theorems |
| `comparator.json` | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` vs `Solution` |
| `formalization.yaml` | Schema `v0.4` metadata for the Palomar Formalization Registry |
| `paper/wowii-399c-disproof.md` | Self-contained mathematical note (counterexample $G_{11}$, infinite family $H_p$, and sharp repair proof) |
| `.github/workflows/palomar-preflight.yml` | Pinned Palomar mechanical preflight workflow |

---

## Building Locally

```bash
lake exe cache get
lake build Challenge Solution
```

Both declarations in `Solution.lean` depend only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

This discovery and formalization were produced jointly by **Lucas Daniel Flowers** (human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which autonomously executed the candidate survey, counterexample construction, repaired theorem discovery, Lean 4 formalization, and multi-kernel verification audit. In compliance with Mathlib and Palomar Registry authorship policies, `project.authors` in `formalization.yaml` lists the responsible human author while `automation` and `review` document Antigravity's full role.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
