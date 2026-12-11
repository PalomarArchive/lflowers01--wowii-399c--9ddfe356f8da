/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Disproof and Sharp Repair of WOWII Conjecture 399c

Conjecture 399c of E. DeLaViña's *Written on the Wall II* (conjectures of Graffiti.pc) asserts
that for every simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \frac{2}{3} \mathrm{WP}(\overline{G}) + 2|M|,$$
where $\gamma_2(G)$ is the 2-domination number, $\mathrm{WP}(\overline{G})$ is the largest
$1 \le k \le n$ with $k + d_k \le n$ for the nondecreasing degree sequence $d_1 \le \dots \le d_n$
of $G$, and $M$ is the set of vertices $v$ attaining minimum local independence $\alpha(G[N(v)])$.

1. `conjecture399c` states the negation of the exact statement from
   `FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean` (commit `85d07e565cad` of
   `google-deepmind/formal-conjectures`): Conjecture 399c is **false** (refuted at minimum order
   $n = 11$ by an edge-minimal 31-edge connected graph $G_{11}$ with $\gamma_2 = 5$,
   $\mathrm{WP}(\overline{G}) = 4$, and $|M| = 1$, where $5 > 14/3$).
2. `repaired_conjecture399c` states the sharp Pareto-optimal repaired inequality: for every
   nonempty finite simple graph $G$,
   $$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M|,$$
   which is tight ($5 = 4 + 1$) on $G_{11}$.

The definitions `IsKDominating`, `kDominationNumber`, `degreeSequence`, and `indepNeighborsCard`
are copied verbatim from `google-deepmind/formal-conjectures` (`Domination.lean`, `Degrees.lean`,
and `IndependentSet.lean` at commit `85d07e565cad`). The `sorry` placeholders mark the Challenge
obligations to be proved by `Solution.lean`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D` (verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`). -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set
(verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`). -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

/-- The degree sequence of a graph, sorted in nondecreasing order
(verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`). -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- Independence number of the neighbourhood of `v`
(verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/IndependentSet.lean`). -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture399c

open SimpleGraph

/--
WOWII Conjecture 399c is false: it is not the case that every simple connected graph $G$ on
$n > 2$ vertices satisfies $\gamma_2(G) \le \frac{2}{3} \mathrm{WP}(\overline{G}) + 2|M|$.

This is the exact negation of `WrittenOnTheWallII.GraphConjecture399c.conjecture399c` from
`google-deepmind/formal-conjectures` (`85d07e565cad`).
-/
theorem conjecture399c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  sorry

/--
Sharp repaired WOWII Conjecture 399c: for every nonempty finite simple graph $G$,
$$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M|,$$
replacing $(2/3, 2)$ by the Pareto-optimal coefficients $(1, 1)$.
-/
theorem repaired_conjecture399c (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
    let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
    (G.kDominationNumber 2 : ℝ) ≤ WP + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture399c
