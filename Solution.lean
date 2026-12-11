/-
Copyright 2025 The Formal Conjectures Authors.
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
# Solution: Disproof and Sharp Repair of WOWII Conjecture 399c

This module proves both obligations stated in `Challenge.lean`:

1. `WrittenOnTheWallII.GraphConjecture399c.conjecture399c`: Conjecture 399c of E. DeLaViña's
   *Written on the Wall II* (conjectures of Graffiti.pc) is **false**, refuted by the 11-vertex,
   31-edge connected graph `G11` (`graph6` for the `0..10` labeling: `JoZfnjtrwC?`) with $\gamma_2(G_{11}) = 5$,
   $\mathrm{WP}(\overline{G_{11}}) = 4$, and $|M(G_{11})| = 1$ (since $5 > 14/3 = \frac{2}{3}(4) + 2(1)$;
   these invariant evaluations in `Solution.lean` also verify equality $5 = 4 + 1$ in the
   repaired bound on `G11`).
2. `WrittenOnTheWallII.GraphConjecture399c.repaired_conjecture399c`: For every nonempty finite
   simple graph $G$,
   $$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M(G)|,$$
   via the universal bound $\gamma_2(G) \le \mathrm{WP}(\overline{G}) + 1$ and nonemptiness of $M(G)$.

No `sorry` or `native_decide` is used.
-/

@[expose] public section

/-! ## 1. Verbatim Challenge Definitions -/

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
(verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean`). -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end SimpleGraph

/-! ## 2. Auxiliary Combinatorial Lemmas and Counterexample `G11` -/

namespace Palomar399c

set_option linter.unusedSectionVars false

open Finset SimpleGraph

section GeneralBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound on `kDominationNumber` from a `k`-dominating set
(restating `SimpleGraph.kDominationNumber_le_of_isKDominating` from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` at `85d07e565cad`, in
`namespace Palomar399c` with section instances `[Fintype V] [DecidableEq V]` retained). -/
theorem kDominationNumber_le_of_isKDominating (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {D : Finset V} (hD : G.IsKDominating k D) :
    G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

theorem le_kDominationNumber_of_forall (G : SimpleGraph V) [DecidableRel G.Adj]
    {k m : ℕ} (h : ∀ D : Finset V, G.IsKDominating k D → m ≤ D.card) :
    m ≤ G.kDominationNumber k := by
  have hne : {n | ∃ D : Finset V, G.IsKDominating k D ∧ D.card = n}.Nonempty :=
    ⟨_, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, rfl⟩
  obtain ⟨D, hD, hc⟩ := Nat.sInf_mem hne
  exact (h D hD).trans_eq hc

/-- The full vertex set `Finset.univ` is `k`-dominating, bounding `kDominationNumber` by `|V|`
(restating `SimpleGraph.kDominationNumber_le_card` from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` at `85d07e565cad`, in
`namespace Palomar399c` with section instance `[DecidableEq V]` retained). -/
theorem kDominationNumber_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.kDominationNumber k ≤ Fintype.card V := by
  simpa using kDominationNumber_le_of_isKDominating G
    (k := k) (D := Finset.univ) (fun v hv => absurd (Finset.mem_univ v) hv)

theorem sorted_le_getElem {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) : L[i] ≤ L[j] := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i j hi hj h

theorem sorted_getElem_le_iff {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k < L.length) (t : ℕ) :
    L[k] ≤ t ↔ k + 1 ≤ L.countP (fun x => decide (x ≤ t)) := by
  constructor
  · intro h
    have hall : ∀ x ∈ L.take (k + 1), decide (x ≤ t) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have hj' : j ≤ k := by omega
      simpa using (sorted_le_getElem hs _ hk hj').trans h
    have h1 := (List.countP_eq_length).mpr hall
    have h2 := (List.take_sublist (k + 1) L).countP_le (p := fun x => decide (x ≤ t))
    rw [h1, List.length_take] at h2
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hnone : ∀ x ∈ L.drop k, ¬ decide (x ≤ t) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      have := sorted_le_getElem hs hk (show k + j < L.length by omega) (Nat.le_add_right k j)
      simp only [decide_eq_true_eq, not_le]
      omega
    have h0 := (List.countP_eq_zero).mpr hnone
    have hsplit := List.countP_append (p := fun x => decide (x ≤ t)) (l₁ := L.take k) (l₂ := L.drop k)
    rw [List.take_append_drop, h0] at hsplit
    have h3 := List.countP_le_length (p := fun x => decide (x ≤ t)) (l := L.take k)
    rw [List.length_take] at h3
    omega

theorem le_sorted_getElem_iff {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k < L.length) (t : ℕ) :
    t ≤ L[k] ↔ L.length - k ≤ L.countP (fun x => decide (t ≤ x)) := by
  constructor
  · intro h
    have hall : ∀ x ∈ L.drop k, decide (t ≤ x) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      simpa using h.trans
        (sorted_le_getElem hs hk (show k + j < L.length by omega) (Nat.le_add_right k j))
    have h1 := (List.countP_eq_length).mpr hall
    have h2 := (List.drop_sublist k L).countP_le (p := fun x => decide (t ≤ x))
    rw [h1, List.length_drop] at h2
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hnone : ∀ x ∈ L.take (k + 1), ¬ decide (t ≤ x) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have := sorted_le_getElem hs (by omega) hk (show j ≤ k by omega)
      simp only [decide_eq_true_eq, not_le]
      omega
    have h0 := (List.countP_eq_zero).mpr hnone
    have hsplit := List.countP_append (p := fun x => decide (t ≤ x)) (l₁ := L.take (k + 1))
      (l₂ := L.drop (k + 1))
    rw [List.take_append_drop, h0] at hsplit
    have h3 := List.countP_le_length (p := fun x => decide (t ≤ x)) (l := L.drop (k + 1))
    rw [List.length_drop] at h3
    omega

theorem degreeSequence_pairwise (G : SimpleGraph V) [DecidableRel G.Adj] :
    (SimpleGraph.degreeSequence G).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem length_degreeSequence (G : SimpleGraph V) [DecidableRel G.Adj] :
    (SimpleGraph.degreeSequence G).length = Fintype.card V := by
  simp [SimpleGraph.degreeSequence, Multiset.length_sort, Finset.card_univ]

theorem countP_degreeSequence (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → Prop) [DecidablePred p] :
    (SimpleGraph.degreeSequence G).countP (fun x => decide (p x)) =
      (Finset.univ.filter (fun v => p (G.degree v))).card := by
  have h1 : Multiset.countP p (Finset.univ.val.map fun v => G.degree v) =
      (SimpleGraph.degreeSequence G).countP (fun x => decide (p x)) := by
    rw [SimpleGraph.degreeSequence]
    conv_lhs => rw [← Multiset.sort_eq (Finset.univ.val.map fun v => G.degree v) (· ≤ ·)]
    rw [Multiset.coe_countP]
  rw [← h1, Multiset.countP_map]
  rfl

theorem add_dk_le_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    k + (SimpleGraph.degreeSequence G).getD (k - 1) 0 ≤ Fintype.card V ↔
      k ≤ (Finset.univ.filter (fun v => G.degree v + k ≤ Fintype.card V)).card := by
  have hlt : k - 1 < (SimpleGraph.degreeSequence G).length := by
    rw [length_degreeSequence]; omega
  have hget : (SimpleGraph.degreeSequence G).getD (k - 1) 0 =
      (SimpleGraph.degreeSequence G)[k - 1] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hget]
  have h := sorted_getElem_le_iff (degreeSequence_pairwise G) hlt (Fintype.card V - k)
  have hc := countP_degreeSequence G (fun x => x ≤ Fintype.card V - k)
  rw [hc] at h
  have hf : (Finset.univ.filter (fun v => G.degree v ≤ Fintype.card V - k)) =
      (Finset.univ.filter (fun v => G.degree v + k ≤ Fintype.card V)) := by
    apply Finset.filter_congr; intro v _; omega
  rw [hf] at h
  constructor
  · intro h1; have := h.mp (by omega); omega
  · intro h1; have := h.mpr (by omega); omega

noncomputable def wpValue (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter fun k =>
    0 < k ∧ k + (SimpleGraph.degreeSequence G).getD (k - 1) 0 ≤ Fintype.card V).sup id

theorem wpValue_eq_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    wpValue G = ((Finset.range (Fintype.card V + 1)).filter fun k =>
      0 < k ∧ k ≤ (Finset.univ.filter (fun v => G.degree v + k ≤ Fintype.card V)).card).sup id := by
  unfold wpValue
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hk0 : 0 < k
  · simp only [hk0, true_and]
    exact add_dk_le_iff G (by omega) (by omega)
  · simp [hk0]

theorem exists_subset_of_card_le : ∀ (H : Finset V) (k : ℕ),
    k ≤ H.card → ∃ S, S ⊆ H ∧ S.card = k := by
  intro H
  induction H using Finset.induction_on with
  | empty =>
    intro k hk
    simp at hk
    exact ⟨∅, Finset.Subset.refl _, by simp [hk]⟩
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rcases k with _ | k
    · exact ⟨∅, Finset.empty_subset _, Finset.card_empty⟩
    · obtain ⟨S, hSs, hSc⟩ := ih k (by omega)
      refine ⟨insert a S, Finset.insert_subset_insert a hSs, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => ha (hSs h)), hSc]

theorem card_sub_le_card_sdiff (A B : Finset V) : A.card - B.card ≤ (A \ B).card := by
  have h1 : A.card ≤ ((A \ B) ∪ B).card := Finset.card_le_card (by
    intro x hx
    by_cases hxB : x ∈ B <;> simp [hx, hxB])
  have h2 : ((A \ B) ∪ B).card ≤ (A \ B).card + B.card := Finset.card_union_le (A \ B) B
  omega

/-- Helper bound `G.kDominationNumber 2 ≤ wpValue G + 1` for any finite `V` (proved without a
`Nonempty V` hypothesis; when `V` is nonempty, `wpValue G` equals $\mathrm{WP}(\overline{G})$,
giving $\gamma_2(G) \le \mathrm{WP}(\overline{G}) + 1$, cf. DeLaViña and Pepper 2012, Corollary 2.2,
whereas `[Nonempty α]` enters `repaired_conjecture399c` via `1 ≤ M.card`). -/
theorem twoDomination_le_wp_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.kDominationNumber 2 ≤ wpValue G + 1 := by
  set n := Fintype.card V
  set w := wpValue G
  by_cases hhigh : n ≤ w + 1
  · exact (kDominationNumber_le_card G 2).trans hhigh
  · have hw_lt : w < (SimpleGraph.degreeSequence G).length := by
      rw [length_degreeSequence]; omega
    have hnot_le : ¬ ((w + 1) + (SimpleGraph.degreeSequence G).getD w 0 ≤ n) := by
      intro hle
      have hmem : w + 1 ∈ (Finset.range (n + 1)).filter (fun k =>
          0 < k ∧ k + (SimpleGraph.degreeSequence G).getD (k - 1) 0 ≤ n) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by simpa using hle⟩
      have hsup : w + 1 ≤ w := Finset.le_sup (f := id) hmem
      omega
    have hget : (SimpleGraph.degreeSequence G).getD w 0 = (SimpleGraph.degreeSequence G)[w] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_lt]
    have hdeg_ge : n - w ≤ (SimpleGraph.degreeSequence G)[w] := by omega
    have hcount := (le_sorted_getElem_iff (degreeSequence_pairwise G) hw_lt (n - w)).mp hdeg_ge
    rw [length_degreeSequence, countP_degreeSequence G (fun x => n - w ≤ x)] at hcount
    set H := Finset.univ.filter (fun v : V => n - w ≤ G.degree v)
    obtain ⟨S, hSH, hScard⟩ := exists_subset_of_card_le H (n - w - 1) (by omega)
    let D : Finset V := Sᶜ
    have hDcard : D.card = w + 1 := by
      rw [Finset.card_compl, hScard]
      omega
    have hDom : G.IsKDominating 2 D := by
      intro v hvD
      have hvS : v ∈ S := by simpa [D] using hvD
      have hvH : v ∈ H := hSH hvS
      have hdeg_v : n - w ≤ G.degree v := (Finset.mem_filter.mp hvH).2
      have hfilter_eq : D.filter (G.Adj v) = G.neighborFinset v \ S.erase v := by
        ext u
        simp only [D, Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff,
          Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨huS, hadj⟩
          exact ⟨hadj, fun h => huS h.2⟩
        · rintro ⟨hadj, hnot⟩
          refine ⟨fun huS => hnot ⟨?_, huS⟩, hadj⟩
          rintro rfl
          exact G.loopless.irrefl _ hadj
      rw [hfilter_eq]
      have hsdiff := card_sub_le_card_sdiff (G.neighborFinset v) (S.erase v)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvS, hScard] at hsdiff
      omega
    exact (kDominationNumber_le_of_isKDominating G hDom).trans_eq hDcard

theorem exists_min_on_finset (f : V → ℕ) :
    ∀ (s : Finset V), s.Nonempty → ∃ v ∈ s, ∀ w ∈ s, f v ≤ f w := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun w hw => by rw [Finset.mem_singleton.mp hw]⟩
    · obtain ⟨v, hvs, hvmin⟩ := ih hs
      by_cases hav : f a ≤ f v
      · refine ⟨a, Finset.mem_insert_self a s, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact le_rfl
        · exact hav.trans (hvmin w hws)
      · refine ⟨v, Finset.mem_insert_of_mem hvs, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hws
        · omega
        · exact hvmin w hws

/-- Predicate stating that `S` is pairwise non-adjacent (independent) in `G`. -/
def IsIndep (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Decidable (IsIndep G S) := by
  unfold IsIndep; infer_instance

/-- Computable open-neighbourhood independence number for finite checks. -/
def localIndep (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.neighborFinset v).powerset.filter (IsIndep G)).sup Finset.card

theorem card_le_localIndep (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {S : Finset V} (hS : S ⊆ G.neighborFinset v) (hI : IsIndep G S) :
    S.card ≤ localIndep G v :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hI⟩)

theorem exists_localIndep (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∃ S, S ⊆ G.neighborFinset v ∧ IsIndep G S ∧ S.card = localIndep G v := by
  have hne : ((G.neighborFinset v).powerset.filter (IsIndep G)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsIndep]⟩⟩
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, he.symm⟩

theorem localIndep_eq_indepNeighborsCard (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    localIndep G v = SimpleGraph.indepNeighborsCard G v := by
  classical
  unfold SimpleGraph.indepNeighborsCard
  apply le_antisymm
  · obtain ⟨S, hS, hI, hc⟩ := exists_localIndep G v
    rw [← hc]
    let T : Finset (G.neighborSet v) := S.subtype (· ∈ G.neighborSet v)
    have hT : T.card = S.card := by
      rw [Finset.card_subtype]; congr 1
      exact Finset.filter_true_of_mem (fun x hx =>
        (G.mem_neighborSet v x).mpr ((G.mem_neighborFinset v x).mp (hS hx)))
    rw [← hT]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro a ha b hb _ hab
    have ha' : (a : V) ∈ S := by simpa [T] using ha
    have hb' : (b : V) ∈ S := by simpa [T] using hb
    exact hI a ha' b hb' hab
  · obtain ⟨T, hT⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
    rw [← hT.card_eq]
    have hle := card_le_localIndep G v (S := T.map (Function.Embedding.subtype _))
      (by intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact (G.mem_neighborFinset v y.val).mpr ((G.mem_neighborSet v y.val).mp y.property))
      (by
        intro u hu w hw huw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
        have hab : a ≠ b := by rintro rfl; exact G.loopless.irrefl _ huw
        exact hT.isIndepSet ha hb hab huw)
    simpa using hle

end GeneralBounds

section CounterexampleG11

def ofEdges (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => (i.val, j.val) ∈ E)

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (ofEdges n E).Adj :=
  fun i j => decidable_of_iff (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E))
    (SimpleGraph.fromRel_adj (fun a b : Fin n => (a.val, b.val) ∈ E) i j).symm

/-- The 31 edges of the 11-vertex connected counterexample `G11` (`JoZfnjtrwC?`) to Conjecture 399c. -/
def g11Edges : List (ℕ × ℕ) :=
  [ (0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
    (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
    (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
    (3, 6), (3, 7), (3, 8),
    (4, 9),
    (5, 6), (5, 7), (5, 8), (5, 9),
    (6, 9), (6, 10),
    (7, 8), (7, 9),
    (8, 9) ]

abbrev G11 : SimpleGraph (Fin 11) := ofEdges 11 g11Edges

def nbG11 : Fin 11 → List (Fin 11)
  | 0  => [1, 2, 5, 6, 7, 8, 9]
  | 1  => [0, 4, 5, 6, 7, 8, 9]
  | 2  => [0, 4, 5, 6, 7, 8]
  | 3  => [6, 7, 8]
  | 4  => [1, 2, 9]
  | 5  => [0, 1, 2, 6, 7, 8, 9]
  | 6  => [0, 1, 2, 3, 5, 9, 10]
  | 7  => [0, 1, 2, 3, 5, 8, 9]
  | 8  => [0, 1, 2, 3, 5, 7, 9]
  | 9  => [0, 1, 4, 5, 6, 7, 8]
  | 10 => [6]

set_option maxRecDepth 20000 in
theorem adj_iff_mem_nbG11 : ∀ v u : Fin 11, G11.Adj v u ↔ u ∈ nbG11 v := by decide +kernel

theorem nbG11_nodup : ∀ v : Fin 11, (nbG11 v).Nodup := by decide +kernel

theorem reach_from_6 (v : Fin 11) : G11.Reachable 6 v := by
  have a : ∀ x y : Fin 11, G11.Adj x y → G11.Reachable x y := fun _ _ h => h.reachable
  fin_cases v
  · exact a 6 0 (by decide)
  · exact a 6 1 (by decide)
  · exact a 6 2 (by decide)
  · exact a 6 3 (by decide)
  · exact (a 6 9 (by decide)).trans (a 9 4 (by decide))
  · exact a 6 5 (by decide)
  · exact SimpleGraph.Reachable.refl _
  · exact (a 6 9 (by decide)).trans (a 9 7 (by decide))
  · exact (a 6 9 (by decide)).trans (a 9 8 (by decide))
  · exact a 6 9 (by decide)
  · exact a 6 10 (by decide)

theorem G11_connected : G11.Connected :=
  ⟨fun u v => (reach_from_6 u).symm.trans (reach_from_6 v)⟩

set_option maxRecDepth 100000 in
theorem wpValue_G11 : wpValue G11 = 4 := by
  rw [wpValue_eq_count]
  simp only [Fintype.card_fin]
  decide +kernel

def nbAlpha : Fin 11 → ℕ
  | 0  => 2
  | 1  => 3
  | 2  => 3
  | 3  => 2
  | 4  => 2
  | 5  => 2
  | 6  => 4
  | 7  => 3
  | 8  => 3
  | 9  => 3
  | 10 => 1

set_option maxRecDepth 100000 in
theorem localIndep_G11_eq (v : Fin 11) : localIndep G11 v = nbAlpha v := by
  fin_cases v <;> decide +kernel

theorem minLocalIndepSet_G11 :
    (Finset.univ.filter fun v : Fin 11 =>
      ∀ w : Fin 11, SimpleGraph.indepNeighborsCard G11 v ≤ SimpleGraph.indepNeighborsCard G11 w) =
    ({10} : Finset (Fin 11)) := by
  have hrew : ∀ u : Fin 11, SimpleGraph.indepNeighborsCard G11 u = nbAlpha u := fun u =>
    (localIndep_eq_indepNeighborsCard G11 u).symm.trans (localIndep_G11_eq u)
  have hflt : (Finset.univ.filter fun v : Fin 11 =>
      ∀ w : Fin 11, SimpleGraph.indepNeighborsCard G11 v ≤ SimpleGraph.indepNeighborsCard G11 w) =
    (Finset.univ.filter fun v : Fin 11 => ∀ w : Fin 11, nbAlpha v ≤ nbAlpha w) := by
    apply Finset.filter_congr
    intro v _
    simp only [hrew]
  rw [hflt]
  decide +kernel

theorem card_filter_toFinset {α : Type*} [DecidableEq α] (D : Finset α) :
    ∀ L : List α, L.Nodup →
      (L.toFinset.filter (· ∈ D)).card = L.countP (fun u => decide (u ∈ D))
  | [], _ => by simp
  | a :: L, h => by
    rw [List.nodup_cons] at h
    have ih := card_filter_toFinset D L h.2
    rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
    by_cases ha : a ∈ D
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [h.1]), ih]; simp
    · simp only [ha, ↓reduceIte]
      rw [ih]; simp

theorem card_filter_adj_G11 (D : Finset (Fin 11)) (v : Fin 11) :
    (D.filter (G11.Adj v)).card = (nbG11 v).countP (fun u => decide (u ∈ D)) := by
  rw [← card_filter_toFinset D (nbG11 v) (nbG11_nodup v)]
  congr 1
  ext u
  simp only [Finset.mem_filter, List.mem_toFinset, adj_iff_mem_nbG11]
  exact and_comm

theorem card_eq_countP_G11 (D : Finset (Fin 11)) :
    D.card = (List.finRange 11).countP (fun u => decide (u ∈ D)) := by
  rw [← card_filter_toFinset D _ (List.nodup_finRange 11)]
  congr 1
  ext u
  simp

theorem isKDominating_G11_iff (D : Finset (Fin 11)) :
    G11.IsKDominating 2 D ↔
      ∀ v : Fin 11, v ∉ D → 2 ≤ (nbG11 v).countP (fun u => decide (u ∈ D)) := by
  unfold SimpleGraph.IsKDominating
  simp only [card_filter_adj_G11]

set_option maxRecDepth 100000 in
theorem key_bool_G11 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
    (∀ v : Fin 11, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] v = false →
      2 ≤ (nbG11 v).countP ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]) →
    5 ≤ (List.finRange 11).countP ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] := by
  decide +kernel

theorem five_le_card_G11 (D : Finset (Fin 11)) (hD : G11.IsKDominating 2 D) :
    5 ≤ D.card := by
  set f : Fin 11 → Bool := fun u => decide (u ∈ D) with hf
  have hvec : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10] = f := by
    funext i; fin_cases i <;> rfl
  have hk := key_bool_G11 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)
  rw [hvec] at hk
  rw [card_eq_countP_G11]
  apply hk
  intro v hv
  have hv' : v ∉ D := by simpa [hf] using hv
  exact (isKDominating_G11_iff D).mp hD v hv'

theorem twoDom_witness_G11 : G11.IsKDominating 2 ({0, 1, 2, 3, 10} : Finset (Fin 11)) := by
  rw [isKDominating_G11_iff]
  decide +kernel

theorem kDominationNumber_G11 : G11.kDominationNumber 2 = 5 := by
  apply le_antisymm
  · exact (kDominationNumber_le_of_isKDominating G11 twoDom_witness_G11).trans (by decide)
  · exact le_kDominationNumber_of_forall G11 five_le_card_G11

end CounterexampleG11

end Palomar399c

/-! ## 3. Main Challenge Theorems -/

namespace WrittenOnTheWallII.GraphConjecture399c

open SimpleGraph

/--
WOWII Conjecture 399c is false: `G11` on 11 vertices is connected and has
$\gamma_2(G_{11}) = 5 > 14/3 = \frac{2}{3} \cdot 4 + 2 \cdot 1$.
-/
theorem conjecture399c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  intro h
  have hle := h (Fin 11) Palomar399c.G11 Palomar399c.G11_connected (by simp)
  dsimp only at hle
  have hwp : ((Finset.range (Fintype.card (Fin 11) + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence Palomar399c.G11).getD (k - 1) 0 ≤ Fintype.card (Fin 11)).sup id = 4 :=
    Palomar399c.wpValue_G11
  rw [Palomar399c.kDominationNumber_G11, hwp] at hle
  have hle2 : ((5 : ℕ) : ℝ) ≤ 2 / 3 * ((4 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) := by
    refine hle.trans_eq ?_
    congr 1
    congr 1
    congr 1
    rw [← Finset.card_singleton (10 : Fin 11)]
    congr 1
    rw [← Palomar399c.minLocalIndepSet_G11]
    ext v
    simp only [Finset.mem_filter]
  norm_num at hle2

/--
Repaired WOWII Conjecture 399c: for every nonempty finite simple graph $G$,
$$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M(G)|.$$
-/
theorem repaired_conjecture399c (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
    let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
    (G.kDominationNumber 2 : ℝ) ≤ WP + M.card := by
  dsimp only
  set WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
    0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
  set M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
  have hdom : G.kDominationNumber 2 ≤ WP + 1 := Palomar399c.twoDomination_le_wp_add_one G
  obtain ⟨v, _, hvmin⟩ := Palomar399c.exists_min_on_finset
    (indepNeighborsCard G) Finset.univ Finset.univ_nonempty
  have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun w => hvmin w (Finset.mem_univ w)⟩
  have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨v, hvM⟩
  have hnat : G.kDominationNumber 2 ≤ WP + M.card := by omega
  exact_mod_cast hnat

end WrittenOnTheWallII.GraphConjecture399c
