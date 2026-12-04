import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

open Finset SimpleGraph

namespace Erdos128Order24SeventyFiveCases

private def supports : Fin 4 → List ℕ := ![
  [5, 9, 17, 33, 33, 33, 6, 10, 10, 10, 18, 34, 20, 20, 20, 36, 24, 40],
  [5, 9, 17, 33, 33, 33, 6, 6, 10, 10, 18, 34, 20, 20, 36, 24, 24, 40],
  [5, 9, 17, 17, 33, 33, 6, 6, 10, 10, 18, 34, 20, 36, 36, 24, 24, 40],
  [5, 9, 9, 17, 33, 33, 6, 6, 10, 18, 18, 34, 20, 36, 36, 24, 24, 40]]

private def support (c : Fin 4) (v : ℕ) : ℕ := (supports c)[v - 6]?.getD 0

private def upperBefore (c : Fin 4) (u v : ℕ) : Bool :=
  if u < 6 then
    if v < 6 then u / 2 == v / 2 else (support c v).testBit u
  else
    support c u &&& support c v == 0

/-- Every allowed edge for one of the four high-neighborhood patterns. -/
def upperGraph (c : Fin 4) : SimpleGraph (Fin 24) where
  Adj u v := u ≠ v ∧ upperBefore c (min u.val v.val) (max u.val v.val) = true
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

instance (c : Fin 4) : DecidableRel (upperGraph c).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ = true))

private theorem compare_induced_card (G U : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    [DecidableRel U.Adj] (hG : G ≤ U) (S : Finset (Fin 24)) :
    (G.induce (S : Set (Fin 24))).edgeFinset.card ≤
      (U.induce (S : Set (Fin 24))).edgeFinset.card := by
  rw [← G.card_filter_edgeFinset_toFinset_subset, ← U.card_filter_edgeFinset_toFinset_subset]
  apply Finset.card_le_card
  intro e he
  obtain ⟨u, v⟩ := e
  obtain ⟨he, hs⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hG (mem_edgeFinset.mp he)), hs⟩

private theorem forced_adj (G U : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    [DecidableRel U.Adj] (hG : G ≤ U) (S : Finset (Fin 24))
    (hDense : 12 ≤ (G.induce (S : Set (Fin 24))).edgeFinset.card)
    (hTight : (U.induce (S : Set (Fin 24))).edgeFinset.card = 12)
    {u v : Fin 24} (hu : u ∈ S) (hv : v ∈ S) (huv : U.Adj u v) : G.Adj u v := by
  let actual := G.edgeFinset.filter (fun e => e.toFinset ⊆ S)
  let allowed := U.edgeFinset.filter (fun e => e.toFinset ⊆ S)
  have hSub : actual ⊆ allowed := by
    intro e he
    obtain ⟨x, y⟩ := e
    obtain ⟨he, hs⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hG (mem_edgeFinset.mp he)), hs⟩
  have hCards : allowed.card ≤ actual.card := by
    dsimp [actual, allowed]
    rw [G.card_filter_edgeFinset_toFinset_subset, U.card_filter_edgeFinset_toFinset_subset, hTight]
    exact hDense
  have hEq : actual = allowed := Finset.eq_of_subset_of_card_le hSub hCards
  have hEdge : s(u, v) ∈ allowed := by
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr huv, ?_⟩
    intro w hw
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
    · exact hu
    · exact hv
  rw [← hEq] at hEdge
  exact mem_edgeFinset.mp (Finset.mem_filter.mp hEdge).1

private def firstSparse : Finset (Fin 24) := {0, 1, 3, 5, 6, 8, 12, 16, 18, 19, 20, 21}
private def secondSparse : Finset (Fin 24) := {1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 17, 20}
private def thirdFirst : Finset (Fin 24) := {1, 2, 3, 5, 6, 7, 8, 9, 16, 18, 21, 22}
private def thirdSecond : Finset (Fin 24) := {0, 1, 2, 3, 4, 6, 10, 11, 17, 19, 20, 23}
private def fourthFirst : Finset (Fin 24) := {0, 3, 4, 5, 6, 12, 13, 15, 17, 18, 19, 20}
private def fourthSecond : Finset (Fin 24) := {1, 2, 4, 6, 7, 8, 9, 10, 11, 21, 22, 23}

/-- The four high-neighborhood patterns at 75 edges force a sparse half. -/
theorem four_patterns_sparse_half (c : Fin 4) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hG : G ≤ upperGraph c)
    (hOrdinary : ((G.neighborFinset 6).filter (fun w => 6 ≤ w.val)).card ≤ 4) :
    ∃ S : Finset (Fin 24), S.card = 12 ∧ (G.induce (S : Set (Fin 24))).edgeFinset.card ≤ 11 := by
  by_contra! hDense
  fin_cases c
  · have hActual := hDense firstSparse (by decide)
    have hCount := compare_induced_card G (upperGraph 0) hG firstSparse
    have hUpper : ((upperGraph 0).induce (firstSparse : Set (Fin 24))).edgeFinset.card ≤ 11 := by
      decide +kernel
    omega
  · have hActual := hDense secondSparse (by decide)
    have hCount := compare_induced_card G (upperGraph 1) hG secondSparse
    have hUpper : ((upperGraph 1).induce (secondSparse : Set (Fin 24))).edgeFinset.card ≤ 11 := by
      decide +kernel
    omega
  · have hForced1 (v : Fin 24) (hv : v ∈ thirdFirst) (ha : (upperGraph 2).Adj 6 v) :
        G.Adj 6 v := by
      exact forced_adj G (upperGraph 2) hG thirdFirst (by have := hDense thirdFirst (by decide); omega)
        (by decide +kernel) (by decide) hv ha
    have hForced2 (v : Fin 24) (hv : v ∈ thirdSecond) (ha : (upperGraph 2).Adj 6 v) :
        G.Adj 6 v := by
      exact forced_adj G (upperGraph 2) hG thirdSecond
        (by have := hDense thirdSecond (by decide); omega) (by decide +kernel) (by decide) hv ha
    have hSub : ({16, 17, 21, 22, 23} : Finset (Fin 24)) ⊆
        (G.neighborFinset 6).filter (fun w => 6 ≤ w.val) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced1 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced2 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced1 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced1 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced2 _ (by decide) (by decide)), by decide⟩
    have hFive : 5 ≤ ((G.neighborFinset 6).filter (fun w => 6 ≤ w.val)).card := by
      exact Finset.card_le_card hSub
    omega
  · have hForced1 (v : Fin 24) (hv : v ∈ fourthFirst) (ha : (upperGraph 3).Adj 6 v) :
        G.Adj 6 v := by
      exact forced_adj G (upperGraph 3) hG fourthFirst
        (by have := hDense fourthFirst (by decide); omega) (by decide +kernel) (by decide) hv ha
    have hForced2 (v : Fin 24) (hv : v ∈ fourthSecond) (ha : (upperGraph 3).Adj 6 v) :
        G.Adj 6 v := by
      exact forced_adj G (upperGraph 3) hG fourthSecond
        (by have := hDense fourthSecond (by decide); omega) (by decide +kernel) (by decide) hv ha
    have hSub : ({15, 17, 21, 22, 23} : Finset (Fin 24)) ⊆
        (G.neighborFinset 6).filter (fun w => 6 ≤ w.val) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced1 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced1 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced2 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced2 _ (by decide) (by decide)), by decide⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset 6 _).mpr (hForced2 _ (by decide) (by decide)), by decide⟩
    have hFive : 5 ≤ ((G.neighborFinset 6).filter (fun w => 6 ≤ w.val)).card := by
      exact Finset.card_le_card hSub
    omega

end Erdos128Order24SeventyFiveCases

#print axioms Erdos128Order24SeventyFiveCases.four_patterns_sparse_half
