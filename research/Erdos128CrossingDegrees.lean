import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Erdos128CrossingDegrees

open SimpleGraph

variable {V : Type*}

/-- Adjacent vertices have disjoint neighborhoods in any reference set. -/
theorem disjoint_crossing_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I : Finset V) {u v : V} (huv : G.Adj u v) :
    Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hzu hzv
  have hzuAdj : G.Adj z u := (Finset.mem_filter.mp hzu).2.symm
  have hzvAdj : G.Adj z v := (Finset.mem_filter.mp hzv).2.symm
  exact (G.isIndepSet_neighborSet_of_triangleFree hG z) hzuAdj hzvAdj huv.ne huv

variable [DecidableEq V]

/-- Their crossing degrees therefore sum to at most the size of the reference set. -/
theorem crossing_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I : Finset V) {u v : V} (huv : G.Adj u v) :
    (I.filter (G.Adj u)).card + (I.filter (G.Adj v)).card ≤ I.card := by
  have hsub : I.filter (G.Adj u) ∪ I.filter (G.Adj v) ⊆ I :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint (disjoint_crossing_neighbors G hG I huv)] at hcard

omit [DecidableEq V] in
/-- In a triangle-free graph, a fixed vertex sees at most half the positions
of a cyclic walk. -/
theorem cyclic_walk_neighbor_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {n : ℕ} (cycle : Fin n → V)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i))) (v : V) :
    (Finset.univ.filter (fun i => G.Adj (cycle i) v)).card ≤ n / 2 := by
  let visited := Finset.univ.filter (fun i => G.Adj (cycle i) v)
  let next := visited.map (finRotate n).toEmbedding
  have hDis : Disjoint visited next := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hNext
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hNext
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    exact (G.isIndepSet_neighborSet_of_triangleFree hG v) ha.symm hb.symm
      (hCycle i).ne (hCycle i)
  have hCard := Finset.card_le_card (Finset.subset_univ (visited ∪ next))
  rw [Finset.card_union_of_disjoint hDis, Finset.card_univ, Fintype.card_fin] at hCard
  have hNext : next.card = visited.card := Finset.card_map _
  change visited.card ≤ n / 2
  omega

omit [DecidableEq V] in
theorem cyclic_walk_crossing_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) {n : ℕ} (cycle : Fin n → V) :
    (∑ i, (A.filter (G.Adj (cycle i))).card) =
      ∑ v ∈ A, (Finset.univ.filter (fun i => G.Adj (cycle i) v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

omit [DecidableEq V] in
theorem cyclic_walk_crossing_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (A : Finset V) {n : ℕ} (cycle : Fin n → V)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i))) :
    (∑ i, (A.filter (G.Adj (cycle i))).card) ≤ A.card * (n / 2) := by
  calc
    (∑ i, (A.filter (G.Adj (cycle i))).card) =
        ∑ v ∈ A, (Finset.univ.filter (fun i => G.Adj (cycle i) v)).card :=
      cyclic_walk_crossing_identity G A cycle
    _ ≤ ∑ _v ∈ A, n / 2 :=
      Finset.sum_le_sum (fun v _ => cyclic_walk_neighbor_count G hG cycle hCycle v)
    _ = A.card * (n / 2) := by simp

omit [DecidableEq V] in
theorem cyclic_walk_crossing_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (A : Finset V) {n : ℕ} (cycle : Fin n → V)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i)))
    {d : ℕ} (hDegree : ∀ i, d ≤ (A.filter (G.Adj (cycle i))).card) :
    n * d ≤ A.card * (n / 2) := by
  calc
    n * d = ∑ _i : Fin n, d := by simp
    _ ≤ ∑ i, (A.filter (G.Adj (cycle i))).card :=
      Finset.sum_le_sum (fun i _ => hDegree i)
    _ ≤ A.card * (n / 2) := cyclic_walk_crossing_bound G hG A cycle hCycle

omit [DecidableEq V] in
theorem order24_high_odd_walk_length (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I : Finset V) (hI : I.card = 9)
    {n : ℕ} (hOdd : Odd n) (cycle : Fin n → V)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i)))
    (hDegree : ∀ i, 4 ≤ (I.filter (G.Adj (cycle i))).card) : 9 ≤ n := by
  have h := cyclic_walk_crossing_lower_bound G hG I cycle hCycle hDegree
  rw [hI] at h
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- Outside vertices at crossing degree at least five form an independent set
when the reference set has nine vertices. This also applies without restricting to outside vertices. -/
theorem high_crossing_independent (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I : Finset V) (hI : I.card = 9) :
    G.IsIndepSet {v | 5 ≤ (I.filter (G.Adj v)).card} := by
  intro u hu v hv _ huv
  change 5 ≤ (I.filter (G.Adj u)).card at hu
  change 5 ≤ (I.filter (G.Adj v)).card at hv
  have := crossing_sum_le G hG I huv
  omega

/-- At the same reference size, the degree-four class has no edge to the class
of crossing degree at least six. -/
theorem middle_high_nonadj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I : Finset V) (hI : I.card = 9) {u v : V}
    (hu : (I.filter (G.Adj u)).card = 4) (hv : 6 ≤ (I.filter (G.Adj v)).card) :
    ¬ G.Adj u v := by
  intro huv
  have := crossing_sum_le G hG I huv
  omega

/-- In a hypothetical order-24 counterexample, assume the degree-four class
outside the independent nine-set is independent. Since the classes of
crossing degree four and at least six have an independent union, there
must be at least four outside vertices of crossing degree exactly five. -/
theorem four_degree_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (I S : Finset V) (hI : I.card = 9) (hS : S.card = 15)
    (hα : ∀ A : Finset V, G.IsIndepSet (A : Set V) → A.card ≤ 9)
    (hlo : (S.filter (fun v => (I.filter (G.Adj v)).card ≤ 3)).card ≤ 2)
    (hmid : G.IsIndepSet ((S.filter (fun v => (I.filter (G.Adj v)).card = 4) : Finset V) : Set V)) :
    4 ≤ (S.filter (fun v => (I.filter (G.Adj v)).card = 5)).card := by
  let d (v : V) := (I.filter (G.Adj v)).card
  let lo := S.filter (fun v => d v ≤ 3)
  let mid := S.filter (fun v => d v = 4)
  let five := S.filter (fun v => d v = 5)
  let hi := S.filter (fun v => 6 ≤ d v)
  have hhi : G.IsIndepSet (hi : Set V) := by
    apply (high_crossing_independent G hG I hI).mono
    intro v hv
    change v ∈ hi at hv
    have hv' : 6 ≤ d v := (Finset.mem_filter.mp hv).2
    change 5 ≤ d v
    omega
  have hUnion : G.IsIndepSet ((mid ∪ hi : Finset V) : Set V) := by
    intro u hu v hv hne
    change u ∈ mid ∪ hi at hu
    change v ∈ mid ∪ hi at hv
    rcases Finset.mem_union.mp hu with hm | hh <;>
      rcases Finset.mem_union.mp hv with hm' | hh'
    · exact hmid hm hm' hne
    · exact middle_high_nonadj G hG I hI (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hh').2
    · intro huv
      exact middle_high_nonadj G hG I hI (Finset.mem_filter.mp hm').2 (Finset.mem_filter.mp hh).2 huv.symm
    · exact hhi hh hh' hne
  have hcover : S ⊆ (lo ∪ five) ∪ (mid ∪ hi) := by
    intro v hv
    simp only [lo, five, mid, hi, Finset.mem_union, Finset.mem_filter, hv, true_and]
    omega
  have hcount : S.card ≤ lo.card + five.card + (mid ∪ hi).card := calc
    S.card ≤ ((lo ∪ five) ∪ (mid ∪ hi)).card := Finset.card_le_card hcover
    _ ≤ (lo ∪ five).card + (mid ∪ hi).card := Finset.card_union_le _ _
    _ ≤ lo.card + five.card + (mid ∪ hi).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hUnionCard := hα (mid ∪ hi) hUnion
  change lo.card ≤ 2 at hlo
  change 4 ≤ five.card
  omega

/-- When a nonadjacent low pair has common degree-four neighbors, a sparse
12-vertex set can be constructed from two independent parts. The assumption
on the other outside vertices is forced by the dense-triple condition. -/
theorem sparse_half_of_nonadjacent_low_pair
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (I S : Finset V) (hIS : Disjoint I S) (hI : I.card = 9) (hS : S.card = 15)
    (hInd : G.IsIndepSet (I : Set V))
    (hα : ∀ A : Finset V, G.IsIndepSet (A : Set V) → A.card ≤ 9)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hNx : (I.filter (G.Adj x)).card = 3) (hNy : (I.filter (G.Adj y)).card = 3)
    (hOthers : ∀ z ∈ S, z ≠ x → z ≠ y → 4 ≤ (I.filter (G.Adj z)).card)
    (hMid : ∀ z ∈ S, (I.filter (G.Adj z)).card = 4 → G.Adj x z ∧ G.Adj y z) :
    ∃ A B : Finset V, Disjoint A B ∧ A.card + B.card = 12 ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      (∑ b ∈ B, (A.filter (G.Adj b)).card) ≤ 10 := by
  let N (v : V) := I.filter (G.Adj v)
  let L : Finset V := {x, y}
  let M := S.filter (fun v => (N v).card = 4)
  let H := S.filter (fun v => 5 ≤ (N v).card)
  let U := N x ∪ N y
  let P := H.filter (fun v => (N v).card = 5 ∧ U ⊆ N v)
  have hNI (v : V) : N v ⊆ I := Finset.filter_subset _ _
  have hUI : U ⊆ I := Finset.union_subset (hNI x) (hNI y)
  have hMS : M ⊆ S := Finset.filter_subset _ _
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hPH : P ⊆ H := Finset.filter_subset _ _
  have hLcard : L.card = 2 := by simp [L, hxy]
  have hHigh : G.IsIndepSet (H : Set V) := by
    apply (high_crossing_independent G hG I hI).mono
    exact fun v hv => (Finset.mem_filter.mp hv).2
  have hHcard := hα H hHigh
  have hCover : S ⊆ (L ∪ M) ∪ H := by
    intro z hz
    by_cases hzL : z ∈ L
    · exact Finset.mem_union_left H (Finset.mem_union_left M hzL)
    · have hne : z ≠ x ∧ z ≠ y := by simpa [L] using hzL
      have h : 4 ≤ (N z).card := hOthers z hz hne.1 hne.2
      by_cases h4 : (N z).card = 4
      · exact Finset.mem_union_left H (Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hz, h4⟩))
      · exact Finset.mem_union_right (L ∪ M) (Finset.mem_filter.mpr ⟨hz, by omega⟩)
  have hMcard : 4 ≤ M.card := by
    have h := Finset.card_le_card hCover
    have h₁ := Finset.card_union_le (L ∪ M) H
    have h₂ := Finset.card_union_le L M
    omega
  have hMAdj {v : V} (hv : v ∈ M) : G.Adj x v ∧ G.Adj y v :=
    hMid v (hMS hv) (Finset.mem_filter.mp hv).2
  have hMInd : G.IsIndepSet (M : Set V) := by
    intro a ha b hb hab
    exact (G.isIndepSet_neighborSet_of_triangleFree hG x) (hMAdj ha).1 (hMAdj hb).1 hab
  have hUM {v : V} (hv : v ∈ M) : Disjoint U (N v) := by
    exact disjoint_sup_left.mpr
      ⟨disjoint_crossing_neighbors G hG I (hMAdj hv).1,
       disjoint_crossing_neighbors G hG I (hMAdj hv).2⟩
  have hc₁ : 3 ≤ U.card := by
    have h := Finset.card_le_card (Finset.subset_union_left (s₁ := N x) (s₂ := N y))
    change (N x).card ≤ U.card at h
    exact hNx.ge.trans h
  have hc₂ : U.card ≤ 5 := by
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hd : (N m).card = 4 := (Finset.mem_filter.mp hm).2
    have h := Finset.card_le_card (Finset.union_subset hUI (hNI m))
    rw [Finset.card_union_of_disjoint (hUM hm)] at h
    omega
  have hMP {m v : V} (hm : m ∈ M) (hv : v ∈ H) (ha : G.Adj m v) : v ∈ P := by
    have hm4 : (N m).card = 4 := (Finset.mem_filter.mp hm).2
    have hv5 : 5 ≤ (N v).card := (Finset.mem_filter.mp hv).2
    have hsum : (N m).card + (N v).card ≤ I.card := crossing_sum_le G hG I ha
    have hv5' : (N v).card = 5 := by omega
    have hd : Disjoint (N m) (N v) := disjoint_crossing_neighbors G hG I ha
    have hUnion : N m ∪ N v = I := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hNI m) (hNI v))
      rw [Finset.card_union_of_disjoint hd]
      omega
    refine Finset.mem_filter.mpr ⟨hv, hv5', ?_⟩
    intro t ht
    have htI : t ∈ I := hUI ht
    rw [← hUnion, Finset.mem_union] at htI
    exact htI.resolve_left (fun h => Finset.disjoint_left.mp (hUM hm) ht h)
  have hIndLarge : G.IsIndepSet ((M ∪ (H \ P) : Finset V) : Set V) := by
    intro a ha b hb hab
    change a ∈ M ∪ (H \ P) at ha
    change b ∈ M ∪ (H \ P) at hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hMInd ha hb hab
    · intro hadj
      exact (Finset.mem_sdiff.mp hb).2 (hMP ha (Finset.mem_sdiff.mp hb).1 hadj)
    · intro hadj
      exact (Finset.mem_sdiff.mp ha).2 (hMP hb (Finset.mem_sdiff.mp ha).1 hadj.symm)
    · exact hHigh (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  have hPcard : 4 ≤ P.card := by
    have hC : S ⊆ (L ∪ (M ∪ (H \ P))) ∪ P := by
      intro z hz
      rcases Finset.mem_union.mp (hCover hz) with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.mem_union_left P (Finset.mem_union_left _ hz)
        · exact Finset.mem_union_left P (Finset.mem_union_right L (Finset.mem_union_left _ hz))
      · by_cases hp : z ∈ P
        · exact Finset.mem_union_right _ hp
        · exact Finset.mem_union_left P
            (Finset.mem_union_right L (Finset.mem_union_right M (Finset.mem_sdiff.mpr ⟨hz, hp⟩)))
    have h := Finset.card_le_card hC
    have h₁ := Finset.card_union_le (L ∪ (M ∪ (H \ P))) P
    have h₂ := Finset.card_union_le L (M ∪ (H \ P))
    have h₃ := hα _ hIndLarge
    omega
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hPcard
  have hQH := hQP.trans hPH
  have hQS := hQH.trans hHS
  have hQInd : G.IsIndepSet (Q : Set V) :=
    hHigh.mono (fun _ hv => hQH hv)
  change (N x).card = 3 at hNx
  change (N y).card = 3 at hNy
  have hXorSize : U.card - 3 ≤ (U \ (N x ∩ N y)).card := by
    have hint : N x ∩ N y ⊆ U :=
      fun z hz => Finset.mem_union_left _ (Finset.mem_inter.mp hz).1
    rw [Finset.card_sdiff_of_subset hint]
    have h := Finset.card_union_add_card_inter (N x) (N y)
    change U.card + (N x ∩ N y).card = _ at h
    omega
  obtain ⟨R, hR, hRcard⟩ := Finset.exists_subset_card_eq hXorSize
  let A := (I \ U) ∪ R
  let B := insert x (insert y Q)
  have hRU : R ⊆ U := hR.trans Finset.sdiff_subset
  have hAI : A ⊆ I := Finset.union_subset Finset.sdiff_subset (hRU.trans hUI)
  have hBS : B ⊆ S := Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, hQS⟩⟩
  have hxQ : x ∉ Q := fun h => by
    have hd : 5 ≤ (N x).card := (Finset.mem_filter.mp (hQH h)).2
    omega
  have hyQ : y ∉ Q := fun h => by
    have hd : 5 ≤ (N y).card := (Finset.mem_filter.mp (hQH h)).2
    omega
  have hRDis : Disjoint (I \ U) R := by
    exact Finset.disjoint_left.mpr (fun z hz hr => (Finset.mem_sdiff.mp hz).2 (hRU hr))
  have hACard : A.card = 6 := by
    change ((I \ U) ∪ R).card = _
    rw [Finset.card_union_of_disjoint hRDis, Finset.card_sdiff_of_subset hUI, hI, hRcard]
    omega
  have hxB : x ∉ insert y Q := by simp [hxy, hxQ]
  have hBCard : B.card = 6 := by
    change (insert x (insert y Q)).card = _
    rw [Finset.card_insert_of_notMem hxB, Finset.card_insert_of_notMem hyQ, hQcard]
  have hQx {v : V} (hv : v ∈ Q) : ¬ G.Adj x v := by
    intro ha
    have hNU : U ⊆ N v := (Finset.mem_filter.mp (hQP hv)).2.2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (N x).card)
    exact Finset.disjoint_left.mp (disjoint_crossing_neighbors G hG I ha) hz
      (hNU (Finset.mem_union_left _ hz))
  have hQy {v : V} (hv : v ∈ Q) : ¬ G.Adj y v := by
    intro ha
    have hNU : U ⊆ N v := (Finset.mem_filter.mp (hQP hv)).2.2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (N y).card)
    exact Finset.disjoint_left.mp (disjoint_crossing_neighbors G hG I ha) hz
      (hNU (Finset.mem_union_right _ hz))
  have hBInd : G.IsIndepSet (B : Set V) := by
    intro u hu v hv huv ha
    change u ∈ B at hu
    change v ∈ B at hv
    simp only [B, Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
    · exact huv rfl
    · exact hnxy ha
    · exact hQx hv ha
    · exact hnxy ha.symm
    · exact huv rfl
    · exact hQy hv ha
    · exact hQx hu ha.symm
    · exact hQy hu ha.symm
    · exact hQInd hu hv huv ha
  have hAFilter (v : V) : A.filter (G.Adj v) = (N v \ U) ∪ R.filter (G.Adj v) := by
    rw [show A = (I \ U) ∪ R from rfl, Finset.filter_union]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, N]
    tauto
  have hQDegree {v : V} (hv : v ∈ Q) : (A.filter (G.Adj v)).card = 2 := by
    obtain ⟨hd, hUv⟩ := (Finset.mem_filter.mp (hQP hv)).2
    have hRf : R.filter (G.Adj v) = R :=
      Finset.filter_eq_self.mpr (fun z hz => (Finset.mem_filter.mp (hUv (hRU hz))).2)
    have hDis : Disjoint (N v \ U) R :=
      Finset.disjoint_left.mpr (fun z hz hr => (Finset.mem_sdiff.mp hz).2 (hRU hr))
    rw [hAFilter, hRf, Finset.card_union_of_disjoint hDis, Finset.card_sdiff_of_subset hUv, hd, hRcard]
    omega
  have hAx : A.filter (G.Adj x) = R.filter (G.Adj x) := by
    rw [hAFilter, Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left, Finset.empty_union]
  have hAy : A.filter (G.Adj y) = R.filter (G.Adj y) := by
    rw [hAFilter, Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_right, Finset.empty_union]
  have hLRDis : Disjoint (R.filter (G.Adj x)) (R.filter (G.Adj y)) := by
    refine Finset.disjoint_left.mpr (fun z hxz hyz => ?_)
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hxz
    exact (Finset.mem_sdiff.mp (hR hz)).2
      (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hUI (hRU hz), ha⟩,
         Finset.mem_filter.mpr ⟨hUI (hRU hz), (Finset.mem_filter.mp hyz).2⟩⟩)
  have hLRUnion : R.filter (G.Adj x) ∪ R.filter (G.Adj y) = R := by
    apply Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro z hz
    rcases Finset.mem_union.mp (hRU hz) with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp ha).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp ha).2⟩)
  have hLDegree : (A.filter (G.Adj x)).card + (A.filter (G.Adj y)).card = R.card := by
    rw [hAx, hAy, ← Finset.card_union_of_disjoint hLRDis, hLRUnion]
  have hQSum : (∑ b ∈ Q, (A.filter (G.Adj b)).card) = 8 := by
    calc
      _ = ∑ _b ∈ Q, 2 := Finset.sum_congr rfl (fun _ hb => hQDegree hb)
      _ = _ := by simp [hQcard]
  refine ⟨A, B, hIS.mono hAI hBS, by omega, hInd.mono (fun _ hz => hAI hz), hBInd, ?_⟩
  change (∑ b ∈ insert x (insert y Q), (A.filter (G.Adj b)).card) ≤ 10
  rw [Finset.sum_insert hxB, Finset.sum_insert hyQ, hQSum, ← add_assoc, hLDegree, hRcard]
  omega

private theorem induced_edge_count_split [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (G.induce (↑(A ∪ B) : Set V)).edgeFinset.card ≤
      ((G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card) +
        ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  let internal (T : Finset V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ T)
  let crossing (b : V) := (A.filter (G.Adj b)).image (fun a => s(b, a))
  have hCover : internal (A ∪ B) ⊆ (internal A ∪ internal B) ∪ B.biUnion crossing := by
    intro e
    refine Sym2.inductionOn e ?_
    intro u v he
    have hadj : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hsub := (Finset.mem_filter.mp he).2
    have hu := Finset.mem_union.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
    have hv := Finset.mem_union.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)))
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · apply Finset.mem_union_left (B.biUnion crossing)
      apply Finset.mem_union_left (internal B)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
      · exact hu
      · exact hv
    · exact Finset.mem_union_right (internal A ∪ internal B)
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩, Sym2.eq_swap⟩⟩)
    · exact Finset.mem_union_right (internal A ∪ internal B)
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩, rfl⟩⟩)
    · apply Finset.mem_union_left (B.biUnion crossing)
      apply Finset.mem_union_right (internal A)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
      · exact hu
      · exact hv
  rw [← card_filter_edgeFinset_toFinset_subset, ← card_filter_edgeFinset_toFinset_subset,
    ← card_filter_edgeFinset_toFinset_subset]
  calc
    _ ≤ ((internal A ∪ internal B) ∪ B.biUnion crossing).card := Finset.card_le_card hCover
    _ ≤ (internal A ∪ internal B).card + (B.biUnion crossing).card := Finset.card_union_le _ _
    _ ≤ (internal A).card + (internal B).card + (B.biUnion crossing).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (internal A).card + (internal B).card + ∑ b ∈ B, (crossing b).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)) _

private theorem induced_edge_count_eq_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce (B : Set V)).edgeFinset.card = 0 := by
  rw [← card_filter_edgeFinset_toFinset_subset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e
  refine Sym2.inductionOn e ?_
  intro u v he hsub
  have hadj : G.Adj u v := mem_edgeFinset.mp he
  exact hB (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
    (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))) hadj.ne hadj

private theorem induced_edge_count_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    (G.induce (↑(A ∪ B) : Set V)).edgeFinset.card ≤
      (G.induce (B : Set V)).edgeFinset.card + ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  simpa only [induced_edge_count_eq_zero G A hA, zero_add] using induced_edge_count_split G A B

private theorem triple_edges_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hnxy : ¬ G.Adj x y) (z : V) :
    (G.induce (↑({x, y, z} : Finset V) : Set V)).edgeFinset.card ≤
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  let E (v : V) := ({s(v, z)} : Finset (Sym2 V)).filter (fun _ => G.Adj v z)
  rw [← card_filter_edgeFinset_toFinset_subset]
  have hsub : G.edgeFinset.filter (fun e => e.toFinset ⊆ ({x, y, z} : Finset V)) ⊆ E x ∪ E y := by
    intro e
    refine Sym2.inductionOn e ?_
    intro u v he
    have hadj : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hend := (Finset.mem_filter.mp he).2
    have hu := hend (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
    have hv := hend (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (G.irrefl hadj).elim
    · exact (hnxy hadj).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hadj⟩)
    · exact (hnxy hadj.symm).elim
    · exact (G.irrefl hadj).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hadj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr Sym2.eq_swap, hadj.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr Sym2.eq_swap, hadj.symm⟩)
    · exact (G.irrefl hadj).elim
  have hCard (v : V) : (E v).card = if G.Adj v z then 1 else 0 := by
    by_cases h : G.Adj v z <;> simp [E, h]
  exact (Finset.card_le_card hsub).trans (by simpa only [hCard] using Finset.card_union_le (E x) (E y))

private theorem dense_triple_with_missing_edge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (hI : I.card = 9) (hInd : G.IsIndepSet (I : Set V))
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {x y z : V} (hx : x ∉ I) (hy : y ∉ I) (hz : z ∉ I)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hnxy : ¬ G.Adj x y) :
    12 ≤ (I.filter (G.Adj x)).card + (I.filter (G.Adj y)).card + (I.filter (G.Adj z)).card +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  let T : Finset V := {x, y, z}
  have hxT : x ∉ ({y, z} : Finset V) := by simp [hxy, hzx.symm]
  have hyT : y ∉ ({z} : Finset V) := by simp [hzy.symm]
  have hT : T.card = 3 := by
    rw [show T = insert x (insert y {z}) from rfl,
      Finset.card_insert_of_notMem hxT, Finset.card_insert_of_notMem hyT, Finset.card_singleton]
  have hIT : Disjoint I T := by
    refine Finset.disjoint_left.mpr (fun v hv hT => ?_)
    change v ∈ ({x, y, z} : Finset V) at hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact hx hv
    · exact hy hv
    · exact hz hv
  have hCard : (I ∪ T).card = 12 := by rw [Finset.card_union_of_disjoint hIT, hI, hT]
  have hEdges := induced_edge_count_le G I T hInd
  have hInternal : (G.induce (T : Set V)).edgeFinset.card ≤
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := triple_edges_le G hnxy z
  rw [show T = insert x (insert y {z}) from rfl,
    Finset.sum_insert hxT, Finset.sum_insert hyT, Finset.sum_singleton] at hEdges
  have hLower := hDense (I ∪ T) hCard
  change 11 < (G.induce (↑(I ∪ insert x (insert y {z})) : Set V)).edgeFinset.card at hLower
  change (G.induce (↑(insert x (insert y {z}) : Finset V) : Set V)).edgeFinset.card ≤ _ at hInternal
  omega

/-- In the order-24 case, a nonadjacent pair of outside vertices with at most
three neighbors each in an independent nine-set forces a half with at most
eleven edges. The independence number is assumed to be at most nine. -/
theorem order24_sparse_half_of_nonadjacent_low_pair
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24) (I : Finset V) (hI : I.card = 9)
    (hInd : G.IsIndepSet (I : Set V))
    (hα : ∀ A : Finset V, G.IsIndepSet (A : Set V) → A.card ≤ 9)
    {x y : V} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hNx : (I.filter (G.Adj x)).card ≤ 3) (hNy : (I.filter (G.Adj y)).card ≤ 3) :
    ∃ W : Finset V, W.card = 12 ∧ (G.induce (W : Set V)).edgeFinset.card ≤ 11 := by
  by_contra! hDense
  let S := Finset.univ \ I
  let N (v : V) := I.filter (G.Adj v)
  have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  have hyS : y ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
  have hIS : Disjoint I S := Finset.disjoint_left.mpr (fun z hz hS => (Finset.mem_sdiff.mp hS).2 hz)
  have hS : S.card = 15 := by
    rw [show S = Finset.univ \ I from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hV, hI]
  have hTriple (z : V) (hz : z ∉ I) (hzx : z ≠ x) (hzy : z ≠ y) :
      12 ≤ (N x).card + (N y).card + (N z).card +
        (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) :=
    dense_triple_with_missing_edge G I hI hInd hDense hx hy hz hxy hzx hzy hnxy
  change (N x).card ≤ 3 at hNx
  change (N y).card ≤ 3 at hNy
  have hOthers (z : V) (hz : z ∈ S) (hzx : z ≠ x) (hzy : z ≠ y) : 4 ≤ (N z).card := by
    have h := hTriple z (Finset.mem_sdiff.mp hz).2 hzx hzy
    split at h <;> split at h <;> omega
  let H := S.filter (fun v => 5 ≤ (N v).card)
  let L : Finset V := {x, y}
  have hHInd : G.IsIndepSet (H : Set V) := by
    apply (high_crossing_independent G hG I hI).mono
    exact fun _ hv => (Finset.mem_filter.mp hv).2
  have hH := hα H hHInd
  have hL : L.card = 2 := by simp [L, hxy]
  have hMidExists : ∃ z ∈ S, (N z).card = 4 := by
    by_contra! hNone
    have hCover : S ⊆ L ∪ H := by
      intro z hz
      by_cases hl : z ∈ L
      · exact Finset.mem_union_left H hl
      · have hne : z ≠ x ∧ z ≠ y := by simpa [L] using hl
        have h4 := hOthers z hz hne.1 hne.2
        exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hz, by specialize hNone z hz; omega⟩)
    have h := Finset.card_le_card hCover
    have h' := Finset.card_union_le L H
    omega
  have hMid (z : V) (hz : z ∈ S) (h4 : (N z).card = 4) :
      (N x).card = 3 ∧ (N y).card = 3 ∧ G.Adj x z ∧ G.Adj y z := by
    have hzx : z ≠ x := fun he => by rw [he] at h4; omega
    have hzy : z ≠ y := fun he => by rw [he] at h4; omega
    have h := hTriple z (Finset.mem_sdiff.mp hz).2 hzx hzy
    split at h <;> split at h <;> (try omega)
    rename_i hadj₁ hadj₂
    exact ⟨by omega, by omega, hadj₁, hadj₂⟩
  obtain ⟨z, hz, hz4⟩ := hMidExists
  obtain ⟨hx3, hy3, _, _⟩ := hMid z hz hz4
  obtain ⟨A, B, hAB, hABCard, hA, hB, hSum⟩ :=
    sparse_half_of_nonadjacent_low_pair G hG I S hIS hI hS hInd hα hxS hyS hxy hnxy
      hx3 hy3 hOthers (fun z hz h4 => (hMid z hz h4).2.2)
  have hCard : (A ∪ B).card = 12 := by rw [Finset.card_union_of_disjoint hAB, hABCard]
  have hEdges := induced_edge_count_le G A B hA
  have hZero := induced_edge_count_eq_zero G B hB
  have hLower := hDense (A ∪ B) hCard
  omega

/-- Adjacent low vertices also force a sparse half. Two middle vertices
that attach to the same low vertex and the other low vertex are independent. -/
theorem order24_sparse_half_of_adjacent_low_pair
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24) (I : Finset V) (hI : I.card = 9)
    (hInd : G.IsIndepSet (I : Set V))
    (hα : ∀ A : Finset V, G.IsIndepSet (A : Set V) → A.card ≤ 9)
    {x y : V} (hx : x ∉ I) (hy : y ∉ I) (hxy : G.Adj x y)
    (hNx : (I.filter (G.Adj x)).card ≤ 3) (hNy : (I.filter (G.Adj y)).card ≤ 3) :
    ∃ W : Finset V, W.card = 12 ∧ (G.induce (W : Set V)).edgeFinset.card ≤ 11 := by
  by_contra! hDense
  let N (v : V) := I.filter (G.Adj v)
  let S := Finset.univ \ I
  let L : Finset V := {x, y}
  let M := S.filter (fun v => (N v).card = 4)
  let H := S.filter (fun v => 5 ≤ (N v).card)
  let Mx := M.filter (G.Adj x)
  let My := M.filter (G.Adj y)
  change (N x).card ≤ 3 at hNx
  change (N y).card ≤ 3 at hNy
  have hS : S.card = 15 := by
    rw [show S = Finset.univ \ I from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hV, hI]
  have hL : L.card = 2 := by simp [L, hxy.ne]
  have hHInd : G.IsIndepSet (H : Set V) := by
    apply (high_crossing_independent G hG I hI).mono
    exact fun _ hv => (Finset.mem_filter.mp hv).2
  have hH := hα H hHInd
  have hBounds (z : V) (hz : z ∈ S) (hzx : z ≠ x) (hzy : z ≠ y) :
      4 ≤ (N z).card ∧ ((N z).card = 4 → G.Adj x z ∨ G.Adj y z) := by
    have hzI := (Finset.mem_sdiff.mp hz).2
    by_cases hzx' : G.Adj x z
    · have hzy' : ¬ G.Adj y z := by
        exact (G.isIndepSet_neighborSet_of_triangleFree hG x) hxy hzx' hzy.symm
      have h := dense_triple_with_missing_edge G I hI hInd hDense hy hzI hx
        hzy.symm hxy.ne hzx.symm hzy'
      simp only [hxy.symm, hzx'.symm, if_true] at h
      change 12 ≤ (N y).card + (N z).card + (N x).card + 1 + 1 at h
      exact ⟨by omega, fun _ => Or.inl hzx'⟩
    · have h := dense_triple_with_missing_edge G I hI hInd hDense hx hzI hy
        hzx.symm hxy.ne.symm hzy.symm hzx'
      rw [if_pos hxy] at h
      change 12 ≤ (N x).card + (N z).card + (N y).card + 1 +
        (if G.Adj z y then 1 else 0) at h
      by_cases hzy' : G.Adj z y
      · rw [if_pos hzy'] at h
        exact ⟨by omega, fun _ => Or.inr hzy'.symm⟩
      · rw [if_neg hzy'] at h
        exact ⟨by omega, fun h4 => by omega⟩
  have hCover : S ⊆ (L ∪ M) ∪ H := by
    intro z hz
    by_cases hzL : z ∈ L
    · exact Finset.mem_union_left H (Finset.mem_union_left M hzL)
    · have hne : z ≠ x ∧ z ≠ y := by simpa [L] using hzL
      have h4 := (hBounds z hz hne.1 hne.2).1
      by_cases hm : (N z).card = 4
      · exact Finset.mem_union_left H (Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hz, hm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, by omega⟩)
  have hM : 4 ≤ M.card := by
    have h := Finset.card_le_card hCover
    have h₁ := Finset.card_union_le (L ∪ M) H
    have h₂ := Finset.card_union_le L M
    omega
  have hPartition : M ⊆ Mx ∪ My := by
    intro z hz
    obtain ⟨hzS, hz4⟩ := Finset.mem_filter.mp hz
    have hzx : z ≠ x := fun he => by rw [he] at hz4; omega
    have hzy : z ≠ y := fun he => by rw [he] at hz4; omega
    rcases (hBounds z hzS hzx hzy).2 hz4 with ha | ha
    · exact Finset.mem_union_left My (Finset.mem_filter.mpr ⟨hz, ha⟩)
    · exact Finset.mem_union_right Mx (Finset.mem_filter.mpr ⟨hz, ha⟩)
  have hSide (p q : V) (hpq : G.Adj p q) (hq : q ∉ I) (hqlo : (N q).card ≤ 3) :
      (M.filter (G.Adj p)).card ≤ 1 := by
    by_contra! hmany
    obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hmany
    obtain ⟨huM, huAdj⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvM, hvAdj⟩ := Finset.mem_filter.mp hv
    obtain ⟨huS, hu4⟩ := Finset.mem_filter.mp huM
    obtain ⟨hvS, hv4⟩ := Finset.mem_filter.mp hvM
    have hqu : q ≠ u := fun h => by rw [← h] at hu4; omega
    have hqv : q ≠ v := fun h => by rw [← h] at hv4; omega
    have hIndp := G.isIndepSet_neighborSet_of_triangleFree hG p
    have hnuv : ¬ G.Adj u v := hIndp huAdj hvAdj huv
    have hnuq : ¬ G.Adj u q := hIndp huAdj hpq hqu.symm
    have hnvq : ¬ G.Adj v q := hIndp hvAdj hpq hqv.symm
    have h := dense_triple_with_missing_edge G I hI hInd hDense
      (Finset.mem_sdiff.mp huS).2 (Finset.mem_sdiff.mp hvS).2 hq huv hqu hqv hnuv
    simp only [hnuq, hnvq, if_false, add_zero] at h
    change 12 ≤ (N u).card + (N v).card + (N q).card at h
    omega
  have hX : Mx.card ≤ 1 := hSide x y hxy hy hNy
  have hY : My.card ≤ 1 := hSide y x hxy.symm hx hNx
  have h := Finset.card_le_card hPartition
  have h' := Finset.card_union_le Mx My
  omega

/-- In a hypothetical order-24 counterexample, an independent nine-set
has at most one outside vertex of crossing degree at most three. -/
theorem order24_at_most_one_low
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24) (I : Finset V) (hI : I.card = 9)
    (hInd : G.IsIndepSet (I : Set V))
    (hα : ∀ A : Finset V, G.IsIndepSet (A : Set V) → A.card ≤ 9)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card) :
    (((Finset.univ \ I).filter fun v => (I.filter (G.Adj v)).card ≤ 3) : Finset V).card ≤ 1 := by
  refine Finset.card_le_one_iff.mpr (fun {x y} hx hy => ?_)
  obtain ⟨hxS, hNx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hNy⟩ := Finset.mem_filter.mp hy
  have hxI := (Finset.mem_sdiff.mp hxS).2
  have hyI := (Finset.mem_sdiff.mp hyS).2
  by_contra hne
  have hSparse : ∃ W : Finset V, W.card = 12 ∧ (G.induce (W : Set V)).edgeFinset.card ≤ 11 := by
    by_cases hxy : G.Adj x y
    · exact order24_sparse_half_of_adjacent_low_pair G hG hV I hI hInd hα hxI hyI hxy hNx hNy
    · exact order24_sparse_half_of_nonadjacent_low_pair G hG hV I hI hInd hα hxI hyI hne hxy hNx hNy
  obtain ⟨W, hW, hEdges⟩ := hSparse
  exact (not_lt_of_ge hEdges) (hDense W hW)

/-- The ten-set pruning argument of GP19991: at order 24 density on every
12-set forces at least two edges on every 10-set. The 10-set itself need
not be independent. -/
theorem order24_ten_set_edge_lower_bound
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    (A : Finset V) (hA : A.card = 10) :
    2 ≤ (G.induce (A : Set V)).edgeFinset.card := by
  by_contra! hSparse
  let S := Finset.univ \ A
  let d (v : V) := (A.filter (G.Adj v)).card
  let L := S.filter (fun v => d v ≤ 5)
  let H := S.filter (fun v => 6 ≤ d v)
  have hS : S.card = 14 := by
    rw [show S = Finset.univ \ A from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hV, hA]
  have hHInd : G.IsIndepSet (H : Set V) := by
    intro u hu v hv _ ha
    have hdu : 6 ≤ d u := (Finset.mem_filter.mp hu).2
    have hdv : 6 ≤ d v := (Finset.mem_filter.mp hv).2
    have hCross : d u + d v ≤ A.card := crossing_sum_le G hG A ha
    omega
  have hLCl : G.IsClique (L : Set V) := by
    intro u hu v hv hne
    by_contra hn
    obtain ⟨huS, hdu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hdv⟩ := Finset.mem_filter.mp hv
    have huA := (Finset.mem_sdiff.mp huS).2
    have hvA := (Finset.mem_sdiff.mp hvS).2
    let B : Finset V := {u, v}
    have hB : B.card = 2 := by simp [B, hne]
    have hBInd : G.IsIndepSet (B : Set V) := by
      intro x hx y hy hxy hadj
      change x ∈ B at hx
      change y ∈ B at hy
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hn hadj
      · exact hn hadj.symm
      · exact hxy rfl
    have hDis : Disjoint A B := by
      refine Finset.disjoint_left.mpr (fun x hx hBx => ?_)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hBx
      rcases hBx with rfl | rfl
      · exact huA hx
      · exact hvA hx
    have hCard : (A ∪ B).card = 12 := by rw [Finset.card_union_of_disjoint hDis, hA, hB]
    have hSum : (∑ b ∈ B, d b) = d u + d v := by
      rw [show B = insert u {v} from rfl, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    have hUpper := induced_edge_count_split G A B
    change (G.induce (↑(A ∪ B) : Set V)).edgeFinset.card ≤
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
        ∑ b ∈ B, d b at hUpper
    rw [induced_edge_count_eq_zero G B hBInd, add_zero, hSum] at hUpper
    have hLower := hDense (A ∪ B) hCard
    omega
  have hL : L.card ≤ 2 := by
    by_contra! hmany
    obtain ⟨T, hTL, hT⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ L.card)
    exact hG T ⟨hLCl.subset (fun _ hx => hTL hx), hT⟩
  have hH : H.card ≤ 11 := by
    by_contra! hmany
    obtain ⟨T, hTH, hT⟩ := Finset.exists_subset_card_eq (by omega : 12 ≤ H.card)
    have hIndT : G.IsIndepSet (T : Set V) := hHInd.mono (fun _ hx => hTH hx)
    have h := hDense T hT
    rw [induced_edge_count_eq_zero G T hIndT] at h
    omega
  have hCover : S ⊆ L ∪ H := by
    intro v hv
    by_cases h : d v ≤ 5
    · exact Finset.mem_union_left H (Finset.mem_filter.mpr ⟨hv, h⟩)
    · exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hv, by omega⟩)
  have h := Finset.card_le_card hCover
  have h' := Finset.card_union_le L H
  omega

/-- The independence bound needed in the order-24 pruning deductions
follows from the dense-half hypothesis itself. -/
theorem order24_independent_sets_le_nine
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    (A : Finset V) (hInd : G.IsIndepSet (A : Set V)) : A.card ≤ 9 := by
  by_contra! hmany
  obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq (by omega : 10 ≤ A.card)
  have hIndT : G.IsIndepSet (T : Set V) := hInd.mono (fun _ hx => hTA hx)
  have h := order24_ten_set_edge_lower_bound G hG hV hDense T hT
  rw [induced_edge_count_eq_zero G T hIndT] at h
  omega

theorem order24_eleven_set_outside_crossing
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 11) {v : V} (hvA : v ∉ A) :
    12 ≤ (G.induce (A : Set V)).edgeFinset.card + (A.filter (G.Adj v)).card := by
  have hDis : Disjoint A {v} := by simpa [Finset.disjoint_singleton_right] using hvA
  have hCard : (A ∪ {v}).card = 12 := by
    rw [Finset.card_union_of_disjoint hDis, hA, Finset.card_singleton]
  have hUpper := induced_edge_count_split G A {v}
  rw [induced_edge_count_eq_zero G {v} (by simp), add_zero, Finset.sum_singleton] at hUpper
  have hLower := hDense (A ∪ {v}) hCard
  omega

/-- Every eleven-set has at least seven edges in a hypothetical counterexample.
Otherwise all thirteen outside vertices have at least six crossing neighbors
and form an independent set. -/
theorem order24_eleven_set_edge_lower_bound
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    (A : Finset V) (hA : A.card = 11) :
    7 ≤ (G.induce (A : Set V)).edgeFinset.card := by
  by_contra! hSparse
  let S := Finset.univ \ A
  have hS : S.card = 13 := by
    rw [show S = Finset.univ \ A from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hV, hA]
  have hCross (v : V) (hv : v ∈ S) : 6 ≤ (A.filter (G.Adj v)).card := by
    have hvA := (Finset.mem_sdiff.mp hv).2
    have := order24_eleven_set_outside_crossing G hDense hA hvA
    omega
  have hInd : G.IsIndepSet (S : Set V) := by
    intro u hu v hv _ huv
    have huCross := hCross u hu
    have hvCross := hCross v hv
    have hSum := crossing_sum_le G hG A huv
    omega
  have hNine := order24_independent_sets_le_nine G hG hV hDense S hInd
  omega

/-- Extending a sparse ten-set to eleven vertices forces at least four
crossing neighbors for every outside vertex. -/
theorem order24_sparse_ten_set_crossing_lower_bound
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 10)
    (hSparse : (G.induce (A : Set V)).edgeFinset.card ≤ 3) {v : V} (hvA : v ∉ A) :
    4 ≤ (A.filter (G.Adj v)).card := by
  have hDis : Disjoint A {v} := by simpa [Finset.disjoint_singleton_right] using hvA
  have hCard : (A ∪ {v}).card = 11 := by
    rw [Finset.card_union_of_disjoint hDis, hA, Finset.card_singleton]
  have hUpper := induced_edge_count_split G A {v}
  rw [induced_edge_count_eq_zero G {v} (by simp), add_zero, Finset.sum_singleton] at hUpper
  have hLower := order24_eleven_set_edge_lower_bound G hG hV hDense (A ∪ {v}) hCard
  omega

theorem order24_sparse_ten_set_low_crossing_clique
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 10)
    (hSparse : (G.induce (A : Set V)).edgeFinset.card ≤ 3) :
    G.IsClique {v | v ∉ A ∧ (A.filter (G.Adj v)).card ≤ 4} := by
  intro u hu v hv hne
  change u ∉ A ∧ (A.filter (G.Adj u)).card ≤ 4 at hu
  change v ∉ A ∧ (A.filter (G.Adj v)).card ≤ 4 at hv
  by_contra hn
  let pair : Finset V := {u, v}
  have hInd : G.IsIndepSet (pair : Set V) := by
    intro x hx y hy hxy hadj
    change x ∈ pair at hx
    change y ∈ pair at hy
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hn hadj
    · exact hn hadj.symm
    · exact hxy rfl
  have hDis : Disjoint A pair := by
    refine Finset.disjoint_left.mpr (fun x hx hp => ?_)
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hu.1 hx
    · exact hv.1 hx
  have hPair : pair.card = 2 := by simp [pair, hne]
  have hCard : (A ∪ pair).card = 12 := by rw [Finset.card_union_of_disjoint hDis, hA, hPair]
  have hUpper := induced_edge_count_split G A pair
  have hSum : (∑ b ∈ pair, (A.filter (G.Adj b)).card) =
      (A.filter (G.Adj u)).card + (A.filter (G.Adj v)).card := by
    rw [show pair = insert u {v} from rfl, Finset.sum_insert (by simpa using hne),
      Finset.sum_singleton]
  rw [induced_edge_count_eq_zero G pair hInd, add_zero, hSum] at hUpper
  have hLower := hDense (A ∪ pair) hCard
  omega

/-- In a hypothetical order-24 counterexample, the complement of any ten-set
with at most three edges contains no odd simple cycle. -/
theorem order24_sparse_ten_set_no_odd_cycle
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 10)
    (hSparse : (G.induce (A : Set V)).edgeFinset.card ≤ 3)
    {n : ℕ} (hOdd : Odd n) (cycle : Fin n → V) (hInject : Function.Injective cycle)
    (hOutside : ∀ i, cycle i ∉ A)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i))) : False := by
  let d (i : Fin n) := (A.filter (G.Adj (cycle i))).card
  let P := Finset.univ.filter (fun i : Fin n => d i ≤ 4)
  let L : Finset V := (Finset.univ \ A).filter (fun v => (A.filter (G.Adj v)).card ≤ 4)
  let embedding : Fin n ↪ V := ⟨cycle, hInject⟩
  have hLCl : G.IsClique (L : Set V) := by
    apply (order24_sparse_ten_set_low_crossing_clique G hDense hA hSparse).subset
    intro v hv
    have hv' := Finset.mem_filter.mp (show v ∈ L from hv)
    exact ⟨(Finset.mem_sdiff.mp hv'.1).2, hv'.2⟩
  have hLCard : L.card ≤ 2 := by
    by_contra! hMany
    obtain ⟨T, hTL, hT⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ L.card)
    exact hG T ⟨hLCl.subset (fun _ hx => hTL hx), hT⟩
  have hMap : P.map embedding ⊆ L := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOutside i⟩, (Finset.mem_filter.mp hi).2⟩
  have hPCard := (Finset.card_le_card hMap).trans hLCard
  rw [Finset.card_map] at hPCard
  let penalty (i : Fin n) : ℕ := if d i ≤ 4 then 1 else 0
  have hPenalty : (∑ i, penalty i) = P.card := by
    simp only [penalty, P, Finset.card_filter]
  have pointwise (i : Fin n) : 5 ≤ d i + penalty i := by
    have hFour := order24_sparse_ten_set_crossing_lower_bound G hG hV hDense hA hSparse (hOutside i)
    change 4 ≤ d i at hFour
    by_cases h : d i ≤ 4 <;> simp only [penalty, h, if_true, if_false] <;> omega
  have hLower : (∑ _i : Fin n, 5) ≤ ∑ i, (d i + penalty i) :=
    Finset.sum_le_sum (fun i _ => pointwise i)
  rw [Finset.sum_add_distrib, hPenalty] at hLower
  have hUpper := cyclic_walk_crossing_bound G hG A cycle hCycle
  rw [hA] at hUpper
  change (∑ i, d i) ≤ 10 * (n / 2) at hUpper
  simp at hLower
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- A vertex of an independent eight-set cannot have five outside neighbors
that each see at most three vertices of the eight-set. -/
theorem order24_eight_set_low_neighbors
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 8) (hInd : G.IsIndepSet (A : Set V)) {u : V} (hu : u ∈ A) :
    ((Finset.univ \ A).filter (fun v => G.Adj u v ∧ (A.filter (G.Adj v)).card ≤ 3)).card ≤ 4 := by
  let low := (Finset.univ \ A).filter (fun v => G.Adj u v ∧ (A.filter (G.Adj v)).card ≤ 3)
  change low.card ≤ 4
  by_contra! hMany
  obtain ⟨B, hBSub, hB⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ low.card)
  have hBNeighbors (v : V) (hv : v ∈ B) : G.Adj u v ∧ (A.filter (G.Adj v)).card ≤ 3 :=
    (Finset.mem_filter.mp (hBSub hv)).2
  have hBInd : G.IsIndepSet (B : Set V) := by
    apply (G.isIndepSet_neighborSet_of_triangleFree hG u).mono
    exact fun v hv => (hBNeighbors v hv).1
  have hAInd : G.IsIndepSet ((A.erase u : Finset V) : Set V) :=
    hInd.mono (fun _ hx => Finset.erase_subset _ _ hx)
  have hDis : Disjoint (A.erase u) B := by
    refine Finset.disjoint_left.mpr (fun v hvA hvB => ?_)
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBSub hvB)).1).2
      (Finset.erase_subset _ _ hvA)
  have hErase : (A.erase u).card = 7 := by
    rw [Finset.card_erase_of_mem hu, hA]
  have hCard : (A.erase u ∪ B).card = 12 := by
    rw [Finset.card_union_of_disjoint hDis, hErase, hB]
  have hDegree (v : V) (hv : v ∈ B) : ((A.erase u).filter (G.Adj v)).card ≤ 2 := by
    have hMem : u ∈ A.filter (G.Adj v) :=
      Finset.mem_filter.mpr ⟨hu, (hBNeighbors v hv).1.symm⟩
    rw [Finset.filter_erase, Finset.card_erase_of_mem hMem]
    have := (hBNeighbors v hv).2
    omega
  have hSum : (∑ v ∈ B, ((A.erase u).filter (G.Adj v)).card) ≤ ∑ _v ∈ B, 2 :=
    Finset.sum_le_sum hDegree
  simp [hB] at hSum
  have hEdges := induced_edge_count_split G (A.erase u) B
  rw [induced_edge_count_eq_zero G (A.erase u) hAInd, induced_edge_count_eq_zero G B hBInd,
    add_zero, zero_add] at hEdges
  have h := hDense (A.erase u ∪ B) hCard
  omega

/-- A set of outside vertices with a common neighbor is independent. If all
its neighborhoods miss the same part of an independent reference set, their
union is independent as well. -/
theorem common_neighbor_crossing_support_bound
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {a : V} (A J B : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hDis : Disjoint A B) (hAdj : ∀ v ∈ B, G.Adj a v)
    (hAvoid : ∀ u ∈ A \ J, ∀ v ∈ B, ¬ G.Adj u v)
    {bound : ℕ} (hAlpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ bound) :
    (A \ J).card + B.card ≤ bound := by
  have hASub : A \ J ⊆ A := Finset.sdiff_subset
  have hB : G.IsIndepSet (B : Set V) :=
    (G.isIndepSet_neighborSet_of_triangleFree hG a).mono (fun v hv => hAdj v hv)
  have hUnion : G.IsIndepSet ((A \ J ∪ B : Finset V) : Set V) := by
    intro u hu v hv hne huv
    change u ∈ A \ J ∪ B at hu
    change v ∈ A \ J ∪ B at hv
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hA (hASub hu) (hASub hv) hne huv
    · exact hAvoid u hu v hv huv
    · exact hAvoid v hv u hu huv.symm
    · exact hB hu hv hne huv
  simpa only [Finset.card_union_of_disjoint (hDis.mono_left hASub)] using
    hAlpha (A \ J ∪ B) hUnion

/-- The complement of a minimally dense eleven-set has no odd cyclic walk
of length below eleven. -/
theorem order24_eleven_set_odd_walk_length
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card)
    {A : Finset V} (hA : A.card = 11)
    (hSparse : (G.induce (A : Set V)).edgeFinset.card ≤ 7)
    {n : ℕ} (hOdd : Odd n) (cycle : Fin n → V) (hOutside : ∀ i, cycle i ∉ A)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate n i))) : 11 ≤ n := by
  have hDegree (i : Fin n) : 5 ≤ (A.filter (G.Adj (cycle i))).card := by
    have := order24_eleven_set_outside_crossing G hDense hA (hOutside i)
    omega
  have h := cyclic_walk_crossing_lower_bound G hG A cycle hCycle hDegree
  rw [hA] at h
  obtain ⟨k, hk⟩ := hOdd
  omega

omit [DecidableEq V] in
/-- At length eleven the odd-walk argument is an equality in both directions. -/
theorem eleven_cycle_incidence_degrees
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {A : Finset V} (hA : A.card = 11) (cycle : Fin 11 → V)
    (hCycle : ∀ i, G.Adj (cycle i) (cycle (finRotate 11 i)))
    (hDegree : ∀ i, 5 ≤ (A.filter (G.Adj (cycle i))).card) :
    (∀ i, (A.filter (G.Adj (cycle i))).card = 5) ∧
      ∀ v ∈ A, (Finset.univ.filter (fun i => G.Adj (cycle i) v)).card = 5 := by
  have hUpper := cyclic_walk_crossing_bound G hG A cycle hCycle
  rw [hA] at hUpper
  have hTotal : (∑ i, (A.filter (G.Adj (cycle i))).card) = 55 := by
    have hLower : (∑ _i : Fin 11, 5) ≤ ∑ i, (A.filter (G.Adj (cycle i))).card :=
      Finset.sum_le_sum (fun i _ => hDegree i)
    simp at hLower
    omega
  constructor
  · intro j
    by_contra hNe
    have hStrict : (∑ _i : Fin 11, 5) < ∑ i, (A.filter (G.Adj (cycle i))).card :=
      Finset.sum_lt_sum (fun i _ => hDegree i) ⟨j, Finset.mem_univ _, by
        have := hDegree j
        omega⟩
    rw [hTotal] at hStrict
    simp at hStrict
  · intro v hv
    rw [cyclic_walk_crossing_identity G A cycle] at hTotal
    have hRow (w : V) : (Finset.univ.filter (fun i => G.Adj (cycle i) w)).card ≤ 5 :=
      cyclic_walk_neighbor_count G hG cycle hCycle w
    by_contra hNe
    have hStrict : (∑ w ∈ A, (Finset.univ.filter (fun i => G.Adj (cycle i) w)).card) <
        ∑ _w ∈ A, 5 :=
      Finset.sum_lt_sum (fun w _ => hRow w) ⟨v, hv, by
        have := hRow v
        omega⟩
    rw [hTotal] at hStrict
    simp [hA] at hStrict

private theorem bucket_crossing_sum (B : Finset V) (d : V → ℕ) (hB : 6 ≤ B.card)
    (hPair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 10 ≤ d x + d y) :
    5 * B.card ≤ ∑ v ∈ B, d v := by
  by_cases hAll : ∀ x ∈ B, 5 ≤ d x
  · simpa [Nat.mul_comm] using Finset.sum_le_sum hAll
  · push Not at hAll
    obtain ⟨x, hx, hSmall⟩ := hAll
    have hOther (y : V) (hy : y ∈ B.erase x) : 6 ≤ d y := by
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have h := hPair x hx y hyB hne.symm
      omega
    have hLower : (∑ _y ∈ B.erase x, 6) ≤ ∑ y ∈ B.erase x, d y :=
      Finset.sum_le_sum hOther
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx] at hLower
    change (B.card - 1) * 6 ≤ ∑ y ∈ B.erase x, d y at hLower
    have hCard : B.card - 1 + 1 = B.card := Nat.sub_add_cancel (by omega)
    have hSplit := Finset.sum_erase_add B d hx
    omega

/-- A sparse ten-set extends to a sparse half when two independent outside
sets of size six and seven have at most 62 total edges into it. -/
theorem order24_sparse_half_of_two_buckets [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S P Q : Finset V) (hS : S.card = 10)
    (hSparse : (G.induce (S : Set V)).edgeFinset.card ≤ 2)
    (hSP : Disjoint S P) (hSQ : Disjoint S Q)
    (hP : G.IsIndepSet (P : Set V)) (hQ : G.IsIndepSet (Q : Set V))
    (hSizeP : 6 ≤ P.card) (hSizeQ : 6 ≤ Q.card) (hSizes : P.card + Q.card = 13)
    (hCross : (∑ v ∈ P, (S.filter (G.Adj v)).card) +
      (∑ v ∈ Q, (S.filter (G.Adj v)).card) ≤ 62) :
    ∃ W : Finset V, W.card = 12 ∧ (G.induce (W : Set V)).edgeFinset.card ≤ 11 := by
  by_contra! hDense
  let d (v : V) := (S.filter (G.Adj v)).card
  have hPair (B : Finset V) (hSB : Disjoint S B) (hB : G.IsIndepSet (B : Set V))
      (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (hne : x ≠ y) : 10 ≤ d x + d y := by
    let pair : Finset V := {x, y}
    have hSub : pair ⊆ B := by
      intro z hz
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hDis := hSB.mono_right hSub
    have hPairCard : pair.card = 2 := by simp [pair, hne]
    have hCard : (S ∪ pair).card = 12 := by
      rw [Finset.card_union_of_disjoint hDis, hS, hPairCard]
    have hPairZero := induced_edge_count_eq_zero G pair (hB.mono (fun _ hz => hSub hz))
    have hUpper := induced_edge_count_split G S pair
    change (G.induce (↑(S ∪ pair) : Set V)).edgeFinset.card ≤
      (G.induce (S : Set V)).edgeFinset.card +
        (G.induce (pair : Set V)).edgeFinset.card + ∑ b ∈ pair, d b at hUpper
    have hSum : (∑ b ∈ pair, d b) = d x + d y := by
      rw [show pair = insert x {y} from rfl, Finset.sum_insert (by simpa using hne),
        Finset.sum_singleton]
    rw [hPairZero, add_zero, hSum] at hUpper
    have := hDense (S ∪ pair) hCard
    omega
  have hSumP := bucket_crossing_sum P d hSizeP (hPair P hSP hP)
  have hSumQ := bucket_crossing_sum Q d hSizeQ (hPair Q hSQ hQ)
  change (∑ v ∈ P, d v) + (∑ v ∈ Q, d v) ≤ 62 at hCross
  omega

theorem order24_at_most_one_low_of_dense
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hV : Fintype.card V = 24) (I : Finset V) (hI : I.card = 9)
    (hInd : G.IsIndepSet (I : Set V))
    (hDense : ∀ W : Finset V, W.card = 12 → 11 < (G.induce (W : Set V)).edgeFinset.card) :
    (((Finset.univ \ I).filter fun v => (I.filter (G.Adj v)).card ≤ 3) : Finset V).card ≤ 1 :=
  order24_at_most_one_low G hG hV I hI hInd
    (order24_independent_sets_le_nine G hG hV hDense) hDense

end Erdos128CrossingDegrees

#print axioms Erdos128CrossingDegrees.order24_eleven_set_edge_lower_bound
#print axioms Erdos128CrossingDegrees.order24_sparse_ten_set_no_odd_cycle
#print axioms Erdos128CrossingDegrees.order24_eight_set_low_neighbors
#print axioms Erdos128CrossingDegrees.common_neighbor_crossing_support_bound
#print axioms Erdos128CrossingDegrees.order24_high_odd_walk_length
#print axioms Erdos128CrossingDegrees.order24_eleven_set_odd_walk_length
#print axioms Erdos128CrossingDegrees.eleven_cycle_incidence_degrees
#print axioms Erdos128CrossingDegrees.order24_sparse_half_of_two_buckets

#print axioms Erdos128CrossingDegrees.crossing_sum_le
#print axioms Erdos128CrossingDegrees.high_crossing_independent
#print axioms Erdos128CrossingDegrees.middle_high_nonadj

#print axioms Erdos128CrossingDegrees.four_degree_five

#print axioms Erdos128CrossingDegrees.sparse_half_of_nonadjacent_low_pair

#print axioms Erdos128CrossingDegrees.order24_sparse_half_of_nonadjacent_low_pair

#print axioms Erdos128CrossingDegrees.order24_at_most_one_low

#print axioms Erdos128CrossingDegrees.order24_ten_set_edge_lower_bound

#print axioms Erdos128CrossingDegrees.order24_at_most_one_low_of_dense
