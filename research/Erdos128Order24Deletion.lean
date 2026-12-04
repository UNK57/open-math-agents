import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

open Finset SimpleGraph

namespace Erdos128Order24Deletion

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem edge_count_delete_finset (S : Finset V) :
    (G.induce (↑Sᶜ : Set V)).edgeFinset.card +
      (S.biUnion (fun v => G.incidenceFinset v)).card = G.edgeFinset.card := by
  let removed := S.biUnion (fun v => G.incidenceFinset v)
  have hRemoved : removed ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, hve⟩ := Finset.mem_biUnion.mp he
    exact G.incidenceFinset_subset v hve
  have hKept : G.edgeFinset \ removed =
      G.edgeFinset.filter (fun e => e.toFinset ⊆ Sᶜ) := by
    ext e
    rw [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨he, hn⟩
      refine ⟨he, ?_⟩
      intro v hv
      apply Finset.mem_compl.mpr
      intro hvS
      apply hn
      apply Finset.mem_biUnion.mpr
      refine ⟨v, hvS, ?_⟩
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hv⟩
    · rintro ⟨he, hs⟩
      refine ⟨he, ?_⟩
      intro hr
      obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp hr
      change e ∈ G.incidenceFinset v at hve
      rw [G.incidenceFinset_eq_filter] at hve
      exact (Finset.mem_compl.mp (hs (Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hve).2))) hv
  have hCard := Finset.card_sdiff_add_card_eq_card hRemoved
  rw [hKept, G.card_filter_edgeFinset_toFinset_subset] at hCard
  exact hCard

/-- Every edge removed with an independent set is incident to one vertex of that set. -/
theorem edge_count_delete_independent (S : Finset V) (hS : G.IsIndepSet (S : Set V)) :
    (G.induce (↑Sᶜ : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v =
      G.edgeFinset.card := by
  have hDisjoint : (S : Set V).PairwiseDisjoint (fun v => G.incidenceFinset v) := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro e heu hev
    change e ∈ G.incidenceFinset u at heu
    change e ∈ G.incidenceFinset v at hev
    rw [G.incidenceFinset_eq_filter] at heu hev
    have hEnds := (Sym2.mem_and_mem_iff huv).mp
      ⟨(Finset.mem_filter.mp heu).2, (Finset.mem_filter.mp hev).2⟩
    have hEdge := (Finset.mem_filter.mp heu).1
    rw [hEnds, mem_edgeFinset] at hEdge
    exact hS hu hv huv hEdge
  simpa only [Finset.card_biUnion hDisjoint, G.card_incidenceFinset_eq_degree] using
    edge_count_delete_finset G S

private theorem edge_count_delete_pair (u v : V) (hne : u ≠ v) :
    (G.induce (↑({u, v} : Finset V)ᶜ : Set V)).edgeFinset.card + G.degree u + G.degree v =
      G.edgeFinset.card + if G.Adj u v then 1 else 0 := by
  have hInter :
      G.incidenceFinset u ∩ G.incidenceFinset v =
        if G.Adj u v then {s(u, v)} else ∅ := by
    ext e
    rw [Finset.mem_inter, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter]
    simp only [Finset.mem_filter]
    have hEnds := Sym2.mem_and_mem_iff (z := e) hne
    by_cases h : G.Adj u v
    · simp only [h, if_true, Finset.mem_singleton]
      constructor
      · exact fun ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ => hEnds.mp ⟨hu, hv⟩
      · rintro rfl
        exact ⟨⟨mem_edgeFinset.mpr h, Sym2.mem_mk_left u v⟩,
          ⟨mem_edgeFinset.mpr h, Sym2.mem_mk_right u v⟩⟩
    · simp only [h, if_false, Finset.notMem_empty, iff_false]
      rintro ⟨⟨he, hu⟩, ⟨_, hv⟩⟩
      rw [hEnds.mp ⟨hu, hv⟩, mem_edgeFinset] at he
      contradiction
  have hCount := edge_count_delete_finset G ({u, v} : Finset V)
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion] at hCount
  have hUnion := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hInter, G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree] at hUnion
  split <;> rename_i h <;> simp [h] at hUnion ⊢ <;> omega

omit [DecidableEq V] in
private theorem sum_neighbors (f : V → ℕ) :
    (∑ v, ∑ u ∈ G.neighborFinset v, f u) = ∑ v, G.degree v * f v := by
  simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ v, if G.Adj u v then f u else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · have hs : ¬G.Adj v u := fun h' => h h'.symm
        simp [h, hs]
    _ = _ := by
      rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
      simp

/-- Sum a lower bound for each induced graph obtained by deleting a neighborhood. -/
theorem neighborhood_deletion_sum (lower : ℕ → ℕ) (hTriangle : G.CliqueFree 3)
    (hLower : ∀ v, lower (G.degree v) ≤
      (G.induce (↑(G.neighborFinset v)ᶜ : Set V)).edgeFinset.card) :
    (∑ v, (G.degree v ^ 2 + lower (G.degree v))) ≤
      Fintype.card V * G.edgeFinset.card := by
  have hLocal (v : V) :
      (∑ u ∈ G.neighborFinset v, G.degree u) + lower (G.degree v) ≤ G.edgeFinset.card := by
    have hI : G.IsIndepSet (↑(G.neighborFinset v) : Set V) := by
      rw [G.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree hTriangle v
    have hE := edge_count_delete_independent G (G.neighborFinset v) hI
    have := hLower v
    omega
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hLocal v)
  rw [Finset.sum_add_distrib, sum_neighbors] at hSum
  simpa [Finset.sum_add_distrib, pow_two] using hSum

/-- Deletion averaging in a finite simple graph, expressed without division. -/
theorem vertex_deletion_average (lower : ℕ)
    (hLower : ∀ v, lower ≤ (G.induce ({v}ᶜ : Set V)).edgeFinset.card) :
    Fintype.card V * lower + 2 * G.edgeFinset.card ≤
      Fintype.card V * G.edgeFinset.card := by
  have hLocal (v : V) : lower + G.degree v ≤ G.edgeFinset.card := by
    have hE := G.card_edgeFinset_induce_compl_singleton v
    rw [G.card_edgeFinset_deleteIncidenceSet] at hE
    have hd := G.degree_le_card_edgeFinset v
    have := hLower v
    omega
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hLocal v)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hSum
  simpa using hSum

omit [Fintype V] in
private theorem edge_count_induce_erase (S : Finset V) (v : (S : Set V)) :
    ((G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V))).edgeFinset.card =
      (G.induce (↑(S.erase v.val) : Set V)).edgeFinset.card := by
  let iso :
      (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
        G.induce (↑(S.erase v.val) : Set V) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun h => x.prop (Subtype.ext h), x.val.prop⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, (Finset.mem_erase.mp x.prop).2⟩,
          fun h => (Finset.mem_erase.mp x.prop).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact iso.card_edgeFinset_eq

omit [Fintype V] in
/-- Averaging over the one-vertex deletions of a fixed vertex set. -/
theorem finset_deletion_average (S : Finset V) (lower : ℕ)
    (hLower : ∀ v ∈ S, lower ≤ (G.induce (↑(S.erase v) : Set V)).edgeFinset.card) :
    S.card * lower + 2 * (G.induce (S : Set V)).edgeFinset.card ≤
      S.card * (G.induce (S : Set V)).edgeFinset.card := by
  have h := vertex_deletion_average (G.induce (S : Set V)) lower (fun v => by
    rw [edge_count_induce_erase]
    exact hLower v.val v.prop)
  have hCard := Set.toFinset_card (S : Set V)
  rw [Finset.toFinset_coe] at hCard
  rwa [← hCard] at h

omit [Fintype V] [DecidableEq V] in
private theorem edge_count_induce_map (S : Finset V) (T : Finset (S : Set V)) :
    ((G.induce (S : Set V)).induce (T : Set (S : Set V))).edgeFinset.card =
      (G.induce (↑(T.map (Function.Embedding.subtype (· ∈ (S : Set V)))) : Set V)).edgeFinset.card := by
  let e := Function.Embedding.subtype (· ∈ (S : Set V))
  let f (x : (T : Set (S : Set V))) : (↑(T.map e) : Set V) :=
    ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.prop, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hVal := congrArg (fun z : (↑(T.map e) : Set V) => z.val) h
      exact Subtype.ext (Subtype.ext hVal)
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.prop
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let iso :
      (G.induce (S : Set V)).induce (T : Set (S : Set V)) ≃g
        G.induce (↑(T.map e) : Set V) :=
    { __ := Equiv.ofBijective f hf
      map_rel_iff' := Iff.rfl }
  exact iso.card_edgeFinset_eq

private theorem induced_degree_eq_inter (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  let e := Function.Embedding.subtype (· ∈ (S : Set V))
  have hMap : ((G.induce (S : Set V)).neighborFinset v).map e =
      G.neighborFinset v.val ∩ S := by
    ext u
    constructor
    · intro hu
      obtain ⟨w, hw, hwu⟩ := Finset.mem_map.mp hu
      change w.val = u at hwu
      subst u
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.val w.val).mpr
        (((G.induce (S : Set V)).mem_neighborFinset v w).mp hw), w.prop⟩
    · intro hu
      obtain ⟨hun, hus⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_map.mpr ⟨⟨u, hus⟩,
        ((G.induce (S : Set V)).mem_neighborFinset v ⟨u, hus⟩).mpr
          ((G.mem_neighborFinset v.val u).mp hun), rfl⟩
  have h := congrArg Finset.card hMap
  rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
  simpa only [Finset.card_map] using h

omit [Fintype V] in
private theorem induced_lower_succ {k lower next : ℕ}
    (hLower : ∀ S : Finset V, S.card = k → lower ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hRound : ∀ m : ℕ, (k + 1) * lower + 2 * m ≤ (k + 1) * m → next ≤ m) :
    ∀ S : Finset V, S.card = k + 1 → next ≤ (G.induce (S : Set V)).edgeFinset.card := by
  intro S hS
  apply hRound
  rw [← hS]
  apply finset_deletion_average
  intro v hv
  exact hLower (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; omega)

/-- The fifteen-vertex lower bound, including the passages from induced density
to the summed neighborhood-deletion inequalities. -/
theorem remote_fifteen_edge_count (hSize : Fintype.card V = 15)
    (hTriangle : G.CliqueFree 3) (hMax : ∀ v, G.degree v ≤ 7)
    (hTen : ∀ S : Finset V, S.card = 10 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    26 ≤ G.edgeFinset.card := by
  have h12 := induced_lower_succ (next := 15) G hEleven (by omega)
  have h13 := induced_lower_succ (next := 18) G h12 (by omega)
  have h14 := induced_lower_succ (next := 21) G h13 (by omega)
  have h15 := induced_lower_succ (next := 25) G h14 (by omega)
  let lower (d : ℕ) := ([25, 21, 18, 15, 12, 7] : List ℕ)[d]?.getD 0
  have hLocal (v : V) :
      lower (G.degree v) ≤ (G.induce (↑(G.neighborFinset v)ᶜ : Set V)).edgeFinset.card := by
    have hCard : (G.neighborFinset v)ᶜ.card = 15 - G.degree v := by
      rw [Finset.card_compl, hSize, G.card_neighborFinset_eq_degree]
    have hv := hMax v
    interval_cases hd : G.degree v
    · exact h15 _ (by simpa [hd] using hCard)
    · exact h14 _ (by simpa [hd] using hCard)
    · exact h13 _ (by simpa [hd] using hCard)
    · exact h12 _ (by simpa [hd] using hCard)
    · exact hEleven _ (by simpa [hd] using hCard)
    · exact hTen _ (by simpa [hd] using hCard)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hBound : (∑ v, (4 * G.degree v + 12)) ≤ ∑ v, (G.degree v ^ 2 + lower (G.degree v)) := by
    apply Finset.sum_le_sum
    intro v _
    have hv := hMax v
    interval_cases hd : G.degree v <;> decide
  have hSum := hBound.trans (neighborhood_deletion_sum G lower hTriangle hLocal)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hSum
  simp [hSize] at hSum
  omega

private theorem remote_sixteen_equality (hSize : Fintype.card V = 16)
    (hTriangle : G.CliqueFree 3) (hMax : ∀ v, G.degree v ≤ 7)
    (hTen : ∀ S : Finset V, S.card = 10 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    30 ≤ G.edgeFinset.card ∧
      (G.edgeFinset.card = 30 →
        (∀ v, G.degree v = 3 ∨ G.degree v = 4) ∧
        ∀ v, G.degree v = 3 → (∑ u ∈ G.neighborFinset v, G.degree u) = 12) := by
  have h12 := induced_lower_succ (next := 15) G hEleven (by omega)
  have h13 := induced_lower_succ (next := 18) G h12 (by omega)
  have h14 := induced_lower_succ (next := 21) G h13 (by omega)
  have h15 := induced_lower_succ (next := 25) G h14 (by omega)
  have h16 := induced_lower_succ (next := 29) G h15 (by omega)
  let lower (d : ℕ) := ([29, 25, 21, 18, 15, 12, 7] : List ℕ)[d]?.getD 0
  have hLocal (v : V) :
      lower (G.degree v) ≤ (G.induce (↑(G.neighborFinset v)ᶜ : Set V)).edgeFinset.card := by
    have hCard : (G.neighborFinset v)ᶜ.card = 16 - G.degree v := by
      rw [Finset.card_compl, hSize, G.card_neighborFinset_eq_degree]
    have hv := hMax v
    interval_cases hd : G.degree v
    · exact h16 _ (by simpa [hd] using hCard)
    · exact h15 _ (by simpa [hd] using hCard)
    · exact h14 _ (by simpa [hd] using hCard)
    · exact h13 _ (by simpa [hd] using hCard)
    · exact h12 _ (by simpa [hd] using hCard)
    · exact hEleven _ (by simpa [hd] using hCard)
    · exact hTen _ (by simpa [hd] using hCard)
    · exact Nat.zero_le _
  have hPointwise (v : V) : 4 * G.degree v + 15 ≤ G.degree v ^ 2 + lower (G.degree v) := by
    have hv := hMax v
    interval_cases hd : G.degree v <;> decide
  have hLine :
      (∑ v, (4 * G.degree v + 15)) = 4 * (2 * G.edgeFinset.card) + 16 * 15 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
    simp [hSize]
  have hUpper := neighborhood_deletion_sum G lower hTriangle hLocal
  rw [hSize] at hUpper
  have hBound := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hPointwise v)
  rw [hLine] at hBound
  refine ⟨by omega, fun hEdges => ?_⟩
  have hDeq (v : V) : G.degree v = 3 ∨ G.degree v = 4 := by
    by_contra! hne
    have hStrictAt : 4 * G.degree v + 15 < G.degree v ^ 2 + lower (G.degree v) := by
      have hv := hMax v
      interval_cases hd : G.degree v <;> first | decide | omega
    have hStrict := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
      (fun u _ => hPointwise u) ⟨v, Finset.mem_univ _, hStrictAt⟩
    rw [hLine] at hStrict
    omega
  refine ⟨hDeq, fun v hv => ?_⟩
  have hKeptSum (u : V) :
      (∑ w ∈ G.neighborFinset u, G.degree w) + lower (G.degree u) ≤ 30 := by
    have hi : G.IsIndepSet (↑(G.neighborFinset u) : Set V) := by
      rw [G.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree hTriangle u
    have he := edge_count_delete_independent G _ hi
    have hl := hLocal u
    omega
  have hExactCost (u : V) :
      G.degree u ^ 2 + lower (G.degree u) = 4 * G.degree u + 15 := by
    rcases hDeq u with hu | hu <;> rw [hu] <;> decide
  have hFullSum :
      (∑ u, ((∑ w ∈ G.neighborFinset u, G.degree w) + lower (G.degree u))) = 480 := by
    rw [Finset.sum_add_distrib, sum_neighbors]
    simp only [← pow_two, ← Finset.sum_add_distrib, hExactCost, hLine, hEdges]
  have hTight : (∑ w ∈ G.neighborFinset v, G.degree w) + lower (G.degree v) = 30 := by
    by_contra hne
    have hStrict := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
      (fun u _ => hKeptSum u) ⟨v, Finset.mem_univ _, lt_of_le_of_ne (hKeptSum v) hne⟩
    simp [hFullSum, hSize] at hStrict
  have hLower : lower (G.degree v) = 18 := by rw [hv]; decide
  omega

omit [DecidableEq V] in
/-- At 36 edges, some degree-four vertex attains its neighbor-sum bound. -/
theorem remote_seventeen_tight_neighbor (hSize : Fintype.card V = 17)
    (hEdges : G.edgeFinset.card = 36) (hMax : ∀ v, G.degree v ≤ 5)
    (hFour : ∀ v, G.degree v = 4 → (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 18)
    (hFive : ∀ v, G.degree v = 5 → (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 21) :
    ∃ v, G.degree v = 4 ∧ (∑ u ∈ G.neighborFinset v, G.degree u) = 18 := by
  by_contra! hNone
  let high (v : V) : ℕ := if G.degree v = 5 then 1 else 0
  let deficit (v : V) : ℕ := 4 - G.degree v
  have hDegree (v : V) : G.degree v + deficit v = 4 + high v := by
    have := hMax v
    dsimp [high, deficit]
    split <;> omega
  have hP : (∑ v, high v) = (∑ v, deficit v) + 4 := by
    have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => hDegree v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges,
      hEdges] at hSum
    simp [hSize] at hSum
    omega
  have hLocal (v : V) :
      (∑ u ∈ G.neighborFinset v, high u) ≤
      1 + (∑ u ∈ G.neighborFinset v, deficit u) + 2 * deficit v := by
    by_cases hsmall : G.degree v ≤ 3
    · have hIndicators :
          (∑ u ∈ G.neighborFinset v, high u) ≤ ∑ u ∈ G.neighborFinset v, 1 := by
        exact Finset.sum_le_sum (fun u _ => by unfold high; split <;> decide)
      simp at hIndicators
      dsimp [deficit]
      omega
    · have hSum := Finset.sum_congr (s₁ := G.neighborFinset v) rfl (fun u _ => hDegree u)
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        G.card_neighborFinset_eq_degree] at hSum
      change (∑ u ∈ G.neighborFinset v, G.degree u) + (∑ u ∈ G.neighborFinset v, deficit u) =
        G.degree v * 4 + (∑ u ∈ G.neighborFinset v, high u) at hSum
      have hDegreeSum : (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 4 * G.degree v + 1 := by
        have hv := hMax v
        interval_cases hd : G.degree v
        · have := hFour v hd
          have := hNone v hd
          omega
        · exact hFive v hd
      omega
  have hHigh (v : V) : G.degree v * high v = 5 * high v := by
    dsimp [high]
    split <;> simp_all
  have hDeficit (v : V) : G.degree v * deficit v ≤ 3 * deficit v := by
    by_cases hv : 4 ≤ G.degree v
    · simp [deficit, Nat.sub_eq_zero_of_le hv]
    · exact Nat.mul_le_mul_right _ (by omega)
  have hGlobal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hLocal v)
  simp only [Finset.sum_add_distrib, sum_neighbors, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, hSize, Nat.mul_one, hHigh, ← Finset.mul_sum] at hGlobal
  have hDeficitSum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun v _ => hDeficit v)
  rw [← Finset.mul_sum] at hDeficitSum
  omega

/-- At equality on thirteen vertices, a single isolated vertex leaves a cubic graph. -/
theorem thirteen_cubic_after_isolate (hSize : Fintype.card V = 13)
    (hEdges : G.edgeFinset.card = 18) (hMax : ∀ v, G.degree v ≤ 5)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card)
    {root : V} (hRoot : G.degree root = 0) :
    ∀ v, v ≠ root → G.degree v = 3 := by
  have hPair (u v : V) (hne : u ≠ v) :
      G.degree u + G.degree v ≤ 6 + if G.Adj u v then 1 else 0 := by
    have hCard : ({u, v} : Finset V)ᶜ.card = 11 := by
      rw [Finset.card_compl, hSize, Finset.card_pair hne]
    have hKept := hEleven _ hCard
    have hCount := edge_count_delete_pair G u v hne
    omega
  have hSum := G.sum_degrees_eq_twice_card_edges
  rw [hEdges] at hSum
  have hMaxFour (v : V) : G.degree v ≤ 4 := by
    by_contra! h
    have hd : G.degree v = 5 := by have := hMax v; omega
    have hBound (u : V) : G.degree u ≤ 2 + if u = v then 3 else 0 := by
      by_cases huv : u = v
      · subst u; simp [hd]
      · have hp := hPair u v huv
        by_cases ha : G.Adj u v <;> simp [huv, ha, hd] at hp ⊢ <;> omega
    have hTotal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ => hBound u)
    simp [Finset.sum_add_distrib, hSize] at hTotal
    omega
  have hMaxThree (v : V) : G.degree v ≤ 3 := by
    by_contra! h
    have hd : G.degree v = 4 := by have := hMaxFour v; omega
    have hBound (u : V) :
        G.degree u ≤ 2 + (if u = v then 2 else 0) + if G.Adj v u then 1 else 0 := by
      by_cases huv : u = v
      · subst u; simp [hd]
      · have hp := hPair v u (Ne.symm huv)
        by_cases ha : G.Adj v u <;> simp [huv, ha, hd] at hp ⊢ <;> omega
    have hAdjSum : (∑ u, if G.Adj v u then 1 else 0) = G.degree v := by
      rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
      simp
    have hTotal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ => hBound u)
    simp [Finset.sum_add_distrib, hSize, hAdjSum, hd] at hTotal
    omega
  intro v hv
  by_contra! h
  have hBound (u : V) : G.degree u + (if u = root then 3 else 0) ≤ 3 := by
    by_cases hu : u = root
    · subst u; simp [hRoot]
    · simpa [hu] using hMaxThree u
  have hStrict := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (fun u _ => hBound u) ⟨v, Finset.mem_univ _, by simp [hv]; have := hMaxThree v; omega⟩
  simp [Finset.sum_add_distrib, hSize] at hStrict
  omega

private theorem cubic_neighborhood_complement (v : V)
    {S : Finset V} (hS : S = (G.neighborFinset v)ᶜ) (hCard : S.card = 13)
    (hEdges : (G.induce (S : Set V)).edgeFinset.card = 18) (hMax : ∀ u, G.degree u ≤ 5)
    (hEleven : ∀ U : Finset V, U.card = 11 → 12 ≤ (G.induce (U : Set V)).edgeFinset.card) :
    ∀ u : (S : Set V), u.val ≠ v → (G.induce (S : Set V)).degree u = 3 := by
  have hSize : Fintype.card (S : Set V) = 13 := by
    rw [← Set.toFinset_card, Finset.toFinset_coe, hCard]
  have hKMax (u : (S : Set V)) : (G.induce (S : Set V)).degree u ≤ 5 := by
    rw [induced_degree_eq_inter]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [G.card_neighborFinset_eq_degree]; exact hMax u.val)
  have hKEleven (U : Finset (S : Set V)) (hU : U.card = 11) :
      12 ≤ ((G.induce (S : Set V)).induce (U : Set (S : Set V))).edgeFinset.card := by
    rw [edge_count_induce_map]
    apply hEleven
    rwa [Finset.card_map]
  have hvS : v ∈ S := by rw [hS]; exact Finset.mem_compl.mpr (by simp)
  let root : (S : Set V) := ⟨v, hvS⟩
  have hRoot : (G.induce (S : Set V)).degree root = 0 := by
    rw [induced_degree_eq_inter]
    change (G.neighborFinset v ∩ S).card = 0
    rw [hS]
    simp
  intro u hu
  exact thirteen_cubic_after_isolate (G.induce (S : Set V))
    hSize hEdges hKMax hKEleven hRoot u (fun h => hu (congrArg Subtype.val h))

/-- The sixteen-vertex lower bound from the local density assumptions. -/
theorem remote_sixteen_edge_count (hSize : Fintype.card V = 16)
    (hTriangle : G.CliqueFree 3) (hMax : ∀ v, G.degree v ≤ 7)
    (hTen : ∀ S : Finset V, S.card = 10 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    31 ≤ G.edgeFinset.card := by
  obtain ⟨hMinEdges, hEquality⟩ := remote_sixteen_equality G hSize hTriangle hMax hTen hEleven
  by_contra! hLower
  have hEdges : G.edgeFinset.card = 30 := by omega
  obtain ⟨hDegree, hTight⟩ := hEquality hEdges
  have hFour (v : V) : G.degree v ≤ 4 := by rcases hDegree v with h | h <;> omega
  have hExists : ∃ v, G.degree v = 3 := by
    by_contra! hn
    have hAll (v : V) : G.degree v = 4 := (hDegree v).resolve_left (hn v)
    have hSum := G.sum_degrees_eq_twice_card_edges
    simp [hAll, hSize, hEdges] at hSum
  obtain ⟨v, hv⟩ := hExists
  have hNeighborInd (u : V) : G.IsIndepSet (↑(G.neighborFinset u) : Set V) := by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hTriangle u
  have hVNeighbor (u : V) (hu : u ∈ G.neighborFinset v) : G.degree u = 4 := by
    by_contra hne
    have hStrict := Finset.sum_lt_sum (s := G.neighborFinset v)
      (fun z _ => hFour z) ⟨u, hu, lt_of_le_of_ne (hFour u) hne⟩
    simp [G.card_neighborFinset_eq_degree, hv, hTight v hv] at hStrict
  obtain ⟨w, hw⟩ := (show (G.neighborFinset v).Nonempty from
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hv]; decide))
  have hvw := (G.mem_neighborFinset v w).mp hw
  have hvw' := (G.mem_neighborFinset w v).mpr hvw.symm
  let S := (G.neighborFinset v)ᶜ
  have hS : S.card = 13 := by
    rw [show S = (G.neighborFinset v)ᶜ from rfl, Finset.card_compl, hSize,
      G.card_neighborFinset_eq_degree, hv]
  have hRemaining : (G.induce (S : Set V)).edgeFinset.card = 18 := by
    have he := edge_count_delete_independent G _ (hNeighborInd v)
    rw [hTight v hv, hEdges] at he
    exact Nat.add_right_cancel (show _ + 12 = 18 + 12 from he)
  have hCubic := cubic_neighborhood_complement G v rfl hS hRemaining
    (fun u => (hFour u).trans (by decide)) hEleven
  let P := (G.neighborFinset v).erase w
  let Q := (G.neighborFinset w).erase v
  have hPCard : P.card = 2 := by
    rw [show P = _ from rfl, Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree, hv]
  have hQCard : Q.card = 3 := by
    rw [show Q = _ from rfl, Finset.card_erase_of_mem hvw', G.card_neighborFinset_eq_degree,
      hVNeighbor w hw]
  have hQStats (u : V) (hu : u ∈ Q) :
      G.degree u = 4 ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 1 := by
    have hum := (Finset.mem_erase.mp hu).2
    have huw := (G.mem_neighborFinset w u).mp hum
    have huS : u ∈ S := by
      apply Finset.mem_compl.mpr
      intro hun
      exact hNeighborInd v hw hun huw.ne huw
    have hInduced := hCubic ⟨u, huS⟩ (Finset.mem_erase.mp hu).1
    rw [induced_degree_eq_inter] at hInduced
    change (G.neighborFinset u ∩ S).card = 3 at hInduced
    have hPartition := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [Finset.sdiff_eq_inter_compl, G.card_neighborFinset_eq_degree] at hPartition
    change (G.neighborFinset u ∩ S).card + _ = _ at hPartition
    have hPos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw.symm, hw⟩⟩
    have := hFour u
    omega
  have hNoCross (u z : V) (hu : u ∈ Q) (hz : z ∈ P) : ¬G.Adj u z := by
    intro huz
    have huw := (G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2
    have hSubset : ({w, z} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxw | hx
      · subst x
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw.symm, hw⟩
      · have : x = z := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr huz, (Finset.mem_erase.mp hz).2⟩
    have hLe := Finset.card_le_card hSubset
    rw [Finset.card_pair ((Finset.mem_erase.mp hz).1.symm), (hQStats u hu).2] at hLe
    omega
  have hDisjoint : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro u huP huQ
    have huw := (G.mem_neighborFinset w u).mp (Finset.mem_erase.mp huQ).2
    exact hNeighborInd v hw (Finset.mem_erase.mp huP).2 huw.ne huw
  let F := P ∪ Q
  have hFCard : F.card = 5 := by
    rw [show F = P ∪ Q from rfl, Finset.card_union_of_disjoint hDisjoint, hPCard, hQCard]
  have hFInd : G.IsIndepSet (F : Set V) := by
    intro u hu z hz hne hadj
    rcases Finset.mem_union.mp hu with huP | huQ <;>
      rcases Finset.mem_union.mp hz with hzP | hzQ
    · exact hNeighborInd v (Finset.mem_erase.mp huP).2 (Finset.mem_erase.mp hzP).2 hne hadj
    · exact hNoCross z u hzQ huP hadj.symm
    · exact hNoCross u z huQ hzP hadj
    · exact hNeighborInd w (Finset.mem_erase.mp huQ).2 (Finset.mem_erase.mp hzQ).2 hne hadj
  have hFSum : (∑ u ∈ F, G.degree u) = 20 := by
    calc
      _ = ∑ _u ∈ F, 4 := by
        apply Finset.sum_congr rfl
        intro u hu
        rcases Finset.mem_union.mp hu with huP | huQ
        · exact hVNeighbor u (Finset.mem_erase.mp huP).2
        · exact (hQStats u huQ).1
      _ = _ := by simp [hFCard]
  have hFC : Fᶜ.card = 11 := by rw [Finset.card_compl, hSize, hFCard]
  have he := edge_count_delete_independent G F hFInd
  have hl := hEleven _ hFC
  omega

/-- The 37-edge bound on seventeen vertices, using the sixteen-vertex bound. -/
theorem remote_seventeen_edge_count (hSize : Fintype.card V = 17)
    (hTriangle : G.CliqueFree 3)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hSixteen : ∀ S : Finset V, S.card = 16 → 31 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    37 ≤ G.edgeFinset.card := by
  have hDelete (v : V) : 31 ≤ (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    have hc : ({v} : Finset V)ᶜ.card = 16 := by rw [Finset.card_compl, hSize]; simp
    have hOriginal := hSixteen _ hc
    have hFinset := edge_count_delete_independent G ({v} : Finset V) (by simp)
    rw [Finset.sum_singleton] at hFinset
    have hSet := G.card_edgeFinset_induce_compl_singleton v
    rw [G.card_edgeFinset_deleteIncidenceSet] at hSet
    omega
  have h36 := vertex_deletion_average G 31 hDelete
  rw [hSize] at h36
  by_contra! hLower
  have hEdges : G.edgeFinset.card = 36 := by omega
  have hMax (v : V) : G.degree v ≤ 5 := by
    have hv := hDelete v
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
      hEdges] at hv
    omega
  have h12 := induced_lower_succ (next := 15) G hEleven (by omega)
  have h13 := induced_lower_succ (next := 18) G h12 (by omega)
  have hNeighborInd (v : V) : G.IsIndepSet (↑(G.neighborFinset v) : Set V) := by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hTriangle v
  have hFour (v : V) (hv : G.degree v = 4) :
      (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 18 := by
    have hc : (G.neighborFinset v)ᶜ.card = 13 := by
      rw [Finset.card_compl, G.card_neighborFinset_eq_degree, hv, hSize]
    have hl := h13 _ hc
    have he := edge_count_delete_independent G _ (hNeighborInd v)
    omega
  have hFive (v : V) (hv : G.degree v = 5) :
      (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 21 := by
    have hc : (G.neighborFinset v)ᶜ.card = 12 := by
      rw [Finset.card_compl, G.card_neighborFinset_eq_degree, hv, hSize]
    have hl := h12 _ hc
    have he := edge_count_delete_independent G _ (hNeighborInd v)
    omega
  obtain ⟨v, hv, hTight⟩ := remote_seventeen_tight_neighbor G hSize hEdges hMax hFour hFive
  let S := (G.neighborFinset v)ᶜ
  let K := G.induce (S : Set V)
  have hS : S.card = 13 := by
    rw [show S = (G.neighborFinset v)ᶜ from rfl, Finset.card_compl, hSize,
      G.card_neighborFinset_eq_degree, hv]
  have hKEdges : K.edgeFinset.card = 18 := by
    have he := edge_count_delete_independent G _ (hNeighborInd v)
    change K.edgeFinset.card + _ = _ at he
    omega
  have hCubic := cubic_neighborhood_complement G v rfl hS hKEdges hMax hEleven
  have hpExists : ∃ p ∈ G.neighborFinset v, G.degree p = 5 := by
    by_contra! hn
    have hSum := Finset.sum_le_sum (s := G.neighborFinset v)
      (fun p hp => show G.degree p ≤ 4 by have := hMax p; have := hn p hp; omega)
    simp [G.card_neighborFinset_eq_degree, hv] at hSum
    omega
  obtain ⟨p, hp, hpFive⟩ := hpExists
  have hvp : G.Adj v p := (G.mem_neighborFinset v p).mp hp
  have hvNp : v ∈ G.neighborFinset p := (G.mem_neighborFinset p v).mpr hvp.symm
  have hpS : p ∉ S := fun h => Finset.mem_compl.mp h hp
  have hPInd := G.isIndepSet_neighborSet_of_triangleFree hTriangle p
  have hPSubset : G.neighborFinset p ⊆ S := by
    intro u hu
    apply Finset.mem_compl.mpr
    intro hvu
    have hpu := (G.mem_neighborFinset p u).mp hu
    have huv := (G.mem_neighborFinset v u).mp hvu
    exact hPInd hvp.symm hpu huv.ne huv
  have hAvailable : ((G.neighborFinset p).erase v).card = 4 := by
    rw [Finset.card_erase_of_mem hvNp, G.card_neighborFinset_eq_degree, hpFive]
  obtain ⟨T, hT, hTCard⟩ := Finset.exists_subset_card_eq (by rw [hAvailable]; decide : 3 ≤
      ((G.neighborFinset p).erase v).card)
  have hTSub : T ⊆ S := fun _ hu => hPSubset (Finset.mem_erase.mp (hT hu)).2
  let Tsub := T.subtype (· ∈ (S : Set V))
  have hTMap : Tsub.map (Function.Embedding.subtype (· ∈ (S : Set V))) = T :=
    Finset.subtype_map_of_mem hTSub
  have hTSubCard : Tsub.card = 3 := by
    rw [← hTMap, Finset.card_map] at hTCard
    exact hTCard
  have hTInd : K.IsIndepSet (Tsub : Set (S : Set V)) := by
    intro u hu w hw hne hadj
    have hum := (Finset.mem_erase.mp (hT (Finset.mem_subtype.mp hu))).2
    have hwm := (Finset.mem_erase.mp (hT (Finset.mem_subtype.mp hw))).2
    exact hPInd ((G.mem_neighborFinset p _).mp hum) ((G.mem_neighborFinset p _).mp hwm)
      (fun he => hne (Subtype.ext he)) hadj
  have hTSum : (∑ u ∈ Tsub, K.degree u) = 9 := by
    calc
      _ = ∑ _u ∈ Tsub, 3 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply hCubic
        exact (Finset.mem_erase.mp (hT (Finset.mem_subtype.mp hu))).1
      _ = _ := by simp [hTSubCard]
  have hRemain := edge_count_delete_independent K Tsub hTInd
  rw [hTSum, hKEdges] at hRemain
  have hRemainMap :
      Tsubᶜ.map (Function.Embedding.subtype (· ∈ (S : Set V))) = S \ T := by
    ext u
    constructor
    · intro hu
      obtain ⟨w, hw, hwu⟩ := Finset.mem_map.mp hu
      change w.val = u at hwu
      subst u
      exact Finset.mem_sdiff.mpr ⟨w.prop, fun h => Finset.mem_compl.mp hw (Finset.mem_subtype.mpr h)⟩
    · intro hu
      obtain ⟨huS, huT⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_map.mpr ⟨⟨u, huS⟩, Finset.mem_compl.mpr
        (fun h => huT (Finset.mem_subtype.mp h)), rfl⟩
  change ((G.induce (S : Set V)).induce (↑Tsubᶜ : Set (S : Set V))).edgeFinset.card + 9 = 18
    at hRemain
  rw [edge_count_induce_map, hRemainMap] at hRemain
  let W := insert p (S \ T)
  have hpW : p ∈ W := Finset.mem_insert_self _ _
  have hpX : p ∉ S \ T := fun h => hpS (Finset.mem_sdiff.mp h).1
  have hW : W.card = 11 := by
    rw [Finset.card_insert_of_notMem hpX, Finset.card_sdiff_of_subset hTSub, hS, hTCard]
  let pW : (W : Set V) := ⟨p, hpW⟩
  have hPDegree : (G.induce (W : Set V)).degree pW = 2 := by
    rw [induced_degree_eq_inter]
    have hInter : G.neighborFinset p ∩ W = G.neighborFinset p \ T := by
      ext u
      constructor
      · rintro hu
        obtain ⟨hun, huw⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_insert.mp huw with rfl | huX
        · exact (G.notMem_neighborFinset_self _ hun).elim
        · exact Finset.mem_sdiff.mpr ⟨hun, (Finset.mem_sdiff.mp huX).2⟩
      · rintro hu
        obtain ⟨hun, hut⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_inter.mpr ⟨hun, Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨hPSubset hun, hut⟩)⟩
    change (G.neighborFinset p ∩ W).card = 2
    rw [hInter, Finset.card_sdiff_of_subset (fun _ hu => (Finset.mem_erase.mp (hT hu)).2),
      G.card_neighborFinset_eq_degree, hpFive, hTCard]
  have hDeleted := (G.induce (W : Set V)).card_edgeFinset_induce_compl_singleton pW
  rw [(G.induce (W : Set V)).card_edgeFinset_deleteIncidenceSet, hPDegree,
    edge_count_induce_erase] at hDeleted
  have hErase : W.erase pW.val = S \ T := Finset.erase_insert hpX
  rw [hErase] at hDeleted
  have := hEleven W hW
  omega

omit [Fintype V] [DecidableEq V] in
private theorem induced_preserves_edge_bound (S : Finset V) (size lower : ℕ)
    (hBound : ∀ T : Finset V, T.card = size → lower ≤ (G.induce (T : Set V)).edgeFinset.card) :
    ∀ T : Finset (S : Set V), T.card = size →
      lower ≤ ((G.induce (S : Set V)).induce (T : Set (S : Set V))).edgeFinset.card := by
  intro T hT
  rw [edge_count_induce_map]
  apply hBound
  rwa [Finset.card_map]

private theorem induced_preserves_max_degree (S : Finset V) (upper : ℕ)
    (hMax : ∀ v, G.degree v ≤ upper) (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u ≤ upper := by
  rw [induced_degree_eq_inter]
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    (by rw [G.card_neighborFinset_eq_degree]; exact hMax u.val)

/-- The 37-edge bound with no intervening bound assumed. -/
theorem remote_seventeen_edge_count_from_densities (hSize : Fintype.card V = 17)
    (hTriangle : G.CliqueFree 3) (hMax : ∀ v, G.degree v ≤ 7)
    (hTen : ∀ S : Finset V, S.card = 10 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    37 ≤ G.edgeFinset.card := by
  apply remote_seventeen_edge_count G hSize hTriangle hEleven
  intro S hS
  apply remote_sixteen_edge_count (G.induce (S : Set V))
  · rw [← Set.toFinset_card, Finset.toFinset_coe, hS]
  · rw [G.cliqueFree_induce_iff]
    exact fun T _ ht => hTriangle T ht
  · exact induced_preserves_max_degree G S 7 hMax
  · exact induced_preserves_edge_bound G S 10 7 hTen
  · exact induced_preserves_edge_bound G S 11 12 hEleven

def remoteEdgeFloor (n : ℕ) : ℕ :=
  ([26, 31, 37, 42, 47, 53, 59, 65, 72] : List ℕ)[n - 15]?.getD 0

private theorem ambient_deletion_bound {n lower : ℕ} (hSize : Fintype.card V = n + 1)
    (hBound : ∀ S : Finset V, S.card = n → lower ≤ (G.induce (S : Set V)).edgeFinset.card)
    (v : V) :
    lower ≤ (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
  have hc : ({v} : Finset V)ᶜ.card = n := by
    rw [Finset.card_compl, hSize, Finset.card_singleton]
    omega
  have hOriginal := hBound _ hc
  have hFinset := edge_count_delete_independent G ({v} : Finset V) (by simp)
  rw [Finset.sum_singleton] at hFinset
  have hSet := G.card_edgeFinset_induce_compl_singleton v
  rw [G.card_edgeFinset_deleteIncidenceSet] at hSet
  omega

/-- Local density bounds at every nonneighborhood order used in the order-24 proof. -/
theorem remote_edge_count_by_order (hSizeMin : 15 ≤ Fintype.card V)
    (hSizeMax : Fintype.card V ≤ 23) (hTriangle : G.CliqueFree 3)
    (hMax : ∀ v, G.degree v ≤ 7)
    (hTen : ∀ S : Finset V, S.card = 10 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hEleven : ∀ S : Finset V, S.card = 11 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    remoteEdgeFloor (Fintype.card V) ≤ G.edgeFinset.card := by
  have hTriangleInduce (S : Finset V) : (G.induce (S : Set V)).CliqueFree 3 := by
    rw [G.cliqueFree_induce_iff]
    exact fun T _ ht => hTriangle T ht
  have h17 (S : Finset V) (hS : S.card = 17) : 37 ≤ (G.induce (S : Set V)).edgeFinset.card := by
    apply remote_seventeen_edge_count_from_densities (G.induce (S : Set V))
    · rw [← Set.toFinset_card, Finset.toFinset_coe, hS]
    · exact hTriangleInduce S
    · exact induced_preserves_max_degree G S 7 hMax
    · exact induced_preserves_edge_bound G S 10 7 hTen
    · exact induced_preserves_edge_bound G S 11 12 hEleven
  have h18 := induced_lower_succ (next := 42) G h17 (by omega)
  have h19 := induced_lower_succ (next := 47) G h18 (by omega)
  have h20 := induced_lower_succ (next := 53) G h19 (by omega)
  have h21 := induced_lower_succ (next := 59) G h20 (by omega)
  have h22 := induced_lower_succ (next := 65) G h21 (by omega)
  have hs : Fintype.card V = 15 ∨ Fintype.card V = 16 ∨ Fintype.card V = 17 ∨
      Fintype.card V = 18 ∨ Fintype.card V = 19 ∨ Fintype.card V = 20 ∨
      Fintype.card V = 21 ∨ Fintype.card V = 22 ∨ Fintype.card V = 23 := by omega
  rcases hs with hSize | hSize | hSize | hSize | hSize | hSize | hSize | hSize | hSize
  · calc
      remoteEdgeFloor (Fintype.card V) = 26 := by rw [hSize]; rfl
      _ ≤ G.edgeFinset.card := remote_fifteen_edge_count G hSize hTriangle hMax hTen hEleven
  · calc
      remoteEdgeFloor (Fintype.card V) = 31 := by rw [hSize]; rfl
      _ ≤ G.edgeFinset.card := remote_sixteen_edge_count G hSize hTriangle hMax hTen hEleven
  · calc
      remoteEdgeFloor (Fintype.card V) = 37 := by rw [hSize]; rfl
      _ ≤ G.edgeFinset.card :=
        remote_seventeen_edge_count_from_densities G hSize hTriangle hMax hTen hEleven
  · have hAvg := vertex_deletion_average G 37 (ambient_deletion_bound G hSize h17)
    rw [hSize] at hAvg ⊢
    change 42 ≤ G.edgeFinset.card
    omega
  · have hAvg := vertex_deletion_average G 42 (ambient_deletion_bound G hSize h18)
    rw [hSize] at hAvg ⊢
    change 47 ≤ G.edgeFinset.card
    omega
  · have hAvg := vertex_deletion_average G 47 (ambient_deletion_bound G hSize h19)
    rw [hSize] at hAvg ⊢
    change 53 ≤ G.edgeFinset.card
    omega
  · have hAvg := vertex_deletion_average G 53 (ambient_deletion_bound G hSize h20)
    rw [hSize] at hAvg ⊢
    change 59 ≤ G.edgeFinset.card
    omega
  · have hAvg := vertex_deletion_average G 59 (ambient_deletion_bound G hSize h21)
    rw [hSize] at hAvg ⊢
    change 65 ≤ G.edgeFinset.card
    omega
  · have hAvg := vertex_deletion_average G 65 (ambient_deletion_bound G hSize h22)
    rw [hSize] at hAvg ⊢
    change 72 ≤ G.edgeFinset.card
    omega

private theorem edge_count_insert_vertex (T : Finset V) (r : V) (hr : r ∉ T) :
    (G.induce (↑(insert r T) : Set V)).edgeFinset.card =
      (G.induce (T : Set V)).edgeFinset.card + (G.neighborFinset r ∩ T).card := by
  let W := insert r T
  let root : (W : Set V) := ⟨r, Finset.mem_insert_self _ _⟩
  have hDegree : (G.induce (W : Set V)).degree root = (G.neighborFinset r ∩ T).card := by
    rw [induced_degree_eq_inter]
    change (G.neighborFinset r ∩ W).card = _
    congr 1
    ext u
    by_cases hu : u = r
    · subst u; simp
    · simp only [W, Finset.mem_inter, Finset.mem_insert, hu, false_or]
  have hDelete := (G.induce (W : Set V)).card_edgeFinset_induce_compl_singleton root
  rw [(G.induce (W : Set V)).card_edgeFinset_deleteIncidenceSet, hDegree,
    edge_count_induce_erase] at hDelete
  have hErase : W.erase root.val = T := Finset.erase_insert hr
  rw [hErase] at hDelete
  have hLe := (G.induce (W : Set V)).degree_le_card_edgeFinset root
  rw [hDegree] at hLe
  change (G.induce (W : Set V)).edgeFinset.card = _
  omega

private theorem edge_count_insert_isolate (T : Finset V) (r : V) (hr : r ∉ T)
    (hIsolated : ∀ u ∈ T, ¬G.Adj r u) :
    (G.induce (↑(insert r T) : Set V)).edgeFinset.card =
      (G.induce (T : Set V)).edgeFinset.card := by
  rw [edge_count_insert_vertex G T r hr]
  have hEmpty : G.neighborFinset r ∩ T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hun, huT⟩ := Finset.mem_inter.mp hu
    exact hIsolated u huT ((G.mem_neighborFinset r u).mp hun)
  simp [hEmpty]

private theorem edge_count_independent_zero (T : Finset V) (hInd : G.IsIndepSet (T : Set V)) :
    (G.induce (T : Set V)).edgeFinset.card = 0 := by
  rw [← G.card_filter_edgeFinset_toFinset_subset, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e he ht
  obtain ⟨u, v⟩ := e
  have hadj : G.Adj u v := mem_edgeFinset.mp he
  exact hInd (ht (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
    (ht (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))) hadj.ne hadj

/-- Every eleven-set has at least seven edges in a hypothetical 24-vertex counterexample. -/
theorem order24_eleven_bound (hSize : Fintype.card V = 24)
    (hTriangle : G.CliqueFree 3)
    (hTwelve : ∀ S : Finset V, S.card = 12 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (A : Finset V) (hA : A.card = 11) : 7 ≤ (G.induce (A : Set V)).edgeFinset.card := by
  by_contra! hSparse
  have hCross (u : V) (hu : u ∈ Aᶜ) : 6 ≤ (G.neighborFinset u ∩ A).card := by
    have hn := Finset.mem_compl.mp hu
    have hCount := hTwelve (insert u A) (by rw [Finset.card_insert_of_notMem hn, hA])
    rw [edge_count_insert_vertex G A u hn] at hCount
    omega
  have hInd : G.IsIndepSet (↑Aᶜ : Set V) := by
    intro u hu v hv _ huv
    have hDis : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset v ∩ A) := by
      apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      have huw := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw1).1
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw2).1
      exact (G.isIndepSet_neighborSet_of_triangleFree hTriangle u) huv huw hvw.ne hvw
    have hUnion :
        (G.neighborFinset u ∩ A) ∪ (G.neighborFinset v ∩ A) ⊆ A :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hCard := Finset.card_le_card hUnion
    rw [Finset.card_union_of_disjoint hDis, hA] at hCard
    have := hCross u hu
    have := hCross v hv
    omega
  have hOutside : (Aᶜ).card = 13 := by rw [Finset.card_compl, hSize, hA]
  obtain ⟨S, hS, hCard⟩ := Finset.exists_subset_card_eq (by rw [hOutside]; decide : 12 ≤ (Aᶜ).card)
  have hEmpty := edge_count_independent_zero G S (hInd.mono hS)
  have := hTwelve S hCard
  omega

set_option maxHeartbeats 800000 in
/-- In the order-24 small-independence branch, the induced density assumptions
and maximal triangle-freeness force at least 75 edges. -/
theorem order24_edge_count (hSize : Fintype.card V = 24)
    (hTriangle : G.CliqueFree 3)
    (hMax : ∀ v, G.degree v ≤ 8)
    (hMaximal : ∀ r u, r ≠ u → ¬G.Adj r u → ∃ w, G.Adj r w ∧ G.Adj u w)
    (hEleven : ∀ S : Finset V, S.card = 11 → 7 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hTwelve : ∀ S : Finset V, S.card = 12 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    75 ≤ G.edgeFinset.card := by
  let lower (d : ℕ) := remoteEdgeFloor (23 - d)
  have hLocal (r : V) : lower (G.degree r) ≤
      (G.induce (↑(G.neighborFinset r)ᶜ : Set V)).edgeFinset.card := by
    let S := (G.neighborFinset r)ᶜ
    have hrS : r ∈ S := Finset.mem_compl.mpr (by simp)
    let H := S.erase r
    have hSizeH : Fintype.card (H : Set V) = 23 - G.degree r := by
      rw [← Set.toFinset_card, Finset.toFinset_coe]
      change (S.erase r).card = _
      rw [Finset.card_erase_of_mem hrS, show S = (G.neighborFinset r)ᶜ from rfl,
        Finset.card_compl, hSize, G.card_neighborFinset_eq_degree]
      omega
    have hNo (u : V) (hu : u ∈ H) : ¬G.Adj r u := by
      intro hadj
      exact Finset.mem_compl.mp (Finset.mem_erase.mp hu).2 ((G.mem_neighborFinset r u).mpr hadj)
    have hHEdges :
        (G.induce (H : Set V)).edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card := by
      let root : (S : Set V) := ⟨r, hrS⟩
      have hDegree : (G.induce (S : Set V)).degree root = 0 := by
        rw [induced_degree_eq_inter]
        change (G.neighborFinset r ∩ (G.neighborFinset r)ᶜ).card = 0
        simp
      have hDelete := (G.induce (S : Set V)).card_edgeFinset_induce_compl_singleton root
      rw [(G.induce (S : Set V)).card_edgeFinset_deleteIncidenceSet, hDegree,
        edge_count_induce_erase, Nat.sub_zero] at hDelete
      exact hDelete
    change lower (G.degree r) ≤ (G.induce (S : Set V)).edgeFinset.card
    rw [← hHEdges]
    have hHTriangle : (G.induce (H : Set V)).CliqueFree 3 := by
      rw [G.cliqueFree_induce_iff]
      exact fun T _ ht => hTriangle T ht
    have hHMax (u : (H : Set V)) : (G.induce (H : Set V)).degree u ≤ 7 := by
      obtain ⟨w, hrw, huw⟩ := hMaximal r u.val (Finset.mem_erase.mp u.prop).1.symm
        (hNo u.val u.prop)
      have hw : w ∈ G.neighborFinset u.val := (G.mem_neighborFinset u.val w).mpr huw
      have hwH : w ∉ H := fun h => hNo w h hrw
      have hSubset : G.neighborFinset u.val ∩ H ⊆ (G.neighborFinset u.val).erase w := by
        intro x hx
        obtain ⟨hxn, hxH⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hwH (h ▸ hxH), hxn⟩
      have hCard := Finset.card_le_card hSubset
      rw [Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree] at hCard
      rw [induced_degree_eq_inter]
      have := hMax u.val
      omega
    have hPreserve (k b : ℕ)
        (hBound : ∀ T : Finset V, T.card = k + 1 → b ≤ (G.induce (T : Set V)).edgeFinset.card) :
        ∀ T : Finset (H : Set V), T.card = k →
          b ≤ ((G.induce (H : Set V)).induce (T : Set (H : Set V))).edgeFinset.card := by
      intro T hT
      rw [edge_count_induce_map]
      let U := T.map (Function.Embedding.subtype (· ∈ (H : Set V)))
      have hU : U ⊆ H := by
        intro u hu
        obtain ⟨x, _, hxu⟩ := Finset.mem_map.mp hu
        change x.val = u at hxu
        exact hxu ▸ x.prop
      have hr : r ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
      have hCard : (insert r U).card = k + 1 := by rw [Finset.card_insert_of_notMem hr, Finset.card_map, hT]
      have hE := hBound (insert r U) hCard
      rw [edge_count_insert_isolate G U r hr (fun u hu => hNo u (hU hu))] at hE
      exact hE
    have hEdgeBound := remote_edge_count_by_order (G.induce (H : Set V))
      (by rw [hSizeH]; have := hMax r; omega)
      (by rw [hSizeH]; omega) hHTriangle hHMax
      (hPreserve 10 7 hEleven) (hPreserve 11 12 hTwelve)
    rw [hSizeH] at hEdgeBound
    exact hEdgeBound
  have hPointwise (v : V) : 7 * G.degree v + 31 ≤ G.degree v ^ 2 + lower (G.degree v) := by
    have := hMax v
    interval_cases hDeg : G.degree v <;> decide
  have hSum := (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hPointwise v)).trans
    (neighborhood_deletion_sum G lower hTriangle hLocal)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, hSize] at hSum
  simp [hSize] at hSum
  omega

/-- The edge floor directly from the 12-set density in the maximal degree-eight branch. -/
theorem order24_edge_count_from_dense_halves (hSize : Fintype.card V = 24)
    (hTriangle : G.CliqueFree 3) (hMax : ∀ v, G.degree v ≤ 8)
    (hMaximal : ∀ r u, r ≠ u → ¬G.Adj r u → ∃ w, G.Adj r w ∧ G.Adj u w)
    (hTwelve : ∀ S : Finset V, S.card = 12 → 12 ≤ (G.induce (S : Set V)).edgeFinset.card) :
    75 ≤ G.edgeFinset.card :=
  order24_edge_count G hSize hTriangle hMax hMaximal (order24_eleven_bound G hSize hTriangle hTwelve)
    hTwelve

/-- The degree-sum bound for a fifteen-vertex nonneighborhood. -/
theorem remote_fifteen_budget (m n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 = 15)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 = 2 * m)
    (hLocal :
      25 * n0 + 22 * n1 + 22 * n2 + 24 * n3 + 28 * n4 + 32 * n5 + 39 * n6 + 49 * n7 ≤
        15 * m) :
    26 ≤ m ∧ (m = 26 → n0 = 0 ∧ n1 = 0 ∧ n2 ≤ 1 ∧ n6 = 0 ∧ n7 = 0) := by
  omega

theorem remote_eighteen_budget (m : ℕ) (hDelete : 2 * m ≤ 18 * (m - 36))
    (hSub : 36 ≤ m) : 41 ≤ m := by
  omega

theorem remote_nineteen_budget (m : ℕ) (hDelete : 2 * m ≤ 19 * (m - 41))
    (hSub : 41 ≤ m) : 46 ≤ m := by
  omega

/-- Equality at the improved 24-vertex edge lower bound requires 6-regularity. -/
theorem order24_profile (m n4 n5 n6 n7 n8 : ℕ)
    (hSize : n4 + n5 + n6 + n7 + n8 = 24)
    (hDegrees : 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 2 * m)
    (hLocal : 62 * n4 + 66 * n5 + 72 * n6 + 80 * n7 + 90 * n8 ≤ 24 * m) :
    72 ≤ m ∧ (m = 72 → n6 = 24) ∧
      (n7 + n8 > 0 → 73 ≤ m) ∧
      (m = 73 → 4 * n4 + n5 + n7 + 4 * n8 ≤ 10) := by
  omega

theorem order24_profile_after_remote_seventeen (m n4 n5 n6 n7 n8 : ℕ)
    (hSize : n4 + n5 + n6 + n7 + n8 = 24)
    (hDegrees : 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 2 * m)
    (hLocal : 63 * n4 + 67 * n5 + 73 * n6 + 80 * n7 + 90 * n8 ≤ 24 * m) :
    75 ≤ m ∧ 0 < n7 + n8 ∧ (m = 75 → 4 * n4 + n5 + 3 * n8 ≤ 6) := by
  omega

end Erdos128Order24Deletion

#print axioms Erdos128Order24Deletion.edge_count_delete_independent
#print axioms Erdos128Order24Deletion.neighborhood_deletion_sum
#print axioms Erdos128Order24Deletion.vertex_deletion_average
#print axioms Erdos128Order24Deletion.remote_fifteen_edge_count
#print axioms Erdos128Order24Deletion.remote_sixteen_edge_count
#print axioms Erdos128Order24Deletion.remote_seventeen_tight_neighbor
#print axioms Erdos128Order24Deletion.thirteen_cubic_after_isolate
#print axioms Erdos128Order24Deletion.remote_seventeen_edge_count
#print axioms Erdos128Order24Deletion.remote_seventeen_edge_count_from_densities
#print axioms Erdos128Order24Deletion.remote_edge_count_by_order
#print axioms Erdos128Order24Deletion.order24_edge_count
#print axioms Erdos128Order24Deletion.order24_edge_count_from_dense_halves
#print axioms Erdos128Order24Deletion.remote_fifteen_budget
#print axioms Erdos128Order24Deletion.order24_profile
#print axioms Erdos128Order24Deletion.order24_profile_after_remote_seventeen
