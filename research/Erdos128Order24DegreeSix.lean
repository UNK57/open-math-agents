import Mathlib.Tactic

namespace Erdos128Order24DegreeSix

def localCost (degree : Fin 7) : ℕ :=
  ![33, 30, 29, 30, 34, 40, 48] degree

/-- The degree-sum budgets obtained by deletion in the seventeen-vertex graph. -/
theorem remote_edge_floor_and_profiles
    (counts : Fin 7 → ℕ) (m : ℕ)
    (hVertices : ∑ i, counts i = 17)
    (hDegreeSum : (∑ i, i.val * counts i) = 2 * m)
    (hLocal : (∑ i, localCost i * counts i) ≤ 17 * m) :
    34 ≤ m ∧
      (m = 34 → counts 4 = 17) ∧
      (m = 35 →
        (counts 0 = 0 ∧ counts 1 = 0 ∧ counts 2 = 0) ∧
        ((counts 6 = 0 ∧ counts 3 ≤ 2 ∧ counts 5 = counts 3 + 2) ∨
         (counts 6 = 1 ∧ counts 3 ≤ 1 ∧ counts 5 = counts 3))) := by
  have f1 : (0 : Fin 6).succ = (1 : Fin 7) := by decide
  have f2 : (0 : Fin 5).succ.succ = (2 : Fin 7) := by decide
  have f3 : (0 : Fin 4).succ.succ.succ = (3 : Fin 7) := by decide
  have f4 : (0 : Fin 3).succ.succ.succ.succ = (4 : Fin 7) := by decide
  have f5 : (0 : Fin 2).succ.succ.succ.succ.succ = (5 : Fin 7) := by decide
  have f6 : (0 : Fin 1).succ.succ.succ.succ.succ.succ = (6 : Fin 7) := by decide
  have k0 : localCost 0 = 33 := by decide
  have k1 : localCost 1 = 30 := by decide
  have k2 : localCost 2 = 29 := by decide
  have k3 : localCost 3 = 30 := by decide
  have k4 : localCost 4 = 34 := by decide
  have k5 : localCost 5 = 40 := by decide
  have k6 : localCost 6 = 48 := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hVertices hDegreeSum hLocal
  simp only [f1, f2, f3, f4, f5, f6] at hVertices hDegreeSum hLocal
  norm_num [k0, k1, k2, k3, k4, k5, k6] at hDegreeSum hLocal
  omega

theorem no_four_regular_moore_five_cycle_count {cycles : ℕ} (h : 5 * cycles = 34 * 9) :
    False := by
  omega

def order24LocalCost : Fin 3 → ℕ := ![59, 63, 72]

/-- With the strengthened seventeen-set bound, maximum degree six at order
twenty-four forces equality in the edge upper bound and all degrees six. -/
theorem order24_max_six_degree_profile
    (counts : Fin 3 → ℕ) (m : ℕ)
    (hVertices : (∑ i, counts i) = 24)
    (hDegreeSum : (∑ i, (i.val + 4) * counts i) = 2 * m)
    (hLocal : (∑ i, order24LocalCost i * counts i) ≤ 24 * m) :
    m = 72 ∧ counts 2 = 24 := by
  norm_num [Fin.sum_univ_succ, order24LocalCost] at hVertices hDegreeSum hLocal
  omega

/-- The high crossing degrees of an independent eight-set cannot satisfy
both the total deficit budget and the individual-neighbor restrictions. -/
theorem order24_eight_set_excess_contradiction
    {V : Type} (high : Finset V) (degree : V → ℕ)
    (hHigh : ∀ v ∈ high, 4 ≤ degree v)
    (hExcess : (∑ v ∈ high, (degree v - 3)) ≤ 5)
    (hSixteen : 16 ≤ ∑ v ∈ high, degree v)
    (hTwenty : (∃ v ∈ high, degree v = 4) → 20 ≤ ∑ v ∈ high, degree v)
    (hTwentyFour : (∀ v ∈ high, degree v = 4) → 24 ≤ ∑ v ∈ high, degree v) :
    False := by
  have hFour : (∑ v ∈ high, degree v) ≤ 4 * ∑ v ∈ high, (degree v - 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v hv => by have := hHigh v hv; omega)
  have hSome : ∃ v ∈ high, degree v = 4 := by
    by_contra! h
    have hThree : (∑ v ∈ high, degree v) ≤ 3 * ∑ v ∈ high, (degree v - 3) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v hv => by
        have := hHigh v hv
        have := h v hv
        omega)
    omega
  have hT := hTwenty hSome
  have hAll : ∀ v ∈ high, degree v = 4 := by
    intro v hv
    by_contra hn
    have hStrict : (∑ u ∈ high, degree u) < 4 * ∑ u ∈ high, (degree u - 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum (fun u hu => by have := hHigh u hu; omega)
      exact ⟨v, hv, by have := hHigh v hv; omega⟩
    omega
  have := hTwentyFour hAll
  omega

theorem no_five_low_vertices_count {e : ℕ} (h : 3 * e = 5 * 4) : False := by
  omega

theorem remote_at_most_35_no_degree_seven
    (m n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 = 17)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 = 2 * m)
    (hSlack : 23 * n0 + 14 * n1 + 7 * n2 + 2 * n3 + 2 * n6 + 4 * n7 ≤ 5)
    (hEdges : m ≤ 35) : n7 = 0 := by
  omega

theorem remote_sixteen_edge_floor_and_equality
    (m n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 = 16)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 = 2 * m)
    (hLocal :
      29 * n0 + 26 * n1 + 25 * n2 + 27 * n3 + 31 * n4 + 37 * n5 + 43 * n6 + 52 * n7 ≤
        16 * m) :
    30 ≤ m ∧ (m = 30 → n3 = 4 ∧ n4 = 12) := by
  omega

theorem order24_small_independence_edge_floor
    (m n4 n5 n6 n7 n8 : ℕ)
    (hSize : n4 + n5 + n6 + n7 + n8 = 24)
    (hDegrees : 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 2 * m)
    (hLocal : 59 * n4 + 63 * n5 + 72 * n6 + 80 * n7 + 89 * n8 ≤ 24 * m) :
    71 ≤ m := by
  omega

end Erdos128Order24DegreeSix

#print axioms Erdos128Order24DegreeSix.remote_edge_floor_and_profiles
#print axioms Erdos128Order24DegreeSix.order24_max_six_degree_profile
#print axioms Erdos128Order24DegreeSix.order24_eight_set_excess_contradiction
#print axioms Erdos128Order24DegreeSix.order24_small_independence_edge_floor
