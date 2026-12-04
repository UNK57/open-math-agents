import Mathlib.Tactic

namespace Erdos128Order26IndependentNine

theorem small_crossing_budget {b x n1 n2 n3 high : ℕ}
    (hSize : n1 + n2 + n3 + high = b)
    (hCross : n1 + 2 * n2 + 3 * n3 + 4 * high ≤ x)
    (hFew : n1 + n2 + n3 ≤ 8) (hOne : n1 ≤ 1) (hTwo : n1 + n2 ≤ 2)
    (hWithOneAndTwo : n1 = 1 → n2 = 1 → n3 = 0) :
    4 * b ≤ x + 10 := by
  by_cases h : n1 = 1 ∧ n2 = 1
  · have := hWithOneAndTwo h.1 h.2
    omega
  · omega

theorem independent_nine_edge_budget {x y n1 n2 n3 high : ℕ}
    (hSize : n1 + n2 + n3 + high = 17)
    (hCross : n1 + 2 * n2 + 3 * n3 + 4 * high ≤ x)
    (hFew : n1 + n2 + n3 ≤ 8) (hOne : n1 ≤ 1) (hTwo : n1 + n2 ≤ 2)
    (hWithOneAndTwo : n1 = 1 → n2 = 1 → n3 = 0)
    (hOutside : 27 ≤ y)
    (hOneBound : n1 = 1 → n3 ≤ y - 22)
    (hTwoBound : n2 = 1 → n3 ≤ y - 21)
    (hTwoLowBound : n2 = 2 → n3 ≤ y - 23 ∨ n3 ≤ 4) :
    87 ≤ x + y := by
  have hFloor := small_crossing_budget hSize hCross hFew hOne hTwo hWithOneAndTwo
  by_contra! h
  have hUpper : y ≤ 28 := by omega
  have hn2 : n2 ≤ 2 := by omega
  interval_cases n1 <;> interval_cases n2 <;> omega

theorem degree_nine_edge_budget {x y : ℕ} (hCross : 54 ≤ x) (hRemote : 30 ≤ y) :
    93 ≤ x + y + 9 := by
  omega

end Erdos128Order26IndependentNine

#print axioms Erdos128Order26IndependentNine.small_crossing_budget
#print axioms Erdos128Order26IndependentNine.independent_nine_edge_budget
#print axioms Erdos128Order26IndependentNine.degree_nine_edge_budget
