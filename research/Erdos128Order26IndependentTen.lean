import Mathlib.Tactic

namespace Erdos128Order26IndependentTen

theorem six_outside_budget (s x y : ℕ) (hSum : x + y = 6) :
    (s = 3 → 2 * x + 2 * y ≤ 13) ∧
      (s = 4 → x + y + 6 ≤ 13) ∧ (s = 5 → 2 * 6 ≤ 13) := by
  omega

theorem outside_edge_floor (e13 e14 e15 e16 : ℕ)
    (h13 : 14 ≤ e13) (h14 : 14 * e13 ≤ 12 * e14)
    (h15 : 15 * e14 ≤ 13 * e15) (h16 : 16 * e15 ≤ 14 * e16) :
    23 ≤ e16 := by
  omega

theorem component_at_most_three (p q : ℕ) (hP : 1 ≤ p) (hPq : p ≤ q)
    (hMax : q ≤ 3) (hSmall : p ≤ 2) :
    5 * (p * q) ≤ 6 * (p + q) := by
  interval_cases p <;> interval_cases q <;> decide

theorem component_four_budget (p e : ℕ) (hP : p ≤ 3) (hE : e ≤ 4 * p + (16 - p - 4)) :
    e ≤ 21 := by
  omega

end Erdos128Order26IndependentTen

#print axioms Erdos128Order26IndependentTen.six_outside_budget
#print axioms Erdos128Order26IndependentTen.outside_edge_floor
#print axioms Erdos128Order26IndependentTen.component_at_most_three
#print axioms Erdos128Order26IndependentTen.component_four_budget
