import Mathlib.Tactic

namespace Erdos128Order24DegreeEight

theorem low_crossing_profiles {x n1 n2 n3 high : ℕ}
    (hSize : n1 + n2 + n3 + high = 15)
    (hCross : n1 + 2 * n2 + 3 * n3 + 4 * high ≤ x)
    (hUpper : x ≤ 43) (hOne : n1 ≤ 1) (hLow : n1 + n2 ≤ 3)
    (hWithOne : n1 = 1 → n2 ≤ 1) :
    42 ≤ x ∧
      ((n1 = 1 ∧ n2 = 0 ∧ n3 = 14 ∧ x = 43) ∨
       (n1 = 1 ∧ n2 = 1 ∧ (x = 42 → n3 = 13) ∧ (x = 43 → 12 ≤ n3)) ∨
       (n1 = 0 ∧ n2 = 2 ∧ n3 = 13 ∧ x = 43) ∨
       (n1 = 0 ∧ n2 = 3 ∧ (x = 42 → n3 = 12) ∧ (x = 43 → 11 ≤ n3))) := by
  omega

theorem four_low_budget {n3 high x : ℕ}
    (hSize : n3 + high = 11) (hDegree : 2 * n3 ≤ 16)
    (hCross : 8 + 3 * n3 + 4 * high ≤ x) : 44 ≤ x := by
  omega

theorem two_single_crossing_budget {n3 high x : ℕ}
    (hSize : n3 + high = 13) (hDegree : n3 ≤ 12)
    (hCross : 2 + 3 * n3 + 4 * high ≤ x) :
    42 ≤ x ∧ (x ≤ 43 → 11 ≤ n3) := by
  omega

theorem three_low_internal_budget {edges cross : ℕ}
    (hEdges : 1 ≤ edges ∧ edges ≤ 2)
    (hCapacity : cross + 2 * edges ≤ 15) :
    cross < 12 * (3 - edges) ∧
      (11 * (3 - edges) ≤ cross → edges = 2 ∧ cross = 11) := by
  omega

end Erdos128Order24DegreeEight

#print axioms Erdos128Order24DegreeEight.low_crossing_profiles
#print axioms Erdos128Order24DegreeEight.four_low_budget
#print axioms Erdos128Order24DegreeEight.two_single_crossing_budget
#print axioms Erdos128Order24DegreeEight.three_low_internal_budget
