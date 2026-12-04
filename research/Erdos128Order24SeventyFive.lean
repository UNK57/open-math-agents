import Mathlib.Tactic

namespace Erdos128Order24SeventyFive

theorem remote_sixteen_excess {n0 n1 n2 n3 n4 n5 : ℕ}
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 = 16)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 = 62)
    (hLocal : 31 * n0 + 27 * n1 + 25 * n2 + 28 * n3 + 31 * n4 + 37 * n5 ≤ 16 * 31) :
    n0 = 0 ∧ n1 = 0 ∧ 2 ≤ n3 + 2 * n2 ∧ n3 + 2 * n2 ≤ 4 ∧
      n5 + 2 = n3 + 2 * n2 ∧
      (n4 + n5 ≤ 12 → n2 = 0 ∧ n3 = 4 ∧ n4 = 10 ∧ n5 = 2) := by
  have hSlack : 16 * n0 + 8 * n1 + 2 * n2 + n3 + 2 * n5 ≤ 8 := by omega
  have hZero : n0 = 0 := by omega
  have hOne : n1 = 0 := by
    by_contra hn
    have hOther : n1 = 1 ∧ n2 = 0 ∧ n3 = 0 ∧ n5 = 0 := by omega
    omega
  have hBalance : n5 + 2 = n3 + 2 * n2 := by omega
  have hBound : 2 ≤ n3 + 2 * n2 ∧ n3 + 2 * n2 ≤ 4 := by omega
  refine ⟨hZero, hOne, hBound.1, hBound.2, hBalance, ?_⟩
  intro hHigh
  omega

theorem degree_seven_profile {n4 n5 n6 n7 : ℕ}
    (hSize : n4 + n5 + n6 + n7 = 24)
    (hDegrees : 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 = 150)
    (hLocal : 63 * n4 + 67 * n5 + 73 * n6 + 81 * n7 ≤ 24 * 75) :
    n4 = 0 ∧ n5 = 0 ∧ n6 = 18 ∧ n7 = 6 := by
  omega

theorem matching_and_crossing_count {highEdges crossing : ℕ}
    (hHigh : highEdges ≤ 3) (hCrossing : crossing ≤ 36)
    (hDegreeSum : 2 * highEdges + crossing = 42) :
    highEdges = 3 ∧ crossing = 36 := by
  omega

end Erdos128Order24SeventyFive

#print axioms Erdos128Order24SeventyFive.remote_sixteen_excess
#print axioms Erdos128Order24SeventyFive.degree_seven_profile
#print axioms Erdos128Order24SeventyFive.matching_and_crossing_count
