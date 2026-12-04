import Mathlib.Tactic

namespace Erdos128Order26EdgeBound

theorem remote_twenty_budget (m n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 = 20)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
      7 * n7 + 8 * n8 + 9 * n9 = 2 * m)
    (hLocal : 49 * n0 + 45 * n1 + 43 * n2 + 43 * n3 + 46 * n4 + 50 * n5 + 56 * n6 +
      66 * n7 + 78 * n8 + 89 * n9 ≤ 20 * m) :
    50 ≤ m ∧ (m = 50 → n5 = 20) := by
  omega

theorem remote_twenty_one_budget (m n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 = 21)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
      7 * n7 + 8 * n8 + 9 * n9 = 2 * m)
    (hLocal : 56 * n0 + 51 * n1 + 48 * n2 + 48 * n3 + 50 * n4 + 55 * n5 + 61 * n6 +
      69 * n7 + 81 * n8 + 95 * n9 ≤ 21 * m) :
    59 ≤ m := by
  omega

theorem order26_edge_floor (m n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 = 26)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
      7 * n7 + 8 * n8 + 9 * n9 + 10 * n10 = 2 * m)
    (hLocal : 86 * n0 + 80 * n1 + 76 * n2 + 74 * n3 + 75 * n4 + 75 * n5 + 80 * n6 +
      88 * n7 + 98 * n8 + 111 * n9 + 125 * n10 ≤ 26 * m) :
    84 ≤ m ∧
      (m = 84 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n10 = 0 ∧
        3 * n5 + 2 * n8 + 7 * n9 ≤ 8) ∧
      (m = 84 → 0 < n9 → n5 = 0 ∧ n6 = 16 ∧ n7 = 9 ∧ n8 = 0 ∧ n9 = 1) := by
  have hIdentity :
      86 * n0 + 80 * n1 + 76 * n2 + 74 * n3 + 75 * n4 + 75 * n5 + 80 * n6 +
        88 * n7 + 98 * n8 + 111 * n9 + 125 * n10 =
      8 * (n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
        7 * n7 + 8 * n8 + 9 * n9 + 10 * n10) +
      32 * (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) +
      (54 * n0 + 40 * n1 + 28 * n2 + 18 * n3 + 11 * n4 + 3 * n5 +
        2 * n8 + 7 * n9 + 13 * n10) := by ring
  rw [hIdentity, hDegrees, hSize] at hLocal
  clear hIdentity
  have hSlack :
      54 * n0 + 40 * n1 + 28 * n2 + 18 * n3 + 11 * n4 + 3 * n5 +
        2 * n8 + 7 * n9 + 13 * n10 + 832 ≤ 10 * m := by
    clear hDegrees hSize
    omega
  clear hLocal
  have hFloor : 84 ≤ m := by
    clear hDegrees hSize
    omega
  have hBasic (he : m = 84) :
      n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n10 = 0 ∧
        3 * n5 + 2 * n8 + 7 * n9 ≤ 8 := by
    clear hDegrees hSize
    omega
  refine ⟨hFloor, hBasic, ?_⟩
  intro he h9
  obtain ⟨h0, h1, h2, h3, h4, h10, hBound⟩ := hBasic he
  have hHigh : n5 = 0 ∧ n8 = 0 ∧ n9 = 1 := by omega
  obtain ⟨h5, h8, h9eq⟩ := hHigh
  simp [h0, h1, h2, h3, h4, h5, h8, h9eq, h10, he] at hSize hDegrees
  omega

theorem degree_nine_crossing_budget (nearHigh farHigh between : ℕ)
    (hNear : nearHigh ≤ 9) (hFar : farHigh + between ≤ 42)
    (hBetween : 36 ≤ between) (hHigh : 36 ≤ nearHigh + farHigh) : False := by
  omega

theorem many_degree_eight_profile {n5 n6 n7 n8 slack : ℕ}
    (hSize : n5 + n6 + n7 + n8 = 26)
    (hDegrees : 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 168)
    (hSlack : 3 * n5 + 2 * n8 + slack ≤ 8) (hEight : 3 ≤ n8) :
    n5 = 0 ∧
      ((n8 = 3 ∧ n7 = 6 ∧ slack ≤ 2) ∨ (n8 = 4 ∧ n7 = 4 ∧ slack = 0)) := by
  omega

end Erdos128Order26EdgeBound

#print axioms Erdos128Order26EdgeBound.remote_twenty_budget
#print axioms Erdos128Order26EdgeBound.remote_twenty_one_budget
#print axioms Erdos128Order26EdgeBound.order26_edge_floor
#print axioms Erdos128Order26EdgeBound.degree_nine_crossing_budget
#print axioms Erdos128Order26EdgeBound.many_degree_eight_profile
