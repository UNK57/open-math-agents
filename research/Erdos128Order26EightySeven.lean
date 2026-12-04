import Mathlib.Tactic

namespace Erdos128Order26EightySeven

theorem thirteen_vertex_degree_caps :
    5 + 12 * 2 < (40 : ℕ) ∧
    4 + 4 * 3 + 8 * 2 < (40 : ℕ) ∧
    13 * 3 < (40 : ℕ) := by decide

theorem fourteen_vertex_degree_counts (h n3 n5 : ℕ)
    (hHigh : h ≤ 5) (hSum : 50 ≤ 5 * h + 3 * (14 - h))
    (hFives : 50 ≤ 5 * n5 + 4 * (h - n5) + 3 * (14 - h))
    (hThrees : 50 ≤ 5 * h + 3 * n3 + 2 * (14 - h - n3))
    (hCountFive : n5 ≤ h) (hCountThree : n3 + h ≤ 14) :
    3 ≤ n5 ∧ 7 ≤ n3 := by
  omega

theorem remote_eighteen_profile (n0 n1 n2 n3 n4 n5 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 = 18)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 = 78)
    (hLocal : 39 * n0 + 35 * n1 + 34 * n2 + 35 * n3 + 37 * n4 + 42 * n5 ≤ 702) :
    n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 ≤ 2 ∧ n5 = 6 + n3 := by
  have hIdentity :
      39 * n0 + 35 * n1 + 34 * n2 + 35 * n3 + 37 * n4 + 42 * n5 =
      6 * (n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5) +
      12 * (n0 + n1 + n2 + n3 + n4 + n5) +
      (27 * n0 + 17 * n1 + 10 * n2 + 5 * n3 + n4) := by ring
  rw [hIdentity, hSize, hDegrees] at hLocal
  clear hIdentity
  omega

theorem tight_vertex_common_neighbors (a low common : ℕ) (hSmall : a ≤ 2)
    (hLower : 2 * (3 + a) ≤ common + 2 * low)
    (hUpper : common + 4 * low ≤ 5 + 3 * a) :
    1 ≤ a ∧ low = 0 ∧ (a = 1 → common = 8) := by omega

theorem remote_eighteen_slack (a slack : ℕ)
    (hCount : slack + 5 * (6 + a) = 2 * (18 - a) + a + 3 * a)
    (hSmall : a ≤ 2) : slack + 3 * a = 6 := by omega

theorem propagate_nineteen (edges : ℕ) (hDeletions : 19 * 40 ≤ 17 * edges) :
    45 ≤ edges := by omega

theorem order26_edge_floor (m n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 : ℕ)
    (hSize : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 = 26)
    (hDegrees : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
      7 * n7 + 8 * n8 + 9 * n9 + 10 * n10 = 2 * m)
    (hLocal : 86 * n0 + 80 * n1 + 76 * n2 + 74 * n3 + 75 * n4 + 75 * n5 + 81 * n6 +
      89 * n7 + 98 * n8 + 111 * n9 + 125 * n10 ≤ 26 * m) :
    86 ≤ m ∧ (m = 86 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 ≤ 1) := by
  have hIdentity :
      86 * n0 + 80 * n1 + 76 * n2 + 74 * n3 + 75 * n4 + 75 * n5 + 81 * n6 +
        89 * n7 + 98 * n8 + 111 * n9 + 125 * n10 =
      8 * (n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 +
        7 * n7 + 8 * n8 + 9 * n9 + 10 * n10) +
      33 * (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) +
      (53 * n0 + 39 * n1 + 27 * n2 + 17 * n3 + 10 * n4 + 2 * n5 + n8 +
        6 * n9 + 12 * n10) := by ring
  rw [hIdentity, hSize, hDegrees] at hLocal
  clear hIdentity hSize hDegrees
  omega

theorem five_neighbors_cannot_be_tight (degreeSum : ℕ) (hCap : degreeSum ≤ 5 * 7) :
    degreeSum + 50 < 86 := by omega

theorem order26_eighty_six_counts (n6 n7 cross lowEdges : ℕ)
    (hSize : n6 + n7 = 26) (hDegreeSum : 6 * n6 + 7 * n7 = 172)
    (hHighCross : 3 * n7 ≤ cross) (hLowDegree : 6 * n6 = 2 * lowEdges + cross)
    (hLowNeighbors : n6 ≤ 2 * lowEdges) :
    n6 = 10 ∧ n7 = 16 ∧
      ((cross = 50 ∧ lowEdges = 5) ∨ (cross = 48 ∧ lowEdges = 6)) := by omega

theorem remove_largest_excess (a b c d largest : ℕ)
    (ha : a ≤ largest) (hb : b ≤ largest) (hc : c ≤ largest) (hd : d ≤ largest)
    (hBudget : a + b + c + d + largest ≤ 2) :
    4 + 4 * 2 + (a + b + c + d) ≤ 13 := by omega

end Erdos128Order26EightySeven

#print axioms Erdos128Order26EightySeven.thirteen_vertex_degree_caps
#print axioms Erdos128Order26EightySeven.fourteen_vertex_degree_counts
#print axioms Erdos128Order26EightySeven.remote_eighteen_profile
#print axioms Erdos128Order26EightySeven.tight_vertex_common_neighbors
#print axioms Erdos128Order26EightySeven.remote_eighteen_slack
#print axioms Erdos128Order26EightySeven.propagate_nineteen
#print axioms Erdos128Order26EightySeven.order26_edge_floor
#print axioms Erdos128Order26EightySeven.five_neighbors_cannot_be_tight
#print axioms Erdos128Order26EightySeven.order26_eighty_six_counts
#print axioms Erdos128Order26EightySeven.remove_largest_excess
