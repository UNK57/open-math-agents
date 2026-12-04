import Mathlib.Tactic

namespace Erdos128Order24ThreeColours

theorem min_crossing_degree {d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (h23 : d2 ≤ d3) (h34 : d3 ≤ d4)
    (h45 : d4 ≤ d5) (h56 : d5 ≤ d6) (h67 : d6 ≤ d7) (h78 : d7 ≤ d8)
    (hFirstFour : 12 ≤ d1 + d2 + d3 + d4)
    (hAll : d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 ≤ 27) :
    3 ≤ d1 := by
  omega

theorem ordinary_vertex_budget {r s t : ℕ}
    (hrs : r ≤ s) (hrt : r ≤ t) (hTotal : r + s + t ≤ 5) :
    r ≤ 1 ∧ (r = 0 → 3 ≤ 8 - (s + t)) ∧ (r = 1 → 4 ≤ 8 - (s + t)) := by
  omega

theorem common_neighbor_budget {pairs : ℕ}
    (hCount : 24 ≤ pairs + 16) : 6 < pairs := by
  omega

theorem low_degree_completion_budget (d : ℕ) (hd : d ≤ 5) :
    110 * (25 - 3 * d) < 12 * ((16 - d) * (15 - d)) := by
  interval_cases d <;> decide

theorem four_vertices_two_marked_budget {a12 a13 a14 a23 a24 a34 : ℕ}
    (h12 : a12 ≤ 1) (h13 : a13 ≤ 1) (h14 : a14 ≤ 1)
    (h23 : a23 ≤ 1) (h24 : a24 ≤ 1) (h34 : a34 ≤ 2) :
    a12 + a13 + a14 + a23 + a24 + a34 ≤ 7 := by
  omega

theorem sparse_half_budget {r inside added common : ℕ}
    (hInside : inside ≤ 6 + r) (hAdded : added + common ≤ 6)
    (hCommon : r + 1 ≤ common) : inside + added ≤ 11 := by
  omega

end Erdos128Order24ThreeColours

#print axioms Erdos128Order24ThreeColours.min_crossing_degree
#print axioms Erdos128Order24ThreeColours.ordinary_vertex_budget
#print axioms Erdos128Order24ThreeColours.common_neighbor_budget
#print axioms Erdos128Order24ThreeColours.low_degree_completion_budget
#print axioms Erdos128Order24ThreeColours.four_vertices_two_marked_budget
#print axioms Erdos128Order24ThreeColours.sparse_half_budget
