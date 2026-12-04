import Mathlib.Tactic

namespace Erdos128TwoComplementaryBlocks

/-- In the first completion, choose the vertices with zero incidences
before the vertices with exactly one incidence. -/
theorem single_incidence_budget (k a overlap edges : ℕ)
    (ha : 36 * k ≤ 25 * a) (hOverlap : a ≤ 4 * overlap)
    (hEdges : 2 * edges ≤ k * (k - overlap)) :
    50 * edges ≤ (4 * k) ^ 2 := by
  have h : 25 * (k - overlap) ≤ 16 * k := by omega
  calc
    50 * edges = 25 * (2 * edges) := by ring
    _ ≤ 25 * (k * (k - overlap)) := Nat.mul_le_mul_left 25 hEdges
    _ = (25 * (k - overlap)) * k := by ring
    _ ≤ (16 * k) * k := Nat.mul_le_mul_right k h
    _ = (4 * k) ^ 2 := by ring

/-- When some doubly incident vertices are needed, the overlap cancels
from the crossing-edge total. -/
theorem double_incidence_budget (k a edges : ℕ) (ha : 36 * k ≤ 25 * a)
    (hEdges : 2 * edges ≤ k * (2 * k - a)) :
    50 * edges ≤ (4 * k) ^ 2 := by
  have h : 25 * (2 * k - a) ≤ 16 * k := by omega
  calc
    50 * edges = 25 * (2 * edges) := by ring
    _ ≤ 25 * (k * (2 * k - a)) := Nat.mul_le_mul_left 25 hEdges
    _ = (25 * (2 * k - a)) * k := by ring
    _ ≤ (16 * k) * k := Nat.mul_le_mul_right k h
    _ = (4 * k) ^ 2 := by ring

end Erdos128TwoComplementaryBlocks

#print axioms Erdos128TwoComplementaryBlocks.single_incidence_budget
#print axioms Erdos128TwoComplementaryBlocks.double_incidence_budget
