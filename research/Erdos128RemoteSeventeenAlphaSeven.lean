import Mathlib.Tactic

namespace Erdos128RemoteSeventeenAlphaSeven

theorem crossing_range (x y : ℕ) (hEdges : x + y = 36) (hTen : 7 ≤ y)
    (hFourSets : 2520 ≤ 84 * x + 28 * y) :
    27 ≤ x ∧ x ≤ 29 := by
  omega

theorem individual_crossing (a b x y : ℕ) (hEdges : x + y = 36) (hx : x ≤ 29)
    (hDegree : a + b ≤ 5) (hFourSets : 144 ≤ 8 * a + 3 * b + 4 * x + y) :
    2 ≤ a ∧ (x = 27 → 3 ≤ a) := by
  omega

theorem two_low_adjacent (x y bu bv e : ℕ) (hEdges : x + y = 36) (hx : x ≤ 29)
    (hu : bu ≤ 3) (hv : bv ≤ 3)
    (hFourSets : 336 ≤ 84 + 6 * (bu + bv) + 15 * e + 7 * x + y) :
    1 ≤ e := by
  omega

theorem ordinary_count (x low ordinary high : ℕ) (hx : x ≤ 29)
    (hSize : low + ordinary + high = 10)
    (hCross : 2 * low + 3 * ordinary + 4 * high ≤ x) :
    1 ≤ low ∧ (low = 1 → ordinary = 9) ∧ (low = 2 → 7 ≤ ordinary) := by
  omega

end Erdos128RemoteSeventeenAlphaSeven

#print axioms Erdos128RemoteSeventeenAlphaSeven.crossing_range
#print axioms Erdos128RemoteSeventeenAlphaSeven.individual_crossing
#print axioms Erdos128RemoteSeventeenAlphaSeven.two_low_adjacent
#print axioms Erdos128RemoteSeventeenAlphaSeven.ordinary_count
