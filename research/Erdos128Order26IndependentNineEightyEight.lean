import Mathlib.Tactic

namespace Erdos128Order26IndependentNineEightyEight

theorem first_three_profiles (x y : ℕ) (hOutside : 27 ≤ y)
    (hCross : 62 ≤ x) : 89 ≤ x + y := by omega

theorem one_two_profile (t x y high : ℕ) (hEdges : x + y ≤ 88)
    (hOutside : 27 ≤ y) (hCross : 66 ≤ x + t) (hThrees : t ≤ 5)
    (hHigh : t + high = 16) : t = 5 ∧ x = 61 ∧ y = 27 ∧ high = 11 := by omega

theorem nonadjacent_twos_profile (t x y high : ℕ) (hEdges : x + y ≤ 88)
    (hOutside : 27 ≤ y) (hCross : 64 ≤ x + t) (hThrees : t ≤ 3)
    (hHigh : t + high = 15) : t = 3 ∧ x = 61 ∧ y = 27 ∧ high = 12 := by omega

theorem adjacent_twos_profile (t x y high extra : ℕ) (hEdges : x + y ≤ 88)
    (hOutside : 27 ≤ y) (hCross : 64 + extra ≤ x + t)
    (hCapacity : 2 * (t - 2) ≤ t) (hHigh : t + high = 15) :
    3 ≤ t ∧ t ≤ 4 ∧ y ≤ 28 ∧ 10 + extra ≤ high := by omega

theorem one_two_incidence_contradiction (cross : ℕ)
    (hDemand : 2 * 11 ≤ cross) (hCapacity : cross + 3 * 3 ≤ 3 * 4) : False := by omega

theorem nonadjacent_twos_incidence_contradiction (missed cross : ℕ)
    (hMissed : 10 ≤ missed) (hDemand : 3 * missed ≤ cross)
    (hCapacity : cross + 3 * 2 ≤ 3 * 4) : False := by omega

theorem adjacent_twos_incidence_contradiction (t cross : ℕ)
    (hThrees : 3 ≤ t) (hDemand : 10 ≤ cross)
    (hCapacity : cross + 2 + t ≤ 2 * 5) : False := by omega

end Erdos128Order26IndependentNineEightyEight

#print axioms Erdos128Order26IndependentNineEightyEight.first_three_profiles
#print axioms Erdos128Order26IndependentNineEightyEight.one_two_profile
#print axioms Erdos128Order26IndependentNineEightyEight.nonadjacent_twos_profile
#print axioms Erdos128Order26IndependentNineEightyEight.adjacent_twos_profile
#print axioms Erdos128Order26IndependentNineEightyEight.one_two_incidence_contradiction
#print axioms Erdos128Order26IndependentNineEightyEight.nonadjacent_twos_incidence_contradiction
#print axioms Erdos128Order26IndependentNineEightyEight.adjacent_twos_incidence_contradiction
