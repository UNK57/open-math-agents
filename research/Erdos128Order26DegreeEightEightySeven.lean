import Mathlib.Tactic

namespace Erdos128Order26DegreeEightEightySeven

theorem basic_counts (ones twos threes x cap : ℕ)
    (hFew : ones + twos ≤ 7) (hCross : x ≤ 45)
    (hDeficit : 51 ≤ x + 2 * ones + twos)
    (hThrees : 68 ≤ threes + x + 3 * ones + 2 * twos) (hCap : cap + x = 49) :
    (ones = 0 → (twos = 6 ∧ cap = 4 ∧ 11 ≤ threes) ∨
      (twos = 7 ∧ cap ≤ 5 ∧ 9 ≤ threes)) ∧
    (ones = 1 → 4 ≤ twos ∧ twos ≤ 6) ∧
    (ones = 2 → 2 ≤ twos ∧ twos ≤ 5) ∧
    (ones = 3 → (twos = 0 → cap = 4 ∧ 14 ≤ threes) ∧
      (twos = 1 → cap ≤ 5 ∧ 12 ≤ threes)) := by omega

theorem six_twos_path_budget (threes x cap cross : ℕ)
    (hCross : 43 ≤ x) (hThrees : 53 ≤ threes + x) (hCap : cap + x = 49)
    (hDemand : threes ≤ cross) (hCapacity : cross + 11 ≤ 3 * cap) : False := by omega

theorem two_ones_two_twos_budget (edges : ℕ) (hEdges : edges ≤ 4) :
    16 < 13 * (5 - edges) + 2 * edges := by omega

theorem exceptional_two_budget (twos x cap t common : ℕ)
    (hRange : 3 ≤ twos ∧ twos ≤ 5) (hCross : 47 ≤ x + twos)
    (hThrees : 62 ≤ t + x + 2 * twos) (hCap : cap + x = 49)
    (hCommon : common + 1 = twos) : 2 * (cap - common) < t := by omega

theorem no_exception_budget (twos x cap t missed : ℕ)
    (hRange : 3 ≤ twos ∧ twos ≤ 5) (hCross : 47 ≤ x + twos) (hX : x ≤ 45)
    (hThrees : 62 ≤ t + x + 2 * twos) (hCap : cap + x = 49)
    (hFit : twos ≤ cap) (hMiss : t ≤ missed + 2 * (cap - twos))
    (hTight : twos = 5 → x = 42 → t ≤ missed + 2) :
    twos * (cap - 2) < (twos - 1) * missed := by
  obtain ⟨hMin, hMax⟩ := hRange
  interval_cases twos <;> omega

theorem adjacent_ones_budget (twos x cap t missed : ℕ)
    (hCross : 47 ≤ x + twos)
    (hThrees : 62 ≤ t + x + 2 * twos) (hCap : cap + x = 49)
    (hMiss : t + 2 + twos ≤ missed + 2 * cap) :
    (twos = 3 → cap - 2 < missed) ∧ (twos = 4 → 0 < missed) := by omega

theorem small_case_budgets :
    6 * 4 - 2 * 6 < (2 * 11 : ℕ) ∧ 7 * 5 - 2 * 10 < (2 * 9 : ℕ) ∧
    3 * 5 - 3 - 5 < (3 * 3 : ℕ) ∧ 2 * 4 - 2 - 2 < (5 * 2 : ℕ) ∧
    (4 - 3) + (3 * 4 - 3 - 2) < (12 : ℕ) ∧ 4 * 5 < (12 * 2 : ℕ) := by decide

end Erdos128Order26DegreeEightEightySeven

#print axioms Erdos128Order26DegreeEightEightySeven.basic_counts
#print axioms Erdos128Order26DegreeEightEightySeven.six_twos_path_budget
#print axioms Erdos128Order26DegreeEightEightySeven.two_ones_two_twos_budget
#print axioms Erdos128Order26DegreeEightEightySeven.exceptional_two_budget
#print axioms Erdos128Order26DegreeEightEightySeven.no_exception_budget
#print axioms Erdos128Order26DegreeEightEightySeven.adjacent_ones_budget
#print axioms Erdos128Order26DegreeEightEightySeven.small_case_budgets
