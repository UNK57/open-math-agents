import Mathlib.Tactic

namespace Erdos128Order26IndependentTenCases

abbrev Witness := List ℕ × ℕ × List ℕ

private def slots : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

private def get (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

def counts (a b c d : ℕ) : List ℕ :=
  [a, b, c, 5 - (a + b + c), d, 5 - (a + b + d), 5 - (a + c + d),
    2 * a + b + c + d - 5]

theorem count_reconstruction (a b c d e f g h : ℕ)
    (hTotal : a + b + c + e + d + f + g + h = 10)
    (hFirst : b + e + f + h = 5)
    (hSecond : c + e + g + h = 5)
    (hThird : d + f + g + h = 5) :
    e = 5 - (a + b + c) ∧ f = 5 - (a + b + d) ∧ g = 5 - (a + c + d) ∧
      h = 2 * a + b + c + d - 5 := by omega

private def margin (ns : List ℕ) (b : ℕ) : ℕ :=
  ((slots.filter (fun i => i.testBit b)).map (get ns)).sum

private def distinct (ns : List ℕ) (a b : ℕ) : Bool :=
  slots.any (fun i => get ns i > 0 && i.testBit a == i.testBit b) &&
    slots.any (fun i => get ns i > 0 && i.testBit a != i.testBit b)

def valid (ns : List ℕ) : Bool :=
  ns.sum == 10 && margin ns 0 == 5 && margin ns 1 == 5 && margin ns 2 == 5 &&
    distinct ns 0 1 && distinct ns 0 2 && distinct ns 1 2

private def weight (i : ℕ) : ℕ :=
  (if i.testBit 0 then 3 else 0) + (if i.testBit 1 then 2 else 0) +
    if i.testBit 2 then 1 else 0

def verifies (ns : List ℕ) (w : Witness) : Bool :=
  w.2.1 < 8 && w.2.2.length == 8 && w.2.2.sum == 7 &&
    slots.all (fun i => get w.2.2 i ≤ get ns i) &&
    (slots.map (fun i => get w.2.2 i * weight (i ^^^ w.2.1))).sum ≤ 13

private def certificates : List Witness := [
  ([0, 1, 1, 3], 3, [0, 1, 1, 3, 0, 1, 1, 0]),
  ([0, 1, 1, 4], 3, [0, 1, 1, 3, 1, 0, 0, 1]),
  ([0, 1, 2, 2], 2, [0, 0, 2, 2, 2, 0, 1, 0]),
  ([0, 1, 2, 3], 3, [0, 1, 2, 2, 0, 1, 0, 1]),
  ([0, 1, 3, 1], 2, [0, 1, 3, 1, 1, 0, 1, 0]),
  ([0, 1, 3, 2], 5, [0, 1, 0, 1, 2, 2, 0, 1]),
  ([0, 1, 4, 1], 2, [0, 1, 4, 0, 1, 0, 0, 1]),
  ([0, 2, 1, 2], 1, [0, 2, 0, 2, 2, 1, 0, 0]),
  ([0, 2, 1, 3], 3, [0, 2, 1, 2, 0, 0, 1, 1]),
  ([0, 2, 2, 1], 1, [0, 2, 1, 1, 1, 2, 0, 0]),
  ([0, 2, 2, 2], 5, [0, 2, 0, 1, 2, 1, 0, 1]),
  ([0, 2, 2, 3], 3, [0, 2, 2, 1, 0, 0, 0, 2]),
  ([0, 2, 3, 1], 5, [0, 2, 0, 0, 1, 2, 1, 1]),
  ([0, 2, 3, 2], 5, [0, 2, 0, 0, 2, 1, 0, 2]),
  ([0, 3, 1, 1], 1, [0, 3, 1, 1, 1, 1, 0, 0]),
  ([0, 3, 1, 2], 6, [0, 0, 1, 1, 2, 0, 2, 1]),
  ([0, 3, 2, 1], 6, [0, 0, 2, 0, 1, 1, 2, 1]),
  ([0, 3, 2, 2], 6, [0, 0, 2, 0, 2, 0, 1, 2]),
  ([0, 4, 1, 1], 1, [0, 4, 1, 0, 1, 0, 0, 1]),
  ([1, 0, 0, 3], 3, [1, 0, 0, 4, 0, 1, 1, 0]),
  ([1, 0, 1, 2], 4, [1, 0, 1, 0, 2, 2, 1, 0]),
  ([1, 0, 1, 3], 3, [1, 0, 1, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 1], 2, [1, 0, 2, 2, 1, 0, 1, 0]),
  ([1, 0, 2, 2], 3, [0, 0, 2, 2, 0, 2, 0, 1]),
  ([1, 0, 3, 0], 2, [1, 0, 3, 1, 0, 1, 1, 0]),
  ([1, 0, 3, 1], 2, [1, 0, 3, 1, 1, 0, 0, 1]),
  ([1, 1, 0, 2], 4, [1, 1, 0, 0, 2, 1, 2, 0]),
  ([1, 1, 0, 3], 3, [1, 1, 0, 3, 0, 0, 1, 1]),
  ([1, 1, 1, 1], 1, [1, 1, 0, 2, 1, 2, 0, 0]),
  ([1, 1, 1, 2], 3, [0, 1, 1, 2, 0, 1, 1, 1]),
  ([1, 1, 1, 3], 3, [1, 1, 1, 2, 0, 0, 0, 2]),
  ([1, 1, 2, 0], 2, [1, 1, 2, 1, 0, 0, 2, 0]),
  ([1, 1, 2, 1], 2, [1, 0, 2, 1, 1, 0, 1, 1]),
  ([1, 1, 2, 2], 0, [1, 1, 2, 0, 2, 1, 0, 0]),
  ([1, 1, 3, 0], 2, [1, 1, 3, 0, 0, 0, 1, 1]),
  ([1, 1, 3, 1], 5, [1, 1, 0, 0, 1, 2, 0, 2]),
  ([1, 2, 0, 1], 1, [1, 2, 0, 2, 1, 1, 0, 0]),
  ([1, 2, 0, 2], 3, [0, 2, 0, 2, 0, 0, 2, 1]),
  ([1, 2, 1, 0], 1, [1, 2, 1, 1, 0, 2, 0, 0]),
  ([1, 2, 1, 1], 1, [1, 2, 0, 1, 1, 1, 0, 1]),
  ([1, 2, 1, 2], 0, [1, 2, 1, 0, 2, 0, 1, 0]),
  ([1, 2, 2, 0], 1, [1, 2, 1, 0, 0, 2, 0, 1]),
  ([1, 2, 2, 1], 5, [1, 2, 0, 0, 1, 1, 0, 2]),
  ([1, 2, 2, 2], 0, [1, 2, 2, 0, 2, 0, 0, 0]),
  ([1, 3, 0, 0], 1, [1, 3, 0, 1, 0, 1, 1, 0]),
  ([1, 3, 0, 1], 1, [1, 3, 0, 1, 1, 0, 0, 1]),
  ([1, 3, 1, 0], 1, [1, 3, 1, 0, 0, 1, 0, 1]),
  ([1, 3, 1, 1], 6, [1, 0, 1, 0, 1, 0, 2, 2]),
  ([2, 0, 0, 1], 4, [2, 0, 0, 0, 1, 2, 2, 0]),
  ([2, 0, 0, 2], 4, [2, 0, 0, 0, 2, 1, 1, 1]),
  ([2, 0, 1, 0], 2, [2, 0, 1, 2, 0, 0, 2, 0]),
  ([2, 0, 1, 1], 4, [2, 0, 1, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 2], 0, [2, 0, 1, 1, 2, 1, 0, 0]),
  ([2, 0, 2, 0], 2, [2, 0, 2, 1, 0, 0, 1, 1]),
  ([2, 0, 2, 1], 0, [2, 0, 2, 0, 1, 2, 0, 0]),
  ([2, 1, 0, 0], 1, [2, 1, 0, 2, 0, 2, 0, 0]),
  ([2, 1, 0, 1], 4, [2, 1, 0, 0, 1, 1, 2, 0]),
  ([2, 1, 0, 2], 0, [2, 1, 0, 1, 2, 0, 1, 0]),
  ([2, 1, 1, 0], 1, [2, 1, 0, 1, 0, 2, 0, 1]),
  ([2, 1, 1, 1], 0, [2, 1, 1, 0, 1, 1, 1, 0]),
  ([2, 1, 1, 2], 0, [2, 1, 1, 1, 2, 0, 0, 0]),
  ([2, 1, 2, 0], 2, [2, 0, 2, 0, 0, 0, 1, 2]),
  ([2, 1, 2, 1], 0, [2, 1, 2, 0, 1, 1, 0, 0]),
  ([2, 2, 0, 0], 1, [2, 2, 0, 1, 0, 1, 0, 1]),
  ([2, 2, 0, 1], 0, [2, 2, 0, 0, 1, 0, 2, 0]),
  ([2, 2, 1, 0], 1, [2, 2, 0, 0, 0, 1, 0, 2]),
  ([2, 2, 1, 1], 0, [2, 2, 1, 0, 1, 0, 1, 0]),
  ([3, 0, 0, 0], 7, [0, 0, 0, 2, 0, 2, 2, 1]),
  ([3, 0, 0, 1], 7, [0, 0, 0, 2, 1, 1, 1, 2]),
  ([3, 0, 1, 0], 7, [0, 0, 1, 1, 0, 2, 1, 2]),
  ([3, 0, 1, 1], 0, [3, 0, 1, 1, 1, 1, 0, 0]),
  ([3, 1, 0, 0], 7, [0, 1, 0, 1, 0, 1, 2, 2]),
  ([3, 1, 0, 1], 0, [3, 1, 0, 1, 1, 0, 1, 0]),
  ([3, 1, 1, 0], 0, [3, 1, 1, 0, 0, 1, 1, 0]),
  ([3, 1, 1, 1], 0, [3, 1, 1, 0, 1, 0, 0, 1]),
  ([4, 0, 0, 0], 0, [4, 0, 0, 1, 0, 1, 1, 0])
]

private def lookup (a b c d : Fin 6) : Option Witness :=
  certificates.find? (fun w => w.1 == [a.val, b.val, c.val, d.val])

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem all_profiles :
    ∀ a b c d : Fin 6, valid (counts a.val b.val c.val d.val) = true →
      ((lookup a b c d).map (verifies (counts a.val b.val c.val d.val))).getD false = true := by
  decide +kernel

theorem verified_profile (a b c d : Fin 6)
    (hValid : valid (counts a.val b.val c.val d.val) = true) :
    ∃ w, verifies (counts a.val b.val c.val d.val) w = true := by
  have h := all_profiles a b c d hValid
  cases hLookup : lookup a b c d with
  | none => simp [hLookup] at h
  | some w => exact ⟨w, by simpa [hLookup] using h⟩

end Erdos128Order26IndependentTenCases

#print axioms Erdos128Order26IndependentTenCases.count_reconstruction
#print axioms Erdos128Order26IndependentTenCases.verified_profile
