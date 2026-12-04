import OMAReductions.R_arxiv_2012_06160_R1

/-!
The degree-three classification in Lemma 4.1 of the source paper uses
the elliptic curve 50.a3. The degree-five classification in Lemma 4.2
uses the genus-two quotient, descent and a Mordell–Weil sieve.
The proof uses a monic polynomial to normalize every nontrivial point.
The remaining hypotheses are stated on the published affine models.

Source: https://arxiv.org/abs/2012.06160
Credit: @UNK57
-/

open Finset Polynomial OMA.S_arxiv_2012_06160

namespace OMA.R_arxiv_2012_06160_R1_H1_R1

/-- In the complete homogeneous equation, the third coordinate satisfies a
monic integer polynomial once the other two coordinates are integers. -/
private theorem integral_third_coordinate (d : ℕ) (a b : ℤ) (z : ℚ)
    (hzero : monomialSum d (a : ℚ) (b : ℚ) z = 0) : ∃ c : ℤ, (c : ℚ) = z := by
  let p : Polynomial ℤ :=
    ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1 - i),
      C (a ^ i * b ^ j) * X ^ (d - i - j)
  have hCoeff (n : ℕ) :
      p.coeff n = ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1 - i),
        if d - i - j = n then a ^ i * b ^ j else 0 := by
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, eq_comm]
  have hBound : p.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hCoeff]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega)]
  have hTop : p.coeff d = 1 := by
    rw [hCoeff, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp
      · intro j hj hne
        have hj' := mem_range.mp hj
        rw [if_neg (by omega)]
    · intro i hi hne
      have hi' := mem_range.mp hi
      apply sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
  have hMonic : p.Monic := ((isMonicOfDegree_iff p d).mpr ⟨hBound, hTop⟩).monic
  have hp : IsIntegral ℤ z := by
    refine ⟨p, hMonic, ?_⟩
    change (aeval z) p = 0
    have hcast (m : ℤ) : (algebraMap ℤ ℚ) m = (m : ℚ) := rfl
    simpa only [p, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      hcast, Int.cast_pow, Int.cast_mul, monomialSum] using hzero
  exact (IsIntegrallyClosed.isIntegral_iff.mp hp)

/-- Simultaneous scaling changes each summand by the same factor. -/
private theorem homogeneous (d : ℕ) (r x y z : ℚ) :
    monomialSum d (r * x) (r * y) (r * z) = r ^ d * monomialSum d x y z := by
  simp only [monomialSum, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hdegree : i + j + (d - i - j) = d := by omega
  simp only [mul_pow]
  calc
    _ = (r ^ i * r ^ j * r ^ (d - i - j)) * (x ^ i * y ^ j * z ^ (d - i - j)) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, hdegree]

/-- Reordering the first two exponents preserves the finite simplex. -/
private theorem swap_first_two (d : ℕ) (x y z : ℚ) :
    monomialSum d x y z = monomialSum d y x z := by
  simp only [monomialSum, sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [mem_sigma, mem_range] at hp ⊢
    omega
  · intro p _
    cases p
    rfl
  · intro p _
    cases p
    rfl
  · intro p _
    have h : d - p.1 - p.2 = d - p.2 - p.1 := by omega
    simp only [h, mul_comm (x ^ p.1) (y ^ p.2)]

/-- Reflect the inner range to exchange its two complementary exponents. -/
private theorem swap_last_two (d : ℕ) (x y z : ℚ) :
    monomialSum d x y z = monomialSum d x z y := by
  simp only [monomialSum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [← sum_range_reflect (fun j => x ^ i * z ^ j * y ^ (d - i - j))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hs : d + 1 - i - 1 - j = d - i - j := by omega
  have ht : d - i - (d - i - j) = j := by omega
  rw [hs, ht]
  ring

/-- If the two positive coordinates are ordered, the negative coordinate
of a point with three nonzero coordinates has larger absolute value. -/
private theorem negative_magnitude_of_root {d : ℕ} {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hzero : monomialSum d a b (-c) = 0) : a < c := by
  by_contra! hca
  have hRow (k : ℕ) : 0 ≤ ∑ j ∈ range (k + 1), a ^ j * (-c) ^ (k - j) := by
    have e := geom_sum₂_mul a (-c) (k + 1)
    have hEq : (∑ j ∈ range (k + 1), a ^ j * (-c) ^ (k - j)) * (a + c) =
        a ^ (k + 1) - (-c) ^ (k + 1) := by simpa [sub_neg_eq_add] using e
    have hn : 0 ≤ a ^ (k + 1) - (-c) ^ (k + 1) := by
      apply sub_nonneg.mpr
      have h := pow_le_pow_left₀ hc.le hca (k + 1)
      calc
        (-c) ^ (k + 1) ≤ |(-c) ^ (k + 1)| := le_abs_self _
        _ = c ^ (k + 1) := by rw [abs_pow, abs_neg, abs_of_pos hc]
        _ ≤ a ^ (k + 1) := h
    exact nonneg_of_mul_nonneg_left (by rw [hEq]; exact hn) (by positivity)
  have hPos : 0 < monomialSum d b a (-c) := by
    unfold monomialSum
    apply sum_pos'
    · intro i hi
      have h : d + 1 - i = d - i + 1 := by
        have hi' := mem_range.mp hi
        omega
      simp only [h, mul_assoc, ← mul_sum]
      apply mul_nonneg (pow_nonneg hb.le _)
      simpa only [mul_assoc, Nat.sub_sub] using hRow (d - i)
    · refine ⟨d, mem_range.mpr (by omega), ?_⟩
      simp [pow_pos hb]
  rw [swap_first_two, hzero] at hPos
  exact (lt_irrefl _) hPos

/-- Scale a rational zero with two positive coordinates so that those two
coordinates are the reduced numerator and denominator of their ratio. -/
private theorem positive_pair_integral (d : ℕ) {x y z : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hzero : monomialSum d x y z = 0) :
    ∃ a b c : ℤ, IsCoprime a b ∧ 0 < a ∧ 0 < b ∧
      (a : ℚ) / b = x / y ∧
      (c : ℚ) = ((b : ℚ) / y) * z ∧ monomialSum d a b c = 0 := by
  let q := x / y
  let a := q.num
  let b : ℤ := q.den
  have hb : 0 < b := by
    change (0 : ℤ) < (q.den : ℤ)
    exact_mod_cast q.pos
  have hratio : (a : ℚ) / b = q := by
    simpa [a, b] using Rat.num_div_den q
  have ha : 0 < a := by
    have hh : 0 < (a : ℚ) / b := hratio.symm ▸ div_pos hx hy
    have ha' := (div_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge (by exact_mod_cast hb.le)) h.2)
    exact_mod_cast ha'.1
  have hcop : IsCoprime a b := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [a, b] using q.reduced
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hleft : ((b : ℚ) / y) * x = (a : ℚ) := by
    change (a : ℚ) / b = x / y at hratio
    field_simp [hy.ne', hb'] at hratio ⊢
    linarith
  have hright : ((b : ℚ) / y) * y = (b : ℚ) := by field_simp [hy.ne']
  have hz : monomialSum d a b (((b : ℚ) / y) * z) = 0 := by
    calc
      _ = monomialSum d (((b : ℚ) / y) * x) (((b : ℚ) / y) * y) (((b : ℚ) / y) * z) := by
        rw [hleft, hright]
      _ = 0 := by rw [homogeneous, hzero, mul_zero]
  obtain ⟨c, hc⟩ := integral_third_coordinate d a b _ hz
  exact ⟨a, b, c, hcop, ha, hb, hratio, hc, hc.symm ▸ hz⟩

/-- On a coordinate line the only roots are the antipodal ones. -/
private theorem zero_first_eq_neg {d : ℕ} {y z : ℚ} (hzero : monomialSum d 0 y z = 0) : y + z = 0 := by
  have hsum : ∑ j ∈ range (d + 1), y ^ j * z ^ (d - j) = 0 := by
    unfold monomialSum at hzero
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at hzero
    · simpa using hzero
    · intro i _ hi
      simp [zero_pow hi]
  have hGeom := geom_sum₂_mul y z (d+1)
  rw [Nat.add_sub_cancel, hsum, zero_mul] at hGeom
  have hp := sub_eq_zero.mp hGeom.symm
  rcases (pow_eq_pow_iff_of_ne_zero (Nat.succ_ne_zero d)).mp hp with hEq | hNeg
  · subst z
    have hConstant : (∑ j ∈ range (d + 1), y ^ j * y ^ (d - j)) =
        (d + 1 : ℚ) * y ^ d := by
      trans ∑ _j ∈ range (d + 1), y ^ d
      · apply sum_congr rfl
        intro j hj
        rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hj; omega)]
      · simp
    rw [hConstant] at hsum
    have hy : y = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hsum).resolve_left (by positivity))
    simp [hy]
  · rw [hNeg.1, neg_add_cancel]

private theorem equal_pair_succ (d : ℕ) (z : ℚ) :
    monomialSum (d + 1) 1 1 z = z * monomialSum d 1 1 z + ((d : ℚ) + 2) := by
  simp only [monomialSum, one_pow, one_mul]
  rw [sum_range_succ, mul_sum]
  have hRow (i : ℕ) (hi : i ∈ range (d + 1)) :
      (∑ j ∈ range (d + 1 + 1 - i), z ^ (d + 1 - i - j)) =
        z * (∑ j ∈ range (d + 1 - i), z ^ (d - i - j)) + 1 := by
    have hi' := mem_range.mp hi
    have hs : d + 1 + 1 - i = d + 1 - i + 1 := by omega
    rw [hs, sum_range_succ, show d + 1 - i - (d + 1 - i) = 0 by omega, pow_zero, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [← pow_succ', show d + 1 - i - j = d - i - j + 1 by omega]
  have hRows :
      (∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1 + 1 - i), z ^ (d + 1 - i - j)) =
        (∑ i ∈ range (d + 1), z * (∑ j ∈ range (d + 1 - i), z ^ (d - i - j))) +
          ((d : ℚ) + 1) := by
    calc
      _ = ∑ i ∈ range (d + 1), (z * (∑ j ∈ range (d + 1 - i), z ^ (d - i - j)) + 1) :=
        sum_congr rfl hRow
      _ = _ := by simp [sum_add_distrib]
  rw [hRows]
  simp
  ring

private theorem equal_pair_identity (d : ℕ) (z : ℚ) :
    (1 - z) ^ 2 * monomialSum d 1 1 z = z ^ (d + 2) - ((d : ℚ) + 2) * z + (d + 1 : ℚ) := by
  induction d with
  | zero => simp [monomialSum]; ring
  | succ d ih =>
    rw [equal_pair_succ]
    push_cast
    rw [pow_succ']
    linear_combination z * ih

/-- In the equal-positive case, primitive positive coordinates would
both be one, and the remaining integral coordinate cannot be at most -2. -/
private theorem equal_one_negative_ne_zero {d : ℕ} (hd : 3 ≤ d) (hOdd : Odd d)
    {c : ℚ} (hc : 2 ≤ c) : monomialSum d 1 1 (-c) ≠ 0 := by
  intro hzero
  have he := equal_pair_identity d (-c)
  have hp : Odd (d + 2) := by obtain ⟨k, hk⟩ := hOdd; exact ⟨k + 1, by omega⟩
  rw [hzero, mul_zero, hp.neg_pow] at he
  have hg (n : ℕ) (hn : 5 ≤ n) : (n : ℚ) * c + n - 1 < c ^ n := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) hc 4
      norm_num at h ⊢
      calc
        _ < c ^ 4 * c := by nlinarith
        _ = _ := by ring
    | succ n hn ih =>
      have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
      have hc' : 0 < c := by linarith
      have hh := mul_lt_mul_of_pos_right ih hc'
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ c ^ n)
      simp only [Nat.cast_succ, pow_succ]
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (n : ℚ) - 1 by linarith) (show 0 ≤ c - 2 by linarith)]
  have h := hg (d + 2) (by omega)
  push_cast at h
  linarith

private theorem all_positive (d : ℕ) {x y z : ℚ} (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 < monomialSum d x y z := by
  unfold monomialSum
  apply sum_pos'
  · intro i _
    apply sum_nonneg
    intro j _
    positivity
  · refine ⟨d, mem_range.mpr (by omega), ?_⟩
    simp [pow_pos hx]

private theorem rotate (d : ℕ) (x y z : ℚ) :
    monomialSum d x y z = monomialSum d y z x :=
  (swap_first_two d x y z).trans (swap_last_two d y x z)

private theorem normalize_ordered {d : ℕ} (hd : 3 ≤ d) (hOdd : Odd d)
    {x y z : ℚ} (hy : 0 < y) (hyx : y ≤ x) (hz : z < 0)
    (hzero : monomialSum d x y z = 0) :
    ∃ a b c : ℤ, IsCoprime a b ∧ 0 < b ∧ b < a ∧ a < c ∧
      monomialSum d (a : ℚ) (b : ℚ) (-(c : ℚ)) = 0 := by
  obtain ⟨a, b, t, hcop, ha, hb, hratio, ht, hzero'⟩ :=
    positive_pair_integral d (lt_of_lt_of_le hy hyx) hy hzero
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have htreal : (t : ℚ) < 0 := by rw [ht]; exact mul_neg_of_pos_of_neg (div_pos hbq hy) hz
  have htneg : t < 0 := by exact_mod_cast htreal
  let c := -t
  have hc : 0 < c := neg_pos.mpr htneg
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have hzeroC : monomialSum d (a : ℚ) (b : ℚ) (-(c : ℚ)) = 0 := by
    simpa [c] using hzero'
  have hcross : (a : ℚ) < c := negative_magnitude_of_root haQ hbq hcq hzeroC
  have hac : a < c := by exact_mod_cast hcross
  have hbaq : (b : ℚ) ≤ a := by
    have h : (1 : ℚ) ≤ (a : ℚ) / b := by
      rw [hratio, le_div_iff₀ hy, one_mul]
      exact hyx
    simpa using (le_div_iff₀ hbq).mp h
  have hba : b ≤ a := by exact_mod_cast hbaq
  refine ⟨a, b, c, hcop, hb, lt_of_le_of_ne hba ?_, hac, hzeroC⟩
  intro hEq
  subst b
  have hu : IsUnit a := isCoprime_self.mp hcop
  have ha1 : a = 1 := (Int.isUnit_iff.mp hu).resolve_right (by omega)
  subst a
  have hc2 : (2 : ℚ) ≤ c := by exact_mod_cast (show (2 : ℤ) ≤ c by omega)
  exact equal_one_negative_ne_zero hd hOdd hc2 (by simpa using hzeroC)

private theorem normalize_two_positive {d : ℕ} (hd : 3 ≤ d) (hOdd : Odd d)
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : z < 0)
    (hzero : monomialSum d x y z = 0) :
    ∃ a b c : ℤ, IsCoprime a b ∧ 0 < b ∧ b < a ∧ a < c ∧
      monomialSum d (a : ℚ) (b : ℚ) (-(c : ℚ)) = 0 := by
  rcases le_total y x with h | h
  · exact normalize_ordered hd hOdd hy h hz hzero
  · exact normalize_ordered hd hOdd hx h hz (by rwa [← swap_first_two])

private theorem normalize {d : ℕ} (hd : 3 ≤ d) (hOdd : Odd d) {x y z : ℚ}
    (hzero : monomialSum d x y z = 0) :
    ((z = 0 ∧ x + y = 0) ∨ (y = 0 ∧ x + z = 0) ∨ (x = 0 ∧ y + z = 0)) ∨
      ∃ a b c : ℤ, IsCoprime a b ∧ 0 < b ∧ b < a ∧ a < c ∧
        monomialSum d (a : ℚ) (b : ℚ) (-(c : ℚ)) = 0 := by
  by_cases hx : x = 0
  · exact Or.inl (Or.inr (Or.inr ⟨hx, zero_first_eq_neg (hx ▸ hzero)⟩))
  by_cases hy : y = 0
  · have h : monomialSum d 0 x z = 0 := by
      calc
        _ = monomialSum d y x z := congrArg (fun t => monomialSum d t x z) hy.symm
        _ = monomialSum d x y z := swap_first_two d y x z
        _ = 0 := hzero
    exact Or.inl (Or.inr (Or.inl ⟨hy, zero_first_eq_neg h⟩))
  by_cases hz : z = 0
  · have h : monomialSum d 0 x y = 0 := by
      calc
        _ = monomialSum d z x y := congrArg (fun t => monomialSum d t x y) hz.symm
        _ = monomialSum d x y z := rotate d z x y
        _ = 0 := hzero
    exact Or.inl (Or.inl ⟨hz, zero_first_eq_neg h⟩)
  have hNeg : monomialSum d (-x) (-y) (-z) = 0 := by
    simpa only [neg_one_mul, hzero, mul_zero] using homogeneous d (-1) x y z
  have hp : ¬ (0 < x ∧ 0 < y ∧ 0 < z) := by
    rintro ⟨hx', hy', hz'⟩
    exact (ne_of_gt (all_positive d hx' hy'.le hz'.le)) hzero
  have hn : ¬ (x < 0 ∧ y < 0 ∧ z < 0) := by
    rintro ⟨hx', hy', hz'⟩
    exact (ne_of_gt (all_positive d (neg_pos.mpr hx') (neg_nonneg.mpr hy'.le)
      (neg_nonneg.mpr hz'.le))) hNeg
  have hs : (0 < x ∧ 0 < y ∧ z < 0) ∨ (0 < y ∧ 0 < z ∧ x < 0) ∨
      (0 < z ∧ 0 < x ∧ y < 0) ∨ (x < 0 ∧ y < 0 ∧ 0 < z) ∨
      (y < 0 ∧ z < 0 ∧ 0 < x) ∨ (z < 0 ∧ x < 0 ∧ 0 < y) := by
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      rcases lt_or_gt_of_ne hy with hy | hy <;>
      rcases lt_or_gt_of_ne hz with hz | hz
    · exact (hn ⟨hx, hy, hz⟩).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz, hx, hy⟩))))
    · exact Or.inr (Or.inl ⟨hy, hz, hx⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hz, hx⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨hz, hx, hy⟩))
    · exact Or.inl ⟨hx, hy, hz⟩
    · exact (hp ⟨hx, hy, hz⟩).elim
  apply Or.inr
  rcases hs with ⟨hx, hy, hz⟩ | ⟨hy, hz, hx⟩ | ⟨hz, hx, hy⟩ |
    ⟨hx, hy, hz⟩ | ⟨hy, hz, hx⟩ | ⟨hz, hx, hy⟩
  · exact normalize_two_positive hd hOdd hx hy hz hzero
  · exact normalize_two_positive hd hOdd hy hz hx (by rw [← rotate d x y z, hzero])
  · exact normalize_two_positive hd hOdd hz hx hy (by rw [rotate d z x y, hzero])
  · exact normalize_two_positive hd hOdd (neg_pos.mpr hx) (neg_pos.mpr hy) (neg_lt_zero.mpr hz) hNeg
  · exact normalize_two_positive hd hOdd (neg_pos.mpr hy) (neg_pos.mpr hz) (neg_lt_zero.mpr hx)
      (by rw [← rotate d (-x) (-y) (-z), hNeg])
  · exact normalize_two_positive hd hOdd (neg_pos.mpr hz) (neg_pos.mpr hx) (neg_lt_zero.mpr hy)
      (by rw [rotate d (-z) (-x) (-y), hNeg])

/-- Every nontrivial point on the degree-three curve yields a rational
point on the minimal model 50.a3 whose first coordinate differs from two.
The excluded fiber contains the two affine torsion points of that model. -/
private theorem nontrivial_point_to_minimal_model {x y z : ℚ}
    (hzero : monomialSum 3 x y z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ u v : ℚ, u ≠ 2 ∧ v ^ 2 + u * v + v = u ^ 3 - u - 2 := by
  let s := x + y + z
  have hCubic : s * (x ^ 2 + y ^ 2 + z ^ 2) + x * y * z = 0 := by
    norm_num [monomialSum, Finset.sum_range_succ] at hzero
    dsimp only [s]
    linear_combination hzero
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, zero_mul, zero_add] at hCubic
    exact mul_ne_zero (mul_ne_zero hx hy) hz hCubic
  let w := 2 * s - x
  have hDisc : w * (y - z) ^ 2 = -x ^ 3 - 4 * x ^ 2 * s + 3 * x * s ^ 2 - 2 * s ^ 3 := by
    dsimp only [w, s] at *
    linear_combination 4 * hCubic
  have hw : w ≠ 0 := by
    intro hw
    have hxs : x = 2 * s := by dsimp only [w] at hw; linarith
    rw [hw, zero_mul, hxs] at hDisc
    have hs3 : s ^ 3 = 0 := by linear_combination hDisc / 20
    exact pow_ne_zero 3 hs hs3
  have hWr : w * (y - z) ^ 2 + 20 * s ^ 3 = w * (w - 5 * s) ^ 2 := by
    dsimp only [w] at *
    linear_combination hDisc
  let t := -20 * s / w
  let k := -20 * (y - z) / w
  have hT : k ^ 2 = t ^ 3 + (5 * t + 20) ^ 2 := by
    dsimp only [t, k]
    field_simp [hw]
    linear_combination hWr
  let u := t / 4 + 2
  let v := k / 8 - (u + 1) / 2
  have hu : u ≠ 2 := by
    intro h
    have ht : t = 0 := by dsimp only [u] at h; linarith
    dsimp only [t] at ht
    exact (div_ne_zero (mul_ne_zero (by norm_num) hs) hw) ht
  refine ⟨u, v, hu, ?_⟩
  dsimp only [u, v]
  linear_combination hT / 64

/-- In the quintic case the trace is nonzero at a point with three nonzero
coordinates. The discriminant of the cubic having the coordinates as roots
then gives an affine hyperelliptic model for the required rational-point test. -/
private theorem nontrivial_point_to_hyperelliptic_model {x y z : ℚ}
    (hzero : monomialSum 5 x y z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ p v : ℚ, p ≤ 1 / 3 ∧
      v ^ 2 = -16 * p ^ 5 - 83 * p ^ 4 + 270 * p ^ 3 - 265 * p ^ 2 + 106 * p - 15 := by
  let s := x + y + z
  let b := x * y + y * z + z * x
  let c := x * y * z
  let D := (x - y) * (y - z) * (z - x)
  have hExpr : s ^ 5 - 4 * s ^ 3 * b + 3 * s * b ^ 2 + 3 * s ^ 2 * c - 2 * b * c = 0 := by
    norm_num [monomialSum, Finset.sum_range_succ] at hzero
    dsimp only [s, b, c]
    linear_combination hzero
  have hSquares : x ^ 2 + y ^ 2 + z ^ 2 = s ^ 2 - 2 * b := by
    dsimp only [s, b]
    ring
  have hs : s ≠ 0 := by
    intro hs
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
    have hbc : b * c = 0 := by
      rw [hs] at hExpr
      linear_combination -hExpr / 2
    have hb : b = 0 := (mul_eq_zero.mp hbc).resolve_right hc
    rw [hs, hb] at hSquares
    nlinarith [sq_pos_of_pos (abs_pos.mpr hx), sq_nonneg y, sq_nonneg z, sq_abs x]
  have hDisc : D ^ 2 = s ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * s ^ 3 * c - 27 * c ^ 2 + 18 * s * b * c := by
    dsimp only [D, s, b, c]
    ring
  let p := b / s ^ 2
  let r := c / s ^ 3
  let w := D / s ^ 3
  have hp : p ≤ 1 / 3 := by
    change b / s ^ 2 ≤ 1 / 3
    rw [div_le_iff₀ (sq_pos_of_ne_zero hs)]
    dsimp only [s, b]
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hr : (3 - 2 * p) * r = -1 + 4 * p - 3 * p ^ 2 := by
    dsimp only [p, r]
    field_simp [hs]
    linear_combination hExpr
  have hw : w ^ 2 = p ^ 2 - 4 * p ^ 3 - 4 * r - 27 * r ^ 2 + 18 * p * r := by
    dsimp only [w, p, r]
    field_simp [hs]
    linear_combination hDisc
  refine ⟨p, (3 - 2 * p) * w, hp, ?_⟩
  calc
    _ = (3 - 2 * p) ^ 2 * (p ^ 2 - 4 * p ^ 3) +
        (-4 + 18 * p) * (3 - 2 * p) * ((3 - 2 * p) * r) -
        27 * ((3 - 2 * p) * r) ^ 2 := by
      rw [mul_pow, hw]
      ring
    _ = _ := by
      rw [hr]
      ring

/-- The real interval [-7, 1/3] contributes no affine points. -/
private theorem parameter_lt_neg_seven {p v : ℚ} (hp : p ≤ 1 / 3)
    (hv : v ^ 2 = -16 * p ^ 5 - 83 * p ^ 4 + 270 * p ^ 3 -
      265 * p ^ 2 + 106 * p - 15) : p < -7 := by
  by_contra! hLower
  rcases le_or_gt 0 p with hpos | hneg
  · let u := 3 * p
    let w := 1 - u
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hw : 0 ≤ w := by dsimp only [w, u]; linarith
    have hCertificate :
        243 * v ^ 2 + 3645 * w ^ 5 + 9639 * u * w ^ 4 +
          9261 * u ^ 2 * w ^ 3 + 3969 * u ^ 3 * w ^ 2 +
          735 * u ^ 4 * w + 49 * u ^ 5 = 0 := by
      dsimp only [u, w]
      linear_combination 243 * hv
    have hStrict : 0 < 3645 * w ^ 5 + 49 * u ^ 5 := by
      rcases eq_or_lt_of_le hu with hZero | hPositive
      · have : w = 1 := by dsimp only [w]; rw [← hZero]; norm_num
        rw [← hZero, this]
        norm_num
      · positivity
    nlinarith [
      sq_nonneg v,
      show 0 ≤ 9639 * u * w ^ 4 by positivity,
      show 0 ≤ 9261 * u ^ 2 * w ^ 3 by positivity,
      show 0 ≤ 3969 * u ^ 3 * w ^ 2 by positivity,
      show 0 ≤ 735 * u ^ 4 * w by positivity]
  · let t := -p
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have ht7 : t ≤ 7 := by dsimp only [t]; linarith
    have hFirst : 16 * t ^ 5 ≤ 112 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right ht7 (pow_nonneg ht 4)]
    have hSecond : 29 * t ^ 4 ≤ 203 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right ht7 (pow_nonneg ht 3)]
    have hValue : v ^ 2 = 16 * t ^ 5 - 83 * t ^ 4 - 270 * t ^ 3 -
        265 * t ^ 2 - 106 * t - 15 := by
      dsimp only [t]
      linear_combination hv
    nlinarith [sq_nonneg v, pow_nonneg ht 3, sq_nonneg t]

/-- Match the model of Lemma 4.2 of the source paper. A nontrivial point
would yield a rational point with abscissa strictly between -1 and -7/8. -/
private theorem nontrivial_point_to_published_model {x y z : ℚ}
    (hzero : monomialSum 5 x y z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ a b : ℚ, -1 < a ∧ a < -(7 / 8) ∧
      b ^ 2 = -3 * a ^ 6 + 8 * a ^ 5 - 28 * a ^ 4 - 30 * a ^ 3 +
        40 * a ^ 2 + 16 * a - 15 := by
  obtain ⟨p, v, hp, hv⟩ := nontrivial_point_to_hyperelliptic_model hzero hx hy hz
  have hrange := parameter_lt_neg_seven hp hv
  have hdiv : 0 < 1 - p := by linarith
  let q := 1 / (1 - p)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqSmall : q < 1 / 8 := by
    change 1 / (1 - p) < 1 / 8
    rw [div_lt_iff₀ hdiv]
    linarith
  have hback : p = 1 - 1 / q := by
    dsimp only [q]
    rw [one_div_one_div]
    ring
  let a := q - 1
  have hModel :
      q ^ 6 * (-16 * p ^ 5 - 83 * p ^ 4 + 270 * p ^ 3 - 265 * p ^ 2 + 106 * p - 15) =
        -3 * a ^ 6 + 8 * a ^ 5 - 28 * a ^ 4 - 30 * a ^ 3 + 40 * a ^ 2 + 16 * a - 15 := by
    rw [hback]
    dsimp only [a]
    field_simp [hq.ne']
    ring
  refine ⟨a, q ^ 3 * v, by dsimp only [a]; linarith, by dsimp only [a]; linarith, ?_⟩
  rw [mul_pow, ← pow_mul, hv]
  exact hModel

def H1 : Prop :=
  ∀ u v : ℚ, v ^ 2 + u * v + v = u ^ 3 - u - 2 → u = 2

def H2 : Prop :=
  ∀ u v : ℚ, -1 < u → u < -(7 / 8) →
    v ^ 2 ≠ -3 * u ^ 6 + 8 * u ^ 5 - 28 * u ^ 4 - 30 * u ^ 3 + 40 * u ^ 2 + 16 * u - 15

theorem main : H1 → H2 → OMA.R_arxiv_2012_06160_R1.H1 := by
  intro cubic quintic d hd odd x y z _nonzero hzero
  rcases normalize hd odd hzero with known | ⟨a, b, c, hab, hb, ha, hc, hpoint⟩
  · exact Or.inl known
  · by_cases hlarge : 7 ≤ d
    · exact Or.inr ⟨a, b, c, hlarge, hab, hb, ha, hc, hpoint⟩
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hb.trans ha))
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ((hb.trans ha).trans hc))
    have hs : d = 3 ∨ d = 5 := by
      obtain ⟨k, hk⟩ := odd
      omega
    rcases hs with rfl | rfl
    · obtain ⟨u, v, hu, heq⟩ := nontrivial_point_to_minimal_model hpoint haQ hbQ (neg_ne_zero.mpr hcQ)
      exact (hu (cubic u v heq)).elim
    · obtain ⟨u, v, hu, hu', heq⟩ := nontrivial_point_to_published_model hpoint haQ hbQ (neg_ne_zero.mpr hcQ)
      exact (quintic u v hu hu' heq).elim

end OMA.R_arxiv_2012_06160_R1_H1_R1
