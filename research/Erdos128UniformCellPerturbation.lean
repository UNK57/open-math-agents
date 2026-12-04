import Mathlib.Tactic

namespace Erdos128UniformCellPerturbation

theorem neighborhood_energy_bound {c r k Y traced factor : ℝ}
    (hc : 0 < c) (hk : 0 ≤ k) (hY : 0 ≤ Y) (hr : k ≤ r) (hFactor : 0 ≤ factor)
    (hRatio : Y / c ≤ k) (hTrace : r * (Y / c) + factor * k ^ 2 ≤ traced) :
    -(r / c) * traced + (r / c) ^ 2 * Y ≤ -factor * Y ^ 3 / c ^ 4 := by
  have hr0 : 0 ≤ r := hk.trans hr
  have hCube := pow_le_pow_left₀ (div_nonneg hY hc.le) hRatio 3
  calc
    -(r / c) * traced + (r / c) ^ 2 * Y = -(r / c) * (traced - r * (Y / c)) := by ring
    _ ≤ -(r / c) * (factor * k ^ 2) :=
      mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (div_nonneg hr0 hc.le))
    _ ≤ -(k / c) * (factor * k ^ 2) := by
      have h := div_le_div_of_nonneg_right hr hc.le
      exact mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity)
    _ = (-factor * k ^ 3) / c := by ring
    _ ≤ (-factor * (Y / c) ^ 3) / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hCube (neg_nonpos.mpr hFactor)) hc.le
    _ = -factor * Y ^ 3 / c ^ 4 := by field_simp [hc.ne']

theorem neighborhood_energy_bound_of_product {c r k Y traced : ℝ}
    (hc : 0 < c) (hY : 0 ≤ Y) (hRatio : Y / c ≤ k)
    (hTrace : 4 * k ^ 3 ≤ r * (traced - r * (Y / c))) :
    -(r / c) * traced + (r / c) ^ 2 * Y ≤ -4 * Y ^ 3 / c ^ 4 := by
  have hCube := pow_le_pow_left₀ (div_nonneg hY hc.le) hRatio 3
  calc
    -(r / c) * traced + (r / c) ^ 2 * Y = -(r * (traced - r * (Y / c))) / c := by ring
    _ ≤ -(4 * k ^ 3) / c := div_le_div_of_nonneg_right (neg_le_neg hTrace) hc.le
    _ ≤ (-4 * (Y / c) ^ 3) / c :=
      div_le_div_of_nonneg_right (by nlinarith only [hCube]) hc.le
    _ = -4 * Y ^ 3 / c ^ 4 := by field_simp [hc.ne']

theorem excess_from_entropy (k variance entropy walk : ℝ) (hk : 0 ≤ k)
    (hEntropy : variance / 4 ≤ entropy)
    (hWalk : (2 * k) ^ 3 * Real.exp (2 * entropy) ≤ walk) :
    4 * k ^ 3 ≤ walk - k * ((2 * k) ^ 2 * (1 + variance)) := by
  have hExp : 1 + variance / 2 ≤ Real.exp (2 * entropy) := by
    linarith only [hEntropy, Real.add_one_le_exp (2 * entropy)]
  have hProduct := mul_le_mul_of_nonneg_left hExp (pow_nonneg (by positivity : 0 ≤ 2 * k) 3)
  calc
    4 * k ^ 3 = (2 * k) ^ 3 * (1 + variance / 2) - k * ((2 * k) ^ 2 * (1 + variance)) := by ring
    _ ≤ walk - k * ((2 * k) ^ 2 * (1 + variance)) := sub_le_sub_right (hProduct.trans hWalk) _

theorem either_sign_improves (cost linear quadratic gain t : ℝ)
    (ht : 0 ≤ t) (hQuadratic : quadratic ≤ -gain) :
    min (cost + t * linear + t ^ 2 * quadratic)
      (cost - t * linear + t ^ 2 * quadratic) ≤ cost - t ^ 2 * gain := by
  have hq := mul_le_mul_of_nonneg_left hQuadratic (sq_nonneg t)
  by_cases hLinear : 0 ≤ linear
  · exact (min_le_right _ _).trans (by linarith only [hq, mul_nonneg ht hLinear])
  · exact (min_le_left _ _).trans (by linarith only [hq, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hLinear)])

def coefficientA (a b : ℝ) : ℝ := (1 - 2 * a) * (1 - 2 * b)
def coefficientB (a b : ℝ) : ℝ := 2 * (1 - 2 * a) * b
def coefficientUnion (a b : ℝ) : ℝ := (1 - 2 * a) ^ 2 * (1 - 2 * b)
noncomputable def coefficientOther (a b : ℝ) : ℝ :=
  (1 - 2 * a) * (1 - 2 * b) * ((1 - 2 * a) ^ 2 + 4 * a * b) / (2 * (1 - a - b))

theorem pair_coefficients_sum (a b : ℝ) :
    coefficientA a b + coefficientB a b = 1 - 2 * a := by
  unfold coefficientA coefficientB
  ring

theorem three_cost_identity (a b X U V Y : ℝ) (hc : 1 - a - b ≠ 0) :
    let c := 1 - a - b
    let pA := (1 / 2 - a) / c
    let pB := (1 / 2 - b) / c
    let p0 := (1 / 2 - a - b) / c
    coefficientA a b * (pA * U + pA ^ 2 * Y) +
        coefficientB a b * (pB * V + pB ^ 2 * Y) +
        coefficientUnion a b * (X + p0 * (U + V) + p0 ^ 2 * Y) =
      coefficientUnion a b * (X + U) + coefficientOther a b * (V + Y) := by
  dsimp
  unfold coefficientA coefficientB coefficientUnion coefficientOther
  field_simp [hc]
  ring

theorem coefficientOther_le_cube (a b : ℝ) (hb : 0 ≤ b)
    (haMax : a ≤ 1 / 4) (hbMax : b ≤ 1 / 4) :
    coefficientOther a b ≤ (1 - 2 * a) ^ 3 := by
  have hOneA : 0 ≤ 1 - 2 * a := by linarith
  have hDen : 0 < 2 * (1 - a - b) := by linarith
  have hB : 0 ≤ b * (1 - 2 * b) := mul_nonneg hb (by linarith)
  have hBMax : b * (1 - 2 * b) ≤ 1 / 8 := by nlinarith [sq_nonneg (b - 1 / 4)]
  have hEdge : 4 * a * b * (1 - 2 * b) ≤ 1 / 8 := by
    calc
      4 * a * b * (1 - 2 * b) = (4 * a) * (b * (1 - 2 * b)) := by ring
      _ ≤ 1 * (b * (1 - 2 * b)) := mul_le_mul_of_nonneg_right (by linarith) hB
      _ ≤ 1 / 8 := by simpa using hBMax
  have hCube : 1 / 8 ≤ (1 - 2 * a) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show 1 / 2 ≤ 1 - 2 * a by linarith) 3
    norm_num at h
    exact h
  have hCore : (1 - 2 * b) * ((1 - 2 * a) ^ 2 + 4 * a * b) ≤
      2 * (1 - a - b) * (1 - 2 * a) ^ 2 := by
    linarith only [hEdge, hCube, show
      2 * (1 - a - b) * (1 - 2 * a) ^ 2 -
          (1 - 2 * b) * ((1 - 2 * a) ^ 2 + 4 * a * b) =
        (1 - 2 * a) ^ 3 - 4 * a * b * (1 - 2 * b) by ring]
  unfold coefficientOther
  apply (div_le_iff₀ hDen).mpr
  calc
    (1 - 2 * a) * (1 - 2 * b) * ((1 - 2 * a) ^ 2 + 4 * a * b) =
        (1 - 2 * a) * ((1 - 2 * b) * ((1 - 2 * a) ^ 2 + 4 * a * b)) := by ring
    _ ≤ (1 - 2 * a) * (2 * (1 - a - b) * (1 - 2 * a) ^ 2) :=
      mul_le_mul_of_nonneg_left hCore hOneA
    _ = (1 - 2 * a) ^ 3 * (2 * (1 - a - b)) := by ring

theorem cell_gain_lower_bound (a c beta Y : ℝ) (hc : 0 < c) (hBeta : 0 ≤ beta)
    (hY : 4 * beta * c ^ 2 ≤ Y) :
    (4 * beta) ^ 3 * (1 - 2 * a) ^ 2 / 2 ≤
      2 * ((1 / 2 - a) / c) ^ 2 * Y ^ 3 / c ^ 4 := by
  calc
    (4 * beta) ^ 3 * (1 - 2 * a) ^ 2 / 2 =
        2 * ((1 / 2 - a) / c) ^ 2 * (4 * beta * c ^ 2) ^ 3 / c ^ 4 := by
      field_simp [hc.ne']
    _ ≤ 2 * ((1 / 2 - a) / c) ^ 2 * Y ^ 3 / c ^ 4 := by
      have hBase := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBeta) (sq_nonneg c)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase hY 3) (by positivity))
        (pow_nonneg hc.le _)

theorem density_extension {beta rho rho0 scale gamma intercept : ℝ}
    (hScale : 0 < scale) (hGamma : 0 ≤ gamma)
    (hOld : intercept + gamma * rho0 / 2 ≤ scale / 50)
    (hNew : scale * beta ≤ intercept + gamma * (rho - (4 * beta) ^ 3) / 2)
    (hRho : rho ≤ rho0 + (2 / 25) ^ 3) : beta ≤ 1 / 50 := by
  by_contra! hBeta
  have hCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 25)
    (show (2 : ℝ) / 25 ≤ 4 * beta by linarith) 3
  have hDensity : rho - (4 * beta) ^ 3 ≤ rho0 := by linarith
  have hAff := mul_le_mul_of_nonneg_left hDensity hGamma
  have hBound : scale * beta ≤ scale * (1 / 50) := by linarith
  exact (not_le_of_gt hBeta) (le_of_mul_le_mul_left hBound hScale)

theorem strengthened_density_extension {beta rho rho0 scale gamma intercept : ℝ}
    (hScale : 0 < scale) (hGamma : 0 ≤ gamma) (hBetaUpper : beta < 1 / 4)
    (hOld : intercept + gamma * rho0 / 2 ≤ scale / 50)
    (hNew : scale * beta ≤ intercept + gamma * (rho - 2 * (4 * beta) ^ 3 / (1 - 4 * beta) ^ 2) / 2)
    (hRho : rho ≤ rho0 + 16 / 13225) : beta ≤ 1 / 50 := by
  by_contra! hBeta
  have hDen : 0 < 1 - 4 * beta := by linarith
  have hDenLe : 1 - 4 * beta ≤ 23 / 25 := by linarith
  have hCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 25)
    (show (2 : ℝ) / 25 ≤ 4 * beta by linarith) 3
  have hGain : 16 / 13225 ≤ 2 * (4 * beta) ^ 3 / (1 - 4 * beta) ^ 2 := by
    calc
      (16 : ℝ) / 13225 = 2 * (2 / 25) ^ 3 / (23 / 25) ^ 2 := by norm_num
      _ ≤ 2 * (4 * beta) ^ 3 / (23 / 25) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCube (by norm_num)) (by norm_num)
      _ ≤ 2 * (4 * beta) ^ 3 / (1 - 4 * beta) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hDen 2) (pow_le_pow_left₀ hDen.le hDenLe 2)
  have hDensity : rho - 2 * (4 * beta) ^ 3 / (1 - 4 * beta) ^ 2 ≤ rho0 := by linarith
  have hAff := mul_le_mul_of_nonneg_left hDensity hGamma
  have hBound : scale * beta ≤ scale * (1 / 50) := by linarith
  exact (not_le_of_gt hBeta) (le_of_mul_le_mul_left hBound hScale)

end Erdos128UniformCellPerturbation

#print axioms Erdos128UniformCellPerturbation.neighborhood_energy_bound
#print axioms Erdos128UniformCellPerturbation.neighborhood_energy_bound_of_product
#print axioms Erdos128UniformCellPerturbation.excess_from_entropy
#print axioms Erdos128UniformCellPerturbation.either_sign_improves
#print axioms Erdos128UniformCellPerturbation.pair_coefficients_sum
#print axioms Erdos128UniformCellPerturbation.three_cost_identity
#print axioms Erdos128UniformCellPerturbation.coefficientOther_le_cube
#print axioms Erdos128UniformCellPerturbation.cell_gain_lower_bound
#print axioms Erdos128UniformCellPerturbation.density_extension
#print axioms Erdos128UniformCellPerturbation.strengthened_density_extension
