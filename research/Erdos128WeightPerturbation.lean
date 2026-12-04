import Mathlib.Tactic

open scoped BigOperators
open Filter Topology

namespace Erdos128WeightPerturbation

variable {V : Type*} [Fintype V]

def crossing (adj : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  ∑ i, ∑ j, adj i j * x i * y j

noncomputable def energy (adj : V → V → ℝ) (x : V → ℝ) : ℝ := crossing adj x x / 2

theorem crossing_symmetric {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (x y : V → ℝ) : crossing adj x y = crossing adj y x := by
  unfold crossing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hSymm j i]
  ring

theorem energy_along_direction {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (x a : V → ℝ) (t : ℝ) :
    energy adj (fun i => x i + t * a i) =
      energy adj x + t * crossing adj a x + t ^ 2 * energy adj a := by
  have hExpand (i j : V) :
      adj i j * (x i + t * a i) * (x j + t * a j) =
        adj i j * x i * x j + t * (adj i j * x i * a j) +
          t * (adj i j * a i * x j) + t ^ 2 * (adj i j * a i * a j) := by ring
  have hCross := crossing_symmetric hSymm x a
  unfold energy crossing at *
  simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hCross]
  ring

theorem removal_crossing_bound {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (y a : V → ℝ) {b t : ℝ} (ht : 0 < t)
    (hRemoved : energy adj y ≤ (1 - t) ^ 2 * b)
    (hRestored : b ≤ energy adj (fun i => y i + t * a i)) :
    (2 - t) * b - t * energy adj a ≤ crossing adj a y := by
  rw [energy_along_direction hSymm] at hRestored
  apply le_of_mul_le_mul_left _ ht
  linarith only [hRemoved, hRestored, show (1 - t) ^ 2 * b = b - t * ((2 - t) * b) by ring]

theorem midpoint_energy {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (s t : V → ℝ) :
    energy adj (fun i => (s i + t i) / 2) =
      (energy adj s + energy adj t + crossing adj s t) / 4 := by
  have hExpand (i j : V) :
      adj i j * ((s i + t i) / 2) * ((s j + t j) / 2) =
        (1 / 4) * (adj i j * s i * s j) + (1 / 4) * (adj i j * s i * t j) +
          (1 / 4) * (adj i j * t i * s j) + (1 / 4) * (adj i j * t i * t j) := by ring
  have hCross := crossing_symmetric hSymm t s
  unfold energy crossing at *
  simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hCross]
  ring

theorem difference_energy {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (s t : V → ℝ) :
    energy adj (fun i => s i - t i) = energy adj s + energy adj t - crossing adj s t := by
  have hNeg : energy adj (fun i => s i + (-1 : ℝ) * t i) =
      energy adj (fun i => s i - t i) := by simp [sub_eq_add_neg]
  rw [← hNeg, energy_along_direction hSymm, crossing_symmetric hSymm t s]
  ring

theorem energy_scaled (adj : V → V → ℝ) (x : V → ℝ) (t : ℝ) :
    energy adj (fun i => t * x i) = t ^ 2 * energy adj x := by
  have hExpand (i j : V) : adj i j * (t * x i) * (t * x j) =
      t ^ 2 * (adj i j * x i * x j) := by ring
  unfold energy crossing
  simp_rw [hExpand, ← Finset.mul_sum]
  ring

theorem adjacent_mass_transfer (degreeFrom degreeTo t : ℝ)
    (ht : 0 < t) (hDegree : degreeTo ≤ degreeFrom) :
    t * (degreeTo - degreeFrom) - t ^ 2 < 0 := by
  have hLinear := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hDegree)
  nlinarith only [hLinear, sq_pos_of_pos ht]

theorem one_edge_triple_perturbation (degree t : ℝ) (ht : 0 < t) :
    t * (degree + degree - 2 * degree) + t ^ 2 > 0 := by
  nlinarith only [sq_pos_of_pos ht]

def Half (caps x : V → ℝ) : Prop := x ∈ Set.Icc 0 caps ∧ ∑ i, x i = 1 / 2

private theorem continuous_crossing_right (adj : V → V → ℝ) (a : V → ℝ) :
    Continuous (crossing adj a) := by
  unfold crossing
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_apply j)

private theorem continuous_energy (adj : V → V → ℝ) : Continuous (energy adj) := by
  unfold energy crossing
  apply Continuous.div_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

theorem limiting_crossing_condition {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (caps direction : V → ℝ) (b : ℝ) (ε : ℕ → ℝ) (y : ℕ → V → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hPositive : ∀ n, 0 < ε n)
    (hBox : ∀ n, y n ∈ Set.Icc 0 caps)
    (hMass : ∀ n, ∑ i, y n i = (1 - ε n) / 2)
    (hRemoved : ∀ n, energy adj (y n) ≤ (1 - ε n) ^ 2 * b)
    (hRestored : ∀ n a, Half direction a →
      b ≤ energy adj (fun i => y n i + ε n * a i)) :
    ∃ s, Half caps s ∧ energy adj s ≤ b ∧
      ∀ a, Half direction a → 2 * b ≤ crossing adj a s := by
  obtain ⟨s, hs, φ, hφ, hLim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : V → ℝ) caps)).tendsto_subseq hBox
  have hεφ := hε.comp hφ.tendsto_atTop
  have hContSum : Continuous (fun x : V → ℝ => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hSumLim := hContSum.continuousAt.tendsto.comp hLim
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hMassLim : Tendsto (fun n => (1 - (ε ∘ φ) n) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (hOne.sub hεφ).div_const 2
  have hMassRewrite : (fun x : V → ℝ => ∑ i, x i) ∘ (y ∘ φ) =
      fun n => (1 - (ε ∘ φ) n) / 2 := funext fun n => hMass (φ n)
  rw [hMassRewrite] at hSumLim
  have hEnergyLim := (continuous_energy adj).continuousAt.tendsto.comp hLim
  have hRemovedLim : Tendsto (fun n => (1 - (ε ∘ φ) n) ^ 2 * b) atTop (𝓝 b) := by
    simpa using ((hOne.sub hεφ).pow 2).mul_const b
  refine ⟨s, ⟨hs, tendsto_nhds_unique hSumLim hMassLim⟩,
    le_of_tendsto_of_tendsto' hEnergyLim hRemovedLim (fun n => hRemoved (φ n)), ?_⟩
  intro a ha
  have hCrossLim := (continuous_crossing_right adj a).continuousAt.tendsto.comp hLim
  have hLowerLim : Tendsto
      (fun n => (2 - (ε ∘ φ) n) * b - (ε ∘ φ) n * energy adj a) atTop (𝓝 (2 * b)) := by
    simpa using ((hTwo.sub hεφ).mul_const b).sub
      (hεφ.mul_const (energy adj a))
  exact le_of_tendsto_of_tendsto' hLowerLim hCrossLim fun n =>
    removal_crossing_bound hSymm (y (φ n)) a (hPositive (φ n))
      (hRemoved (φ n)) (hRestored (φ n) a ha)

theorem normalized_removal_condition {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (caps direction : V → ℝ) (b : ℝ) (ε : ℕ → ℝ) (hDir : ∀ i, 0 ≤ direction i)
    (hε : Tendsto ε atTop (𝓝 0)) (hPositive : ∀ n, 0 < ε n) (hSmall : ∀ n, ε n < 1)
    (hMin : ∀ s, Half caps s → b ≤ energy adj s)
    (hPerturbed : ∀ n, ∃ s,
      Half (fun i => (caps i - ε n * direction i) / (1 - ε n)) s ∧ energy adj s ≤ b) :
    ∃ s, Half caps s ∧ energy adj s = b ∧
      ∀ a, Half direction a → 2 * b ≤ crossing adj a s := by
  choose x hHalf hEnergy using hPerturbed
  let y (n : ℕ) (i : V) := (1 - ε n) * x n i
  have hNonnegative (n : ℕ) (i : V) : 0 ≤ y n i :=
    mul_nonneg (sub_nonneg.mpr (hSmall n).le) ((hHalf n).1.1 i)
  have hUpper (n : ℕ) (i : V) : y n i ≤ caps i - ε n * direction i := by
    have h := (le_div_iff₀ (sub_pos.mpr (hSmall n))).mp ((hHalf n).1.2 i)
    simpa [y, mul_comm] using h
  have hBox (n : ℕ) : y n ∈ Set.Icc 0 caps :=
    ⟨hNonnegative n, fun i => (hUpper n i).trans (sub_le_self _ (mul_nonneg (hPositive n).le (hDir i)))⟩
  have hMass (n : ℕ) : ∑ i, y n i = (1 - ε n) / 2 := by
    simp only [y, ← Finset.mul_sum, (hHalf n).2, div_eq_mul_inv, one_mul]
  have hRemoved (n : ℕ) : energy adj (y n) ≤ (1 - ε n) ^ 2 * b := by
    rw [show y n = _ from rfl, energy_scaled]
    exact mul_le_mul_of_nonneg_left (hEnergy n) (sq_nonneg _)
  have hRestored (n : ℕ) (a : V → ℝ) (ha : Half direction a) :
      b ≤ energy adj (fun i => y n i + ε n * a i) := by
    apply hMin
    refine ⟨⟨fun i => add_nonneg (hNonnegative n i) (mul_nonneg (hPositive n).le (ha.1.1 i)), ?_⟩, ?_⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left (ha.1.2 i) (hPositive n).le
      linarith only [h, hUpper n i]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hMass n, ha.2]
      ring
  obtain ⟨s, hs, hb, hCross⟩ :=
    limiting_crossing_condition hSymm caps direction b ε y hε hPositive hBox hMass hRemoved hRestored
  exact ⟨s, hs, le_antisymm hb (hMin s hs), hCross⟩

theorem local_direction_condition {adj : V → V → ℝ} (hSymm : ∀ i j, adj i j = adj j i)
    (caps direction : V → ℝ) (b : ℝ) (hDir : ∀ i, 0 ≤ direction i)
    (hMin : ∀ s, Half caps s → b ≤ energy adj s)
    (hLocal : ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ s,
      Half (fun i => (caps i - ε * direction i) / (1 - ε)) s ∧ energy adj s ≤ b) :
    ∃ s, Half caps s ∧ energy adj s = b ∧
      ∀ a, Half direction a → 2 * b ≤ crossing adj a s := by
  obtain ⟨η, hη, hLocal⟩ := hLocal
  let scale := min η 1 / 2
  have hScale : 0 < scale := div_pos (lt_min hη zero_lt_one) (by norm_num)
  have hScaleη : scale < η := by
    have h := min_le_left η (1 : ℝ)
    dsimp [scale]
    linarith
  have hScaleOne : scale < 1 := by
    have h := min_le_right η (1 : ℝ)
    dsimp [scale]
    linarith
  let ε (n : ℕ) := scale * (1 / ((n : ℝ) + 1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul scale
  have hPositive (n : ℕ) : 0 < ε n := by
    exact mul_pos hScale (one_div_pos.mpr (by positivity))
  have hBound (n : ℕ) : ε n ≤ scale := by
    have hDiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    simpa [ε] using mul_le_mul_of_nonneg_left hDiv hScale.le
  exact normalized_removal_condition hSymm caps direction b ε hDir hε hPositive
    (fun n => (hBound n).trans_lt hScaleOne) hMin
    (fun n => hLocal (ε n) (hPositive n) ((hBound n).trans_lt hScaleη))

end Erdos128WeightPerturbation

#print axioms Erdos128WeightPerturbation.energy_along_direction
#print axioms Erdos128WeightPerturbation.removal_crossing_bound
#print axioms Erdos128WeightPerturbation.midpoint_energy
#print axioms Erdos128WeightPerturbation.difference_energy
#print axioms Erdos128WeightPerturbation.adjacent_mass_transfer
#print axioms Erdos128WeightPerturbation.one_edge_triple_perturbation
#print axioms Erdos128WeightPerturbation.limiting_crossing_condition
#print axioms Erdos128WeightPerturbation.normalized_removal_condition
#print axioms Erdos128WeightPerturbation.local_direction_condition
