-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem cubic_hasDerivAt (θ x : ℝ) :
    HasDerivAt (cubic θ) ((1 - 2 * x) * (x - θ) + x * (1 - x)) x := by
  have hx := hasDerivAt_id' x
  convert (hx.mul (hx.const_sub (1 : ℝ))).mul (hx.sub_const θ) using 1 <;>
    first | rfl | (simp only [Pi.mul_apply]; ring)

private theorem cubic_integral_pos (θ : ℝ) (hu : θ < 1/2) :
    0 < ∫ x in (0:ℝ)..1, cubic θ x := by
  let F : ℝ → ℝ := fun x =>
    x ^ 3 * (1 + θ) / 3 - x ^ 4 / 4 - θ * x ^ 2 / 2
  have hF (x : ℝ) : HasDerivAt F (cubic θ x) x := by
    have hx := hasDerivAt_id' x
    have h := ((((hx.pow 3).mul_const (1 + θ)).div_const 3).sub
      ((hx.pow 4).div_const 4)).sub (((hx.pow 2).const_mul θ).div_const 2)
    convert h using 1
    norm_num [cubic]
    ring
  have hc : Continuous (cubic θ) := by
    unfold cubic
    fun_prop
  have hi : (∫ x in (0:ℝ)..1, cubic θ x) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) (hc.intervalIntegrable 0 1)
  rw [hi]
  norm_num [F]
  linarith

theorem cubic_facts (θ : ℝ) (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    θ ∈ Ioo (0:ℝ) 1 ∧ ContDiffOn ℝ 1 (cubic θ) (Icc 0 1) ∧
    cubic θ 0 = 0 ∧ cubic θ θ = 0 ∧ cubic θ 1 = 0 ∧
    (∀ x ∈ Ioo 0 θ, cubic θ x < 0) ∧ (∀ x ∈ Ioo θ 1, 0 < cubic θ x) ∧
    derivWithin (cubic θ) (Icc 0 1) 0 < 0 ∧ derivWithin (cubic θ) (Icc 0 1) 1 < 0 ∧
    0 < deriv (cubic θ) θ ∧ 0 < ∫ x in (0:ℝ)..1, cubic θ x := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      derivWithin (cubic θ) (Icc 0 1) x =
        (1 - 2 * x) * (x - θ) + x * (1 - x) :=
    (cubic_hasDerivAt θ x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) x hx)
  refine ⟨⟨hθ0, hθ1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    cubic_integral_pos θ hu⟩
  · unfold cubic
    fun_prop
  · simp [cubic]
  · simp [cubic]
  · simp [cubic]
  · intro x hx
    exact mul_neg_of_pos_of_neg
      (mul_pos hx.1 (sub_pos.mpr (lt_trans hx.2 hθ1)))
      (sub_neg.mpr hx.2)
  · intro x hx
    exact mul_pos
      (mul_pos (lt_trans hθ0 hx.1) (sub_pos.mpr hx.2))
      (sub_pos.mpr hx.1)
  · rw [hd 0 (by simp)]
    simpa using hθ0
  · rw [hd 1 (by simp)]
    nlinarith only [hθ1]
  · rw [(cubic_hasDerivAt θ θ).deriv, sub_self, mul_zero, zero_add]
    exact mul_pos hθ0 (sub_pos.mpr hθ1)

private theorem cosine_sum_bounds (y z : ℝ) :
    Real.cos y + Real.cos (2 * y) + Real.cos z ∈
      Icc (-(17 / 8 : ℝ)) 3 := by
  constructor
  · rw [Real.cos_two_mul]
    nlinarith only [sq_nonneg (Real.cos y + 1 / 4), Real.neg_one_le_cos z]
  · linarith only [Real.cos_le_one y, Real.cos_le_one (2 * y),
      Real.cos_le_one z]

theorem cosine_range (θ x : ℝ) (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    θ + ((1-θ)/3 * Real.cos (2 * Real.pi * x) + (1-θ)/3 * Real.cos (4 * Real.pi * x)
      + (1-θ)/3 * Real.cos (6 * Real.pi * x)) ∈ Icc (0:ℝ) 1 := by
  have hc : 0 ≤ (1 - θ) / 3 := by linarith
  have hb := cosine_sum_bounds (2 * Real.pi * x) (6 * Real.pi * x)
  rw [show 2 * (2 * Real.pi * x) = 4 * Real.pi * x by ring] at hb
  rw [← mul_add, ← mul_add]
  constructor
  · calc
      (0 : ℝ) ≤ θ + (1 - θ) / 3 * (-(17 / 8 : ℝ)) := by linarith
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.1 hc)
  · calc
      _ ≤ θ + (1 - θ) / 3 * 3 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.2 hc)
      _ = 1 := by ring

end Dilation
