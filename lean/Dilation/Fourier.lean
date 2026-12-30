-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma kernel_exp_bound (n : ℕ) :
    Real.exp (-(4 * Real.pi^2 * ((n : ℝ) + 1)^2)) ≤
      (1 / 32 : ℝ) ^ (n + 1) := by
  have hbase : Real.exp (-(4 * Real.pi^2)) ≤ 1 / 32 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3),
      Real.add_one_le_exp (4 * Real.pi^2)]
  calc
    _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (-(4 * Real.pi^2))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hn : 0 ≤ (n : ℝ) := by positivity
      have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1)^2 := by
        nlinarith [sq_nonneg (n : ℝ)]
      linarith only [mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 4 * Real.pi^2 by positivity)]
    _ = Real.exp (-(4 * Real.pi^2)) ^ (n + 1) :=
      Real.exp_natCast_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hbase _

private lemma kernel_geometric_sum :
    HasSum (fun n : ℕ => (2 : ℝ) * (1 / 32) ^ (n + 1)) (2 / 31) := by
  rw [show (2 : ℝ) / 31 = 2 * ((1 - 1 / 32)⁻¹ * (1 / 32)) by norm_num]
  simp only [pow_succ]
  exact ((hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 32)
    (by norm_num : (1 : ℝ) / 32 < 1)).mul_right (1 / 32)).mul_left 2

/-- The unit-circle heat kernel at time one is close to the constant kernel. -/
theorem kernel_one (x y : ℝ) :
    |(∑' n : ℕ, 2 * Real.exp (-(4 * Real.pi^2 * ((n:ℝ)+1)^2)) *
      Real.cos (2 * Real.pi * ((n:ℝ)+1) * (x-y)))| ≤ 1/8 := by
  let f : ℕ → ℝ := fun n =>
    2 * Real.exp (-(4 * Real.pi^2 * ((n : ℝ) + 1)^2)) *
      Real.cos (2 * Real.pi * ((n : ℝ) + 1) * (x - y))
  have hbound : ∀ n : ℕ, ‖f n‖ ≤ 2 * (1 / 32 : ℝ) ^ (n + 1) := by
    intro n
    have hp : 0 ≤ 2 * Real.exp (-(4 * Real.pi^2 * ((n : ℝ) + 1)^2)) := by
      positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (kernel_exp_bound n) (by norm_num))
  have hnorm : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound
      kernel_geometric_sum.summable
  change |(∑' n, f n)| ≤ 1 / 8
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (2 : ℝ) * (1 / 32) ^ (n + 1) :=
      hnorm.tsum_le_tsum hbound kernel_geometric_sum.summable
    _ = 2 / 31 := kernel_geometric_sum.tsum_eq
    _ ≤ 1 / 8 := by norm_num

end Dilation
