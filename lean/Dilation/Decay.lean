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

theorem decay_of_restart (V : ℝ → ℝ → ℝ) (hV : ∀ t ≥ 0, ∀ x, |V t x| ≤ 1)
    (hstep : ∀ t ≥ 0, ∀ A : ℝ, 0 ≤ A →
      (∀ r ∈ Icc t (t+1), ∀ x, |V r x| ≤ A) →
      ∀ x, |V (t+1) x| ≤ A/4) :
    ∀ s ≥ 0, ∀ x, |V s x| ≤ 4 * Real.exp (-s) := by
  have hbound : ∀ n : ℕ, ∀ s : ℝ, (n : ℝ) ≤ s →
      ∀ x, |V s x| ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simpa using hV
    | succ n ih =>
      intro s hs x
      rw [Nat.cast_succ] at hs
      have ht : (n : ℝ) ≤ s - 1 := by linarith
      have ht0 : 0 ≤ s - 1 := le_trans (Nat.cast_nonneg n) ht
      have h := hstep (s - 1) ht0 ((1 / 4 : ℝ) ^ n) (by positivity)
        (fun r hr y => ih r (ht.trans hr.1) y) x
      rw [sub_add_cancel] at h
      calc
        |V s x| ≤ (1 / 4 : ℝ) ^ n / 4 := h
        _ = (1 / 4 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring
  have hfour : Real.exp 1 ≤ 4 := by
    have hh := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hh
    have hhalf : Real.exp (1 / 2) ≤ 2 := by linarith
    calc
      Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      _ ≤ 2 * 2 :=
        mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hfour
  intro s hs x
  calc
    |V s x| ≤ (1 / 4 : ℝ) ^ ⌊s⌋₊ :=
      hbound ⌊s⌋₊ s (Nat.floor_le hs) x
    _ ≤ (Real.exp (-1)) ^ ⌊s⌋₊ :=
      pow_le_pow_left₀ (by norm_num) hquarter _
    _ = Real.exp (-(⌊s⌋₊ : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      simp
    _ ≤ Real.exp (1 + -s) := by
      apply Real.exp_le_exp.mpr
      linarith [Nat.lt_floor_add_one s]
    _ = Real.exp 1 * Real.exp (-s) := Real.exp_add _ _
    _ ≤ 4 * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le

end Dilation
