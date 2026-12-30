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

theorem choose_scales {C L k p₀ d : ℝ} (_hC : 0 < C) (_hL : 0 < L) (hk : 0 < k)
    (hp : 0 < p₀) (hd : 0 < d) (R : ℝ → ℝ) (hR : Tendsto R atTop (𝓝 (-k))) :
    ∃ P P₁ S S₁ ε : ℝ, 0 < P₁ ∧ P₁ < P ∧ P ≤ p₀ ∧ 0 < S ∧ 0 < S₁ ∧
      0 < ε ∧ ε < d ∧
      ε + P^2 * (R S + L * ε * S) + C * P^4 * S^2 + C * Real.exp (-S) < 0 ∧
      0 < ε - P₁^2 * L * S₁ - C * Real.exp (-S₁) := by
  have hconst (a : ℝ) : Tendsto (fun _ : ℝ => a) atTop (𝓝 a) :=
    tendsto_const_nhds
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hP : Tendsto (fun s : ℝ => (s⁻¹)^2) atTop (𝓝 0) := by
    simpa using hi.pow 2
  have h3 : Tendsto (fun s : ℝ => (s⁻¹)^3) atTop (𝓝 0) := by
    simpa using hi.pow 3
  have hε : Tendsto (fun s : ℝ => k / 2 * ((s⁻¹)^2)^2) atTop (𝓝 0) := by
    simpa using (hconst (k / 2)).mul (hP.pow 2)
  have hexp : Tendsto (fun s : ℝ => C * (s^4 * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (hconst C).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4)
  have hneg : ∀ᶠ s : ℝ in atTop,
      k / 2 + (R s + L * (k / 2) * (s⁻¹)^3) +
        C * (s⁻¹)^2 + C * (s^4 * Real.exp (-s)) < 0 := by
    have h := (((hconst (k / 2)).add
      (hR.add ((hconst (L * (k / 2))).mul h3))).add
        ((hconst C).mul hP)).add hexp
    exact h.eventually (gt_mem_nhds
      (by linarith : k / 2 + (-k + L * (k / 2) * 0) + C * 0 + 0 < 0))
  have hpos : ∀ᶠ s : ℝ in atTop,
      0 < k / 2 - L * (s⁻¹)^3 - C * (s^4 * Real.exp (-s)) := by
    have h := ((hconst (k / 2)).sub ((hconst L).mul h3)).sub hexp
    exact h.eventually (lt_mem_nhds
      (by linarith : 0 < k / 2 - L * 0 - 0))
  have hsmall : ∀ᶠ s : ℝ in atTop, (s⁻¹)^2 < p₀ :=
    hP.eventually (gt_mem_nhds hp)
  have hone : ∀ᶠ s : ℝ in atTop, (s⁻¹)^2 < 1 :=
    hP.eventually (gt_mem_nhds zero_lt_one)
  have heps : ∀ᶠ s : ℝ in atTop, k / 2 * ((s⁻¹)^2)^2 < d :=
    hε.eventually (gt_mem_nhds hd)
  obtain ⟨S, hS, hSp, hSone, hSd, hSn, hSpo⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (hsmall.and (hone.and (heps.and (hneg.and hpos))))).exists
  have hPpos : 0 < (S⁻¹)^2 := by positivity
  have hSne : S ≠ 0 := ne_of_gt hS
  refine ⟨(S⁻¹)^2, ((S⁻¹)^2)^2, S, S, k / 2 * ((S⁻¹)^2)^2,
    by positivity, ?_, hSp.le, hS, hS, by positivity, hSd, ?_, ?_⟩
  · simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hSone hPpos
  · calc
      _ = ((S⁻¹)^2)^2 * (k / 2 + (R S + L * (k / 2) * (S⁻¹)^3) +
          C * (S⁻¹)^2 + C * (S^4 * Real.exp (-S))) := by
            field_simp
      _ < 0 := mul_neg_of_pos_of_neg (by positivity) hSn
  · calc
      0 < ((S⁻¹)^2)^2 * (k / 2 - L * (S⁻¹)^3 -
          C * (S^4 * Real.exp (-S))) :=
            mul_pos (by positivity) hSpo
      _ = _ := by field_simp

end Dilation
