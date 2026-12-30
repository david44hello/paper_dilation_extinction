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

def cubicTrace (θ a k s : ℝ) : ℝ :=
  let x := a * Real.exp (-k*s)
  let y := a * Real.exp (-(4*k)*s)
  let z := a * Real.exp (-(9*k)*s)
  (1 - 2*θ) * (x^2 + y^2 + z^2) / 2 - (3/4 * x^2 * y + 3/2 * x*y*z)

private def traceExp (c r s : ℝ) : ℝ :=
  c * Real.exp (-r * s)

private def traceHasIntegral (f : ℝ → ℝ) (v : ℝ) : Prop :=
  Integrable f (volume.restrict (Ioi (0 : ℝ))) ∧
    (∫ s in Ioi (0 : ℝ), f s) = v

private lemma traceHasIntegral_add {f g : ℝ → ℝ} {u v : ℝ}
    (hf : traceHasIntegral f u) (hg : traceHasIntegral g v) :
    traceHasIntegral (fun s => f s + g s) (u + v) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1, hf.2, hg.2]

private lemma traceHasIntegral_sub {f g : ℝ → ℝ} {u v : ℝ}
    (hf : traceHasIntegral f u) (hg : traceHasIntegral g v) :
    traceHasIntegral (fun s => f s - g s) (u - v) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2]

open Real in
private lemma traceExp_integral (c r : ℝ) (hr : 0 < r) :
    traceHasIntegral (traceExp c r) (c / r) := by
  have hn : -r < 0 := by linarith
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-r * s)) (Ioi 0) := by
    apply integrableOn_exp_mul_Ioi
    linarith
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn at hi
    exact hi.const_mul c
  · simp only [traceExp]
    rw [integral_const_mul, integral_exp_mul_Ioi] <;>
      first | exact hn | simp [div_eq_mul_inv]

private lemma cubicTrace_expand (θ a k : ℝ) :
    cubicTrace θ a k = fun s =>
      traceExp ((1 - 2*θ) * a^2 / 2) (2*k) s +
      traceExp ((1 - 2*θ) * a^2 / 2) (8*k) s +
      traceExp ((1 - 2*θ) * a^2 / 2) (18*k) s -
      (traceExp (3/4 * a^3) (6*k) s +
       traceExp (3/2 * a^3) (14*k) s) := by
  funext s
  dsimp only [cubicTrace, traceExp]
  rw [show -(2*k)*s = -k*s + -k*s by ring,
      show -(8*k)*s = -(4*k)*s + -(4*k)*s by ring,
      show -(18*k)*s = -(9*k)*s + -(9*k)*s by ring,
      show -(6*k)*s = -k*s + -k*s + -(4*k)*s by ring,
      show -(14*k)*s = -k*s + -(4*k)*s + -(9*k)*s by ring]
  simp only [Real.exp_add]
  ring

private lemma traceExp_bound (c r t s : ℝ) (h : t ≤ r) (hs : 0 ≤ s) :
    ‖traceExp c r s‖ ≤ |c| * Real.exp (-t * s) := by
  rw [traceExp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hs))
    (abs_nonneg c)

private lemma trace_dominator (θ a k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ,
      IntegrableOn (fun s : ℝ => C * Real.exp (-(2*k)*s)) (Ioi 0) ∧
      ∀ s ∈ Ioi (0 : ℝ), ‖cubicTrace θ a k s‖ ≤ C * Real.exp (-(2*k)*s) := by
  let b := (1 - 2*θ) * a^2 / 2
  let c := 3/4 * a^3
  let d := 3/2 * a^3
  let C := |b| + |b| + |b| + (|c| + |d|)
  refine ⟨C, (traceExp_integral C (2*k) (by positivity)).1, ?_⟩
  intro s hs
  have hs' : 0 ≤ s := le_of_lt (show 0 < s from hs)
  have hsum (x y z u v : ℝ) :
      ‖x + y + z - (u + v)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + (‖u‖ + ‖v‖) := by
    exact (norm_sub_le _ _).trans
      (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        (norm_add_le _ _))
  rw [cubicTrace_expand]
  refine (hsum _ _ _ _ _).trans ?_
  simp only [C, add_mul]
  exact add_le_add
    (add_le_add
      (add_le_add
        (traceExp_bound b (2*k) (2*k) s le_rfl hs')
        (traceExp_bound b (8*k) (2*k) s (by linarith) hs'))
      (traceExp_bound b (18*k) (2*k) s (by linarith) hs'))
    (add_le_add
      (traceExp_bound c (6*k) (2*k) s (by linarith) hs')
      (traceExp_bound d (14*k) (2*k) s (by linarith) hs'))

theorem trace_integral (θ a k : ℝ) (ha : a = (1-θ)/3) (hk : 0 < k) :
    IntegrableOn (cubicTrace θ a k) (Ioi 0) ∧
    k * (∫ s in Ioi (0:ℝ), cubicTrace θ a k s) = a^2 / 1008 * (265 - 608*θ) := by
  let b := (1 - 2*θ) * a^2 / 2
  let c := 3/4 * a^3
  let d := 3/2 * a^3
  have h₂ := traceExp_integral b (2*k) (by positivity)
  have h₈ := traceExp_integral b (8*k) (by positivity)
  have h₁₈ := traceExp_integral b (18*k) (by positivity)
  have h₆ := traceExp_integral c (6*k) (by positivity)
  have h₁₄ := traceExp_integral d (14*k) (by positivity)
  have h := traceHasIntegral_sub
    (traceHasIntegral_add (traceHasIntegral_add h₂ h₈) h₁₈)
    (traceHasIntegral_add h₆ h₁₄)
  rw [cubicTrace_expand]
  refine ⟨h.1, (congrArg (fun v : ℝ => k * v) h.2).trans ?_⟩
  dsimp only [b, c, d]
  rw [ha]
  field_simp
  ring

end Dilation
