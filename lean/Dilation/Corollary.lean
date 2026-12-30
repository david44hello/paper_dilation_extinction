-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.Deriv
public import Dilation.Main
public import Dilation.Tangent
public import Dilation.Cubic
public import Dilation.Exponents
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

theorem cubic_bistable {θ : ℝ} (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    Bistable (cubic θ) θ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := cubic_facts θ hl hu
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩

/-- The explicit value of the correction, including the normalization
from changing the time variable by the factor 4π². -/
theorem cubic_value {H : Heat} (hH : HeatTheory H) (θ : ℝ) :
    4 * Real.pi^2 * Phi H (cubic θ) (threeModes θ) =
      ((1-θ)/3)^2 / 1008 * (265 - 608*θ) := by
  let a := (1-θ)/3
  let k := 4 * Real.pi^2
  have heq : ∀ s ∈ Ioi (0:ℝ), rate (cubic θ) (free H (threeModes θ)) s =
      cubicTrace θ a k s := by
    intro s hs
    have hw : free H (threeModes θ) s = heatWave θ a a a s :=
      funext (heat_modes hH θ a a a s hs.le)
    unfold rate
    rw [hw]
    unfold avg
    simp only [Function.comp_apply, cubic, heatWave, add_sub_cancel_left]
    exact cubic_mean θ _ _ _
  unfold Phi
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact (trace_integral θ a k rfl (by unfold k; positivity)).2

theorem cubic_pattern {H : Heat} (hH : HeatTheory H) {θ : ℝ}
    (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    UnitData (threeModes θ) ∧ avg (threeModes θ) = θ ∧
    Phi H (cubic θ) (threeModes θ) < 0 := by
  let a := (1-θ)/3
  have hw : Continuous (wave a a a) := by unfold wave; fun_prop
  have hg : threeModes θ = (fun x => θ + wave a a a x) := rfl
  refine ⟨⟨?_,fun x => cosine_range θ x hl hu,?_⟩,?_,?_⟩
  · rw [hg]
    exact (continuous_const.add hw).measurable
  · intro x
    exact congrArg (θ + ·) (wave_periodic a a a x)
  · rw [hg]
    unfold avg
    rw [intervalIntegral.integral_add (intervalIntegrable_const)
      (hw.intervalIntegrable _ _), wave_mean]
    simp
  · have ht : 0 < (1-θ)/3 := by linarith
    have hh := cubic_value hH θ
    have hneg : ((1-θ)/3)^2 / 1008 * (265 - 608*θ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact neg_of_mul_neg_right (hh.trans_lt hneg) (by positivity)

/-- Corollary 1.2 (1), strict separation from the tangent. -/
theorem tangent_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hc : ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ))
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  obtain ⟨_, hf⟩ := bounds_of_smooth hb.smooth
  obtain ⟨g,hg,hm,hneg⟩ := tangent_pattern pde.heat hb hf hc
  exact dilation_reversal hN hb hg hm hneg pde aw ahr

/-- The second derivative criterion in Corollary 1.2 (1). -/
theorem concave_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hd : DifferentiableAt ℝ (deriv f) θ)
    (hn : deriv (deriv f) θ < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F :=
  tangent_reversal hN hb (below_tangent_of_second hb hd hn) pde aw ahr

/-- Corollary 1.2 (2). The bistability conditions are proved for this cubic. -/
theorem cubic_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hl : 265 / 608 < θ) (hu : θ < 1/2)
    (pde : CauchyTheory (cubic θ) H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  obtain ⟨hg,hm,hneg⟩ := cubic_pattern pde.heat hl hu
  exact dilation_reversal hN (cubic_bistable hl hu) hg hm hneg pde aw ahr

/-- Strict concavity on a neighborhood implies the tangent criterion in
Corollary 1.2 (1) for a reaction satisfying (1.2). -/
theorem tangent_of_strict_concavity {f : Profile} {θ : ℝ} (hb : Bistable f θ)
    {S : Set ℝ} (hS : S ∈ 𝓝 θ) (h : StrictConcaveOn ℝ S f) :
    ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ) := by
  have ht := mem_of_mem_nhds hS
  have hd : DifferentiableAt ℝ f θ :=
    (hb.smooth.contDiffAt (Icc_mem_nhds hb.inside.1 hb.inside.2)).differentiableAt one_ne_zero
  filter_upwards [mem_nhdsWithin_of_mem_nhds hS, self_mem_nhdsWithin] with x hx hn
  have hne : x ≠ θ := hn
  rcases hne.lt_or_gt with hlt | hgt
  · have hs := h.deriv_lt_slope hx ht hlt hd
    rw [slope_def_field, hb.root, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · have hs := h.slope_lt_deriv ht hx hgt hd
    rw [slope_def_field, hb.root, div_lt_iff₀ (sub_pos.mpr hgt)] at hs
    linarith

/-- The strict concavity case in the abstract, for N ≥ 1 under (1.2)
and the same three outside hypotheses as the tangent criterion. -/
theorem strict_concavity_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) {S : Set ℝ} (hS : S ∈ 𝓝 θ) (h : StrictConcaveOn ℝ S f)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F :=
  tangent_reversal hN hb (tangent_of_strict_concavity hb hS h) pde aw ahr

end Dilation
