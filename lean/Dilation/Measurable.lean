-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Corollary
public import Dilation.Representative
public import Dilation.PhiFinite
public import Dilation.ModifyZero
public import Dilation.AELift
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

/-- Theorem 1.1 for a Lebesgue-measurable initial profile, using the
integral kernel on one period to define the correction. -/
theorem measurable_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : AEMeasurable g volume)
    (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) (hm : avg g = θ) (hneg : kernelPhi f g < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  obtain ⟨p, hp, hav, heq⟩ := borel_representative pde.heat f g hg hr
  exact dilation_reversal hN hb hp (hav.trans hm) (heq.trans_lt hneg) pde aw ahr

/-- Equation (1.3) for Lebesgue-measurable profiles, including the case
of zero correction. -/
theorem correction_integrable {N : ℕ} {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : LebesgueData g) (hm : avg g = θ)
    (pde : CauchyTheory f H U F) :
    IntegrableOn (rate f (free H g)) (Ioi 0) := by
  obtain ⟨L,hL⟩ := bounds_of_smooth hb.smooth
  obtain ⟨p, hp, hav, heq⟩ := heat_representative pde.heat hg
  have h := phi_integrable pde.heat hL ⟨hb.inside.1.le,hb.inside.2.le⟩ hb.root hp
    (hav.trans hm) (small_period_borel pde.heat hb.smooth)
    (fun P hP q hq => mean_law pde.heat hL hq (pde.source P hP q hq))
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change avg (f ∘ H s p) = avg (f ∘ H s g)
  rw [heq s hs]

/-- Lemma 3.1 for arbitrary Lebesgue-measurable periodic data, with the
original pointwise values retained at time zero. -/
theorem small_period {H : Heat} (hH : HeatTheory H) {f : Profile}
    (hc : ContDiffOn ℝ 1 f (Icc 0 1)) : SmallMeasurable H f := by
  obtain ⟨L, hf⟩ := bounds_of_smooth hc
  obtain ⟨C, p₀, hC, hp, hsmall⟩ := small_period_borel hH hc
  refine ⟨max C 1, p₀, by positivity, hp, ?_⟩
  intro g hg P hP hp₀ U hu s hs
  obtain ⟨p, V, hd, hm, he, hv, heq⟩ := replace_zero hH hg hu
  rcases eq_or_lt_of_le hs with h | hs'
  · subst s
    rw [hu.initial, ← hm]
    have ha := avg_range hd
    constructor
    · intro x
      have hx := hg.2.1 x
      simp only [neg_zero, Real.exp_zero, mul_one]
      apply le_trans _ (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith [hx.1,ha.2], by linarith [hx.2,ha.1]⟩
    · simp
  · obtain ⟨h₁,h₂⟩ := hsmall p hd P hP hp₀ V (mean_law hH hf hd hv) s hs
    have hi : (∫ r in (0:ℝ)..s, rate f (free H p) r) =
        ∫ r in (0:ℝ)..s, rate f (free H g) r := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change avg (f ∘ H r p) = avg (f ∘ H r g)
      rw [he r hr.1]
    rw [heq s hs',hm,hi] at h₂
    rw [heq s hs'] at h₁
    exact ⟨fun x => (h₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le), h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))⟩

/-- Lemma 3.1 in the original spatial and time variables. -/
theorem physical_period {f : Profile} {H : Heat} {U : PeriodicFlow} {F : Evolution 1}
    (hc : ContDiffOn ℝ 1 f (Icc 0 1)) (pde : CauchyTheory f H U F) :
    ∃ C p₀ : ℝ, 0 < C ∧ 0 < p₀ ∧
    ∀ (g : Profile), LebesgueData g → ∀ P : ℝ, 0 < P → P ≤ p₀ →
    ∀ s ≥ 0,
      let v : Profile := fun x => F (lifted 0 P g) (P^2*s) (fun _ => P*x)
      (∀ x, |v x - avg v| ≤ C * Real.exp (-s)) ∧
      |avg v - avg g - P^2 * (∫ r in (0:ℝ)..s, rate f (free H g) r)| ≤ C * P^4 * s^2 := by
  obtain ⟨L, hf⟩ := bounds_of_smooth hc
  obtain ⟨C, p₀, hC, hp, hsml⟩ := small_period_borel pde.heat hc
  refine ⟨max C 1, p₀, by positivity, hp, ?_⟩
  intro g hg P hP hle s hs
  obtain ⟨p,hp',hm,he,hw⟩ := kernel_representative pde.heat g hg.1 hg.2.1
  have hpg := lift_ae hp'.2.2 hg.2.2 he (0 : Fin 1) hP
  have hpa : Admissible (lifted (0 : Fin 1) P p) := by
    have meas : Measurable (fun x : Space 1 => x 0 / P) := by fun_prop
    exact ⟨(hp'.1.comp meas).aemeasurable, fun x => hp'.2.1 (x 0 / P)⟩
  have hga : Admissible (lifted (0 : Fin 1) P g) :=
    ⟨hpa.1.congr hpg, fun x => hg.2.1 (x 0 / P)⟩
  let v : Profile := fun x => F (lifted 0 P g) (P^2*s) (fun _ => P*x)
  change (∀ x, |v x - avg v| ≤ _) ∧ |avg v - _ - _| ≤ _
  rcases eq_or_lt_of_le hs with h | hs'
  · subst s
    have hv : v = g := by
      funext x
      dsimp [v]
      rw [mul_zero, (pde.solves _ hga).1]
      simp [lifted, hP.ne']
    rw [hv]
    have ha := avg_range hp'
    rw [hm] at ha
    constructor
    · intro x
      have hx := hg.2.1 x
      simp only [neg_zero, Real.exp_zero, mul_one]
      apply le_trans _ (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith [hx.1,ha.2], by linarith [hx.2,ha.1]⟩
    · simp
  · have hv : v = U P p s := by
      have ht : 0 < P^2*s := by positivity
      have eq := le_antisymm (pde.orderedAE _ _ hga hpa hpg.symm.le _ ht)
        (pde.orderedAE _ _ hpa hga hpg.le _ ht)
      funext x
      dsimp [v]
      rw [eq, pde.planar hf 0 P hP p hp' s hs]
      simp [hP.ne']
    have hi : (∫ r in (0:ℝ)..s, rate f (free H p) r) =
        ∫ r in (0:ℝ)..s, rate f (free H g) r := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have eq : H r p = H r g := funext fun x =>
        (hw r hr.1 x).trans (pde.heat.ae_formula g hg r hr.1 x).symm
      change avg (f ∘ H r p) = avg (f ∘ H r g)
      rw [eq]
    obtain ⟨h₁,h₂⟩ := hsml p hp' P hP hle _
      (mean_law pde.heat hf hp' (pde.source P hP p hp')) s hs
    rw [← hv,hm,hi] at h₂
    rw [← hv] at h₁
    exact ⟨fun x => (h₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le), h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))⟩

end Dilation
