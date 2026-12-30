-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem bounds_comp_test {f v : Profile} {L : ℝ}
    (hf : Bounds f L) (hv : UnitData v) : Test (f ∘ v) := by
  refine ⟨?_, ?_, L, ?_⟩
  · have hm : Measurable (fun x => (⟨v x, hv.2.1 x⟩ : Icc (0 : ℝ) 1)) := by
      apply Measurable.subtype_mk
      exact hv.1
    have hc := continuousOn_iff_continuous_domRestrict.mp hf.cont
    exact hc.measurable.comp hm
  · intro x
    simp only [Function.comp_apply, hv.2.2 x]
  · intro x
    exact hf.size (v x) (hv.2.1 x)

private theorem unitData_integrable {v : Profile} (hv : UnitData v) :
    Integrable v (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hi : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc
  refine hi.mono' hv.1.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.2.1 x).1]
    exact (hv.2.1 x).2

theorem mean_law {H : Heat} {f g : Profile} {L P : ℝ} {U : ℝ → Profile}
    (hH : HeatTheory H) (hf : Bounds f L) (hg : UnitData g)
    (hu : Duhamel H f g P U) : Mild H f g P U := by
  have hd : ∀ s ≥ 0, UnitData (U s) := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · subst s
      rw [hu.initial]
      exact hg
    · exact hu.data s h
  refine ⟨hu.initial, hd, hu.point, ?_⟩
  intro t ht s hs
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν := volume.restrict (Ioc (0 : ℝ) s)
  let F : ℝ → ℝ → ℝ := fun x r => H (s - r) (f ∘ U (t + r)) x
  have hj : Integrable (Function.uncurry F) (μ.prod ν) :=
    hu.joint t ht s hs
  have hx : Integrable (fun x => ∫ r, F x r ∂ν) μ := by
    exact hj.integral_prod_left
  have hr : Integrable (fun r => ∫ x, F x r ∂μ) ν := by
    exact hj.integral_prod_right
  have hswap :
      (∫ x, (∫ r, F x r ∂ν) ∂μ) = ∫ r, (∫ x, F x r ∂μ) ∂ν :=
    integral_integral_swap hj
  have havg (v : Profile) : avg v = ∫ x, v x ∂μ := by
    unfold avg
    rw [intervalIntegral.integral_of_le zero_le_one]
  have he :
      (fun r => ∫ x, F x r ∂μ) =ᵐ[ν] (fun r => rate f U (t + r)) := by
    have hmem : ∀ᵐ r ∂ν, r ∈ Ioc (0 : ℝ) s :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with r hmemr
    have htest : Test (f ∘ U (t + r)) :=
      bounds_comp_test hf (hd (t + r) (add_nonneg ht hmemr.1.le))
    have hm := hH.signed_mean (f ∘ U (t + r)) htest
      (s - r) (sub_nonneg.mpr hmemr.2)
    exact (havg (H (s - r) (f ∘ U (t + r)))).symm.trans hm
  have hrate : Integrable (fun r => rate f U (t + r)) ν :=
    hr.congr he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hrate, ?_⟩
  have hfree : Integrable (H s (U t)) μ :=
    unitData_integrable (hH.data (U t) (hd t ht) s hs)
  have hpoint : U (t + s) =
      fun x => H s (U t) x + P ^ 2 * (∫ r, F x r ∂ν) := by
    funext x
    have hp := (hu.point t ht s hs x).2
    rw [intervalIntegral.integral_of_le hs] at hp
    exact hp
  rw [intervalIntegral.integral_of_le hs]
  calc
    avg (U (t + s)) =
        ∫ x, (H s (U t) x + P ^ 2 * (∫ r, F x r ∂ν)) ∂μ := by
      rw [havg (U (t + s)), hpoint]
    _ = (∫ x, H s (U t) x ∂μ) +
        P ^ 2 * (∫ x, (∫ r, F x r ∂ν) ∂μ) := by
      rw [integral_add hfree (hx.const_mul (P ^ 2)), integral_const_mul]
    _ = avg (H s (U t)) + P ^ 2 * (∫ r, rate f U (t + r) ∂ν) := by
      rw [havg (H s (U t)), hswap, integral_congr_ae he]
    _ = avg (U t) + P ^ 2 * (∫ r in Ioc (0 : ℝ) s, rate f U (t + r)) := by
      rw [hH.mean (U t) (hd t ht) s hs]

end Dilation
