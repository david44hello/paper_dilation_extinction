-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma expansion_integral_bound {u : Profile} {s C : ℝ}
    (hs : 0 ≤ s) (h : ∀ x ∈ Ioc (0 : ℝ) s, |u x| ≤ C) :
    |∫ x in (0 : ℝ)..s, u x| ≤ C * s := by
  have hn : ∀ x ∈ Set.uIoc (0 : ℝ) s, ‖u x‖ ≤ C := by
    rw [Set.uIoc_of_le hs]
    intro x hx
    rw [Real.norm_eq_abs]
    exact h x hx
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hn)

private lemma expansion_integrable {u v : Profile} {s C : ℝ}
    (hs : 0 ≤ s) (hv : Measurable v)
    (heq : ∀ x ∈ Ioc (0 : ℝ) s, v x = u x)
    (h : ∀ x ∈ Ioc (0 : ℝ) s, |u x| ≤ C) :
    IntervalIntegrable u volume 0 s := by
  have hc : IntervalIntegrable (fun _ : ℝ => C) volume 0 s :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hc ⊢
  unfold IntegrableOn at hc ⊢
  have hm : AEStronglyMeasurable v (volume.restrict (Ioc (0 : ℝ) s)) :=
    hv.aestronglyMeasurable
  refine Integrable.mono' hc (hm.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact heq x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using h x hx

private lemma expansion_integral_sub_bound {u v : Profile} {s C : ℝ}
    (hs : 0 ≤ s) (hu : IntervalIntegrable u volume 0 s)
    (hv : IntervalIntegrable v volume 0 s)
    (h : ∀ x ∈ Ioc (0 : ℝ) s, |u x - v x| ≤ C) :
    |(∫ x in (0 : ℝ)..s, u x) - (∫ x in (0 : ℝ)..s, v x)| ≤ C * s := by
  rw [← intervalIntegral.integral_sub hu hv]
  exact expansion_integral_bound (u := fun x => u x - v x) hs h

private lemma reaction_test {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    Test (f ∘ u) := by
  refine ⟨?_, ?_, L, fun x => hf.size (u x) (hu.2.1 x)⟩
  · have hm : Measurable
        (fun x => (⟨u x, hu.2.1 x⟩ : Icc (0 : ℝ) 1)) := by
      apply Measurable.subtype_mk
      exact hu.1
    exact (continuousOn_iff_continuous_domRestrict.mp hf.cont).measurable.comp hm
  · intro x
    exact congrArg f (hu.2.2 x)

private lemma reaction_integrable {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    IntervalIntegrable (f ∘ u) volume 0 1 := by
  refine expansion_integrable (C := L) zero_le_one
    (reaction_test hf hu).1 (fun _ _ => rfl) ?_
  intro x _
  exact hf.size (u x) (hu.2.1 x)

private lemma reaction_avg_bound {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    |avg (f ∘ u)| ≤ L := by
  simpa only [avg, mul_one] using
    (expansion_integral_bound (u := f ∘ u) (s := 1) (C := L)
      zero_le_one (fun x _ => hf.size (u x) (hu.2.1 x)))

private lemma reaction_avg_sub_bound {f u v : Profile} {L C : ℝ}
    (hf : Bounds f L) (hu : UnitData u) (hv : UnitData v)
    (h : ∀ x, |u x - v x| ≤ C) :
    |avg (f ∘ u) - avg (f ∘ v)| ≤ L * C := by
  unfold avg
  calc
    _ ≤ L * C * 1 := by
      refine expansion_integral_sub_bound zero_le_one
        (reaction_integrable hf hu) (reaction_integrable hf hv) ?_
      intro x _
      exact (hf.lip (u x) (hu.2.1 x) (v x) (hv.2.1 x)).trans
        (mul_le_mul_of_nonneg_left (h x) hf.pos.le)
    _ = L * C := mul_one _

lemma expansion_point_bound {H : Heat} {f g : Profile} {L P : ℝ}
    {U : ℝ → Profile} (hH : HeatTheory H) (hf : Bounds f L)
    (hu : Mild H f g P U) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    |U s x - H s g x| ≤ P^2 * L * s := by
  have he := (hu.point 0 le_rfl s hs x).2
  simp only [zero_add, hu.initial] at he
  have hi : |∫ r in (0 : ℝ)..s, H (s-r) (f ∘ U r) x| ≤ L * s := by
    refine expansion_integral_bound hs ?_
    intro r hr
    have hd := hu.data r hr.1.le
    have hb : ∀ y, |(f ∘ U r) y - 0| ≤ L := by
      intro y
      rw [sub_zero]
      exact hf.size (U r y) (hd.2.1 y)
    simpa only [sub_zero] using
      (hH.markov (f ∘ U r) (reaction_test hf hd) 0 L hb
        (s-r) (sub_nonneg.mpr hr.2) x)
  rw [he, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg P)]
  calc
    _ ≤ P^2 * (L * s) := mul_le_mul_of_nonneg_left hi (sq_nonneg P)
    _ = P^2 * L * s := by ring

private lemma expansion_free_integrable {H : Heat} {f g : Profile} {L : ℝ}
    (hH : HeatTheory H) (hf : Bounds f L) (hg : UnitData g)
    (s : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (rate f (free H g)) volume 0 s := by
  refine expansion_integrable (C := L) hs (hH.time g hg f hf.cont) ?_ ?_
  · intro r hr
    exact ite_eq_left hr.1.le
  · intro r hr
    exact reaction_avg_bound hf (hH.data g hg r hr.1.le)

private lemma expansion_rate_sub_bound {H : Heat} {f g : Profile} {L P : ℝ}
    {U : ℝ → Profile} (hH : HeatTheory H) (hf : Bounds f L)
    (hg : UnitData g) (hu : Mild H f g P U)
    (s r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
    |rate f U r - rate f (free H g) r| ≤ L * (P^2 * L * s) := by
  refine reaction_avg_sub_bound hf (hu.data r hr.1.le)
    (hH.data g hg r hr.1.le) ?_
  intro x
  exact (expansion_point_bound hH hf hu r hr.1.le x).trans
    (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg (sq_nonneg P) hf.pos.le))

theorem mean_expansion {H : Heat} {f g : Profile} {L P : ℝ}
    {U : ℝ → Profile} (hH : HeatTheory H) (hf : Bounds f L)
    (hg : UnitData g) (hu : Mild H f g P U) (s : ℝ) (hs : 0 ≤ s) :
    |avg (U s) - avg g - P^2 * (∫ r in (0:ℝ)..s, rate f (free H g) r)| ≤ L^2 * P^4 * s^2 ∧
    |avg (U s) - avg g| ≤ P^2 * L * s := by
  have hw := hu.weak 0 le_rfl s hs
  simp only [zero_add, hu.initial] at hw
  have hfree := expansion_free_integrable hH hf hg s hs
  have hd : |(∫ r in (0 : ℝ)..s, rate f U r) -
      (∫ r in (0 : ℝ)..s, rate f (free H g) r)| ≤
      L * (P^2 * L * s) * s := by
    refine expansion_integral_sub_bound hs hw.1 hfree ?_
    intro r hr
    exact expansion_rate_sub_bound hH hf hg hu s r hr
  have hb : |∫ r in (0 : ℝ)..s, rate f U r| ≤ L * s := by
    refine expansion_integral_bound hs ?_
    intro r hr
    exact reaction_avg_bound hf (hu.data r hr.1.le)
  rw [hw.2, add_sub_cancel_left]
  constructor
  · rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg P)]
    calc
      _ ≤ P^2 * (L * (P^2 * L * s) * s) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg P)
      _ = L^2 * P^4 * s^2 := by ring
  · rw [abs_mul, abs_of_nonneg (sq_nonneg P)]
    calc
      _ ≤ P^2 * (L * s) := mul_le_mul_of_nonneg_left hb (sq_nonneg P)
      _ = P^2 * L * s := by ring

end Dilation
