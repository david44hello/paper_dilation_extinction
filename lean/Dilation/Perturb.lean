-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma bounded_interval_integrable {u v : Profile} {b C : ℝ}
    (hb : 0 ≤ b) (hm : Measurable v)
    (heq : ∀ x ∈ Icc 0 b, v x = u x)
    (hbound : ∀ x ∈ Icc 0 b, |u x| ≤ C) :
    IntervalIntegrable u volume 0 b := by
  have hc : IntervalIntegrable (fun _ : ℝ => C) volume 0 b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hc ⊢
  have hmem : ∀ᵐ x ∂volume.restrict (Ioc 0 b), x ∈ Ioc 0 b :=
    ae_restrict_mem measurableSet_Ioc
  have hvu : v =ᵐ[volume.restrict (Ioc 0 b)] u := by
    filter_upwards [hmem] with x hx
    exact heq x ⟨hx.1.le, hx.2⟩
  refine Integrable.mono' hc (hm.aestronglyMeasurable.congr hvu) ?_
  filter_upwards [hmem] with x hx
  simpa only [Real.norm_eq_abs] using hbound x ⟨hx.1.le, hx.2⟩

private lemma unit_interval_integrable {u : Profile} (hu : UnitData u) :
    IntervalIntegrable u volume 0 1 := by
  refine bounded_interval_integrable (C := 1) zero_le_one hu.1
    (fun _ _ => rfl) ?_
  intro x _
  rw [abs_of_nonneg (hu.2.1 x).1]
  exact (hu.2.1 x).2

private lemma comp_interval_integrable {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    IntervalIntegrable (f ∘ u) volume 0 1 := by
  have hsub : Measurable (fun x => (⟨u x, hu.2.1 x⟩ : Icc (0 : ℝ) 1)) := by
    apply Measurable.subtype_mk
    exact hu.1
  have hm : Measurable (f ∘ u) :=
    (continuousOn_iff_continuous_domRestrict.mp hf.cont).measurable.comp hsub
  refine bounded_interval_integrable (C := L) zero_le_one hm
    (fun _ _ => rfl) ?_
  intro x _
  exact hf.size (u x) (hu.2.1 x)

private lemma avg_const_profile (c : ℝ) :
    avg (fun _ => c) = c := by
  simp [avg, intervalIntegral.integral_const]

private lemma avg_mono_profile {u v : Profile}
    (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1)
    (hle : ∀ x, u x ≤ v x) :
    avg u ≤ avg v := by
  unfold avg
  exact intervalIntegral.integral_mono_on zero_le_one hu hv
    (fun x _ => hle x)

private lemma avg_add_mul_sub (u v w : Profile) (c : ℝ)
    (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1)
    (hw : IntervalIntegrable w volume 0 1) :
    avg (fun x => u x + c * (v x - w x)) =
      avg u + c * (avg v - avg w) := by
  unfold avg
  rw [intervalIntegral.integral_add hu ((hv.sub hw).const_mul c),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hv hw]

private lemma avg_comp_bound {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    |avg (f ∘ u)| ≤ L := by
  have hi := comp_interval_integrable hf hu
  have hb : ∀ x, -L ≤ (f ∘ u) x ∧ (f ∘ u) x ≤ L :=
    fun x => abs_le.mp (hf.size (u x) (hu.2.1 x))
  apply abs_le.mpr
  constructor
  · calc
      -L = avg (fun _ => -L) := (avg_const_profile (-L)).symm
      _ ≤ avg (f ∘ u) :=
        avg_mono_profile intervalIntegrable_const hi (fun x => (hb x).1)
  · calc
      avg (f ∘ u) ≤ avg (fun _ => L) :=
        avg_mono_profile hi intervalIntegrable_const (fun x => (hb x).2)
      _ = L := avg_const_profile L

private lemma avg_comp_order_bound {f u v : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) (hv : UnitData v)
    (hle : u ≤ v) :
    avg (f ∘ v) ≤ avg (f ∘ u) + L * (avg v - avg u) := by
  have iu := unit_interval_integrable hu
  have iv := unit_interval_integrable hv
  have ifu := comp_interval_integrable hf hu
  have ifv := comp_interval_integrable hf hv
  rw [← avg_add_mul_sub (f ∘ u) v u L ifu iv iu]
  refine avg_mono_profile ifv (ifu.add ((iv.sub iu).const_mul L)) ?_
  intro x
  change f (v x) ≤ f (u x) + L * (v x - u x)
  have h := (le_abs_self (f (v x) - f (u x))).trans
    (hf.lip (v x) (hv.2.1 x) (u x) (hu.2.1 x))
  rw [abs_of_nonneg (sub_nonneg.mpr (hle x))] at h
  linarith

private lemma free_rate_integrable {H : Heat} (hH : HeatTheory H)
    {f g : Profile} {L S : ℝ} (hf : Bounds f L) (hg : UnitData g)
    (hS : 0 ≤ S) :
    IntervalIntegrable (rate f (free H g)) volume 0 S := by
  refine bounded_interval_integrable (C := L) hS
    (hH.time g hg f hf.cont) ?_ ?_
  · intro s hs
    exact ite_eq_left hs.1
  · intro s hs
    exact avg_comp_bound hf (hH.data g hg s hs.1)

private lemma raise_unit_profile {g : Profile} {θ ε : ℝ}
    (hg : UnitData g) (hm : avg g = θ)
    (he : 0 < ε) (hed : ε < 1 - θ) :
    ∃ h : Profile, UnitData h ∧ avg h = θ + ε ∧ g ≤ h := by
  let c := ε / (1 - θ)
  have hd : 0 < 1 - θ := he.trans hed
  have hc : 0 ≤ c := div_nonneg he.le hd.le
  have hc' : c ≤ 1 := by
    unfold c
    apply (div_le_iff₀ hd).mpr
    simpa using hed.le
  let h : Profile := fun x => g x + c * (1 - g x)
  have hle : g ≤ h := by
    intro x
    exact le_add_of_nonneg_right
      (mul_nonneg hc (sub_nonneg.mpr (hg.2.1 x).2))
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_, hle⟩
  · change Measurable (fun x => g x + c * (1 - g x))
    exact hg.1.add (measurable_const.mul (measurable_const.sub hg.1))
  · intro x
    refine ⟨(hg.2.1 x).1.trans (hle x), ?_⟩
    change g x + c * (1 - g x) ≤ 1
    have hmul := mul_le_mul_of_nonneg_right hc'
      (sub_nonneg.mpr (hg.2.1 x).2)
    linarith
  · intro x
    change g (x + 1) + c * (1 - g (x + 1)) =
      g x + c * (1 - g x)
    rw [hg.2.2 x]
  · have ig := unit_interval_integrable hg
    have hcε : c * (1 - θ) = ε := div_mul_cancel₀ ε hd.ne'
    calc
      avg h = avg g + c * (avg (fun _ => 1) - avg g) :=
        avg_add_mul_sub g (fun _ => 1) g c ig intervalIntegrable_const ig
      _ = θ + ε := by rw [avg_const_profile, hm, hcε]

theorem raise_density {H : Heat} (hH : HeatTheory H) {f g : Profile} {L θ : ℝ}
    (hf : Bounds f L) (hg : UnitData g) (hm : avg g = θ)
    {ε S : ℝ} (he : 0 < ε) (hed : ε < 1 - θ) (hS : 0 < S) :
    ∃ h : Profile, UnitData h ∧ avg h = θ + ε ∧
      (∫ s in (0:ℝ)..S, rate f (free H h) s) ≤
        (∫ s in (0:ℝ)..S, rate f (free H g) s) + L * ε * S := by
  obtain ⟨h, hh, hhm, hgh⟩ := raise_unit_profile hg hm he hed
  refine ⟨h, hh, hhm, ?_⟩
  have ig := free_rate_integrable hH hf hg hS.le
  have ih := free_rate_integrable hH hf hh hS.le
  have ic : IntervalIntegrable (fun _ : ℝ => L * ε) volume 0 S :=
    intervalIntegrable_const
  calc
    (∫ s in (0 : ℝ)..S, rate f (free H h) s) ≤
        ∫ s in (0 : ℝ)..S, (rate f (free H g) s + L * ε) := by
      refine intervalIntegral.integral_mono_on hS.le ih (ig.add ic) ?_
      intro s hs
      have hmean : avg (H s h) - avg (H s g) = ε := by
        rw [hH.mean h hh s hs.1, hH.mean g hg s hs.1, hhm, hm]
        ring
      have hrate := avg_comp_order_bound hf
        (hH.data g hg s hs.1) (hH.data h hh s hs.1)
        (hH.order g h hg hh hgh s hs.1)
      rw [hmean] at hrate
      exact hrate
    _ = (∫ s in (0 : ℝ)..S, rate f (free H g) s) + L * ε * S := by
      rw [intervalIntegral.integral_add ig ic,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

end Dilation
