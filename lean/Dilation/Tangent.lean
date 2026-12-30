-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Moments
public import Dilation.HeatModes
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma tangent_integral_pos {u : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (hu : IntegrableOn u s)
    (hn : ∀ x ∈ s, 0 ≤ u x)
    (ht : IsOpen t) (hne : t.Nonempty) (hts : t ⊆ s)
    (hp : ∀ x ∈ t, 0 < u x) :
    0 < ∫ x in s, u x := by
  have hnn : ∀ᵐ x ∂volume.restrict s, 0 ≤ u x := by
    filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
    exact hn x hx
  apply (integral_pos_iff_support_of_nonneg_ae hnn hu).2
  have hsub : t ⊆ Function.support u := by
    intro x hx
    exact (hp x hx).ne'
  have hm : 0 < volume.restrict s t := by
    rw [Measure.restrict_apply ht.measurableSet, Set.inter_eq_left.mpr hts]
    exact ht.measure_pos volume hne
  exact hm.trans_le (measure_mono hsub)

private lemma tangent_wave_cont (a : ℝ) : Continuous (wave a 0 0) := by
  unfold wave
  fun_prop

private lemma tangent_wave_bound {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |wave a 0 0 x| ≤ a := by
  simp only [wave, zero_mul, add_zero, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)

private lemma tangent_radius {f : Profile} {θ L : ℝ}
    (hb : Bistable f θ) (_hf : Bounds f L)
    (hc : ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ)) :
    ∃ η : ℝ, 0 < η ∧
      (∀ z : ℝ, |z| ≤ η → θ + z ∈ Icc (0:ℝ) 1) ∧
      (∀ z : ℝ, |z| ≤ η → z ≠ 0 → f (θ + z) < deriv f θ * z) := by
  obtain ⟨r, hr, hloc⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
  have hmin : 0 < min θ (min (1 - θ) r) :=
    lt_min hb.inside.1 (lt_min (sub_pos.mpr hb.inside.2) hr)
  obtain ⟨η, hη, hsmall⟩ := exists_between hmin
  obtain ⟨hηθ, hrest⟩ := lt_min_iff.mp hsmall
  obtain ⟨hηone, hηr⟩ := lt_min_iff.mp hrest
  refine ⟨η, hη, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzl, hzu⟩ := abs_le.mp hz
    constructor <;> linarith
  · intro z hz hne
    have hd : dist (θ + z) θ < r := by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact hz.trans_lt hηr
    have hm : θ + z ∈ ({θ} : Set ℝ)ᶜ := by
      change θ + z ≠ θ
      intro he
      apply hne
      linarith
    simpa only [add_sub_cancel_left] using (@hloc (θ + z) hd hm)

set_option maxHeartbeats 600000 in
private lemma tangent_wave_rate {f : Profile} {θ L η a : ℝ}
    (hb : Bistable f θ) (hf : Bounds f L)
    (hI : ∀ z : ℝ, |z| ≤ η → θ + z ∈ Icc (0:ℝ) 1)
    (ht : ∀ z : ℝ, |z| ≤ η → z ≠ 0 → f (θ + z) < deriv f θ * z)
    (ha : 0 < a) (haη : a ≤ η) :
    avg (fun x => f (θ + wave a 0 0 x)) < 0 ∧
      |avg (fun x => f (θ + wave a 0 0 x))| ≤ L * a := by
  let w : Profile := wave a 0 0
  let F : Profile := fun x => f (θ + w x)
  let T : Profile := fun x => deriv f θ * w x
  let D : Profile := fun x => T x - F x
  have hw : ∀ x, |w x| ≤ η := fun x =>
    (tangent_wave_bound ha.le x).trans haη
  have hwc : Continuous w := tangent_wave_cont a
  have harg : Continuous (fun x => θ + w x) := continuous_const.add hwc
  have hFc : Continuous F :=
    hf.cont.comp_continuous harg (fun x => hI _ (hw x))
  have hTc : Continuous T := continuous_const.mul hwc
  have hDc : Continuous D := hTc.sub hFc
  have hFi : IntervalIntegrable F volume 0 1 :=
    hFc.intervalIntegrable 0 1
  have hTi : IntervalIntegrable T volume 0 1 :=
    hTc.intervalIntegrable 0 1
  have hDi : IntervalIntegrable D volume 0 1 :=
    hDc.intervalIntegrable 0 1
  have hnonneg : ∀ x, 0 ≤ D x := by
    intro x
    change 0 ≤ deriv f θ * w x - f (θ + w x)
    apply sub_nonneg.mpr
    by_cases hz : w x = 0
    · simp [hz, hb.root]
    · exact (ht _ (hw x) hz).le
  have hne : w (1 / 2) ≠ 0 := by
    change wave a 0 0 (1 / 2) ≠ 0
    rw [wave, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp [Real.cos_pi, ha.ne']
  have hstrict : 0 < D (1 / 2) :=
    sub_pos.mpr (ht _ (hw (1 / 2)) hne)
  let J := Ioo (0 : ℝ) 1 ∩ {x | 0 < D x}
  have hJo : IsOpen J :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hDc)
  have hJn : J.Nonempty := by
    refine ⟨1 / 2, ?_, hstrict⟩
    constructor <;> norm_num
  have hJs : J ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1.1, hx.1.2.le⟩
  have hpos : 0 < ∫ x in (0:ℝ)..1, T x - F x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact tangent_integral_pos (u := D) measurableSet_Ioc hDi.1
      (fun x _ => hnonneg x) hJo hJn hJs (fun _ hx => hx.2)
  have hTm : (∫ x in (0:ℝ)..1, T x) = 0 := by
    change (∫ x in (0:ℝ)..1, deriv f θ * wave a 0 0 x) = 0
    rw [intervalIntegral.integral_const_mul, wave_mean, mul_zero]
  rw [intervalIntegral.integral_sub hTi hFi, hTm, zero_sub] at hpos
  have hneg : avg F < 0 := neg_pos.mp hpos
  change avg F < 0 ∧ |avg F| ≤ L * a
  refine ⟨hneg, ?_⟩
  have hbound : ∀ x, -(L * a) ≤ F x := by
    intro x
    have hlip := hf.lip (θ + w x) (hI _ (hw x)) θ
      ⟨hb.inside.1.le, hb.inside.2.le⟩
    rw [hb.root, sub_zero, add_sub_cancel_left] at hlip
    have hfa : |f (θ + w x)| ≤ L * a :=
      hlip.trans (mul_le_mul_of_nonneg_left (tangent_wave_bound ha.le x) hf.pos.le)
    exact (abs_le.mp hfa).1
  have hci : IntervalIntegrable (fun _ : ℝ => -(L * a)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint := intervalIntegral.integral_mono_on
    (show (0 : ℝ) ≤ 1 from zero_le_one) hci hFi (fun x _ => hbound x)
  have hlow : -(L * a) ≤ avg F := by
    rw [intervalIntegral.integral_const] at hint
    simpa only [avg, sub_zero, one_smul] using hint
  rw [abs_of_neg hneg]
  linarith

open Real in
private lemma tangent_decay_integrable (L η : ℝ) :
    IntegrableOn (fun s : ℝ => L * (η * Real.exp (-(4 * Real.pi^2) * s)))
      (Ioi (0:ℝ)) := by
  have he : IntegrableOn (fun s : ℝ => Real.exp (-(4 * Real.pi^2) * s))
      (Ioi (0:ℝ)) := by
    apply integrableOn_exp_mul_Ioi
    exact neg_lt_zero.mpr (by positivity)
  exact (he.const_mul η).const_mul L

set_option maxHeartbeats 600000 in
theorem tangent_pattern {H : Heat} (hH : HeatTheory H) {f : Profile} {θ L : ℝ}
    (hb : Bistable f θ) (hf : Bounds f L)
    (hc : ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ)) :
    ∃ g : Profile, UnitData g ∧ avg g = θ ∧ Phi H f g < 0 := by
  obtain ⟨η, hη, hI, ht⟩ := tangent_radius hb hf hc
  let g : Profile := fun x => θ + wave η 0 0 x
  have hgc : Continuous g := continuous_const.add (tangent_wave_cont η)
  have hg : UnitData g := by
    refine ⟨hgc.measurable, ?_, ?_⟩
    · intro x
      exact hI _ (tangent_wave_bound hη.le x)
    · intro x
      exact congrArg (fun z : ℝ => θ + z) (wave_periodic η 0 0 x)
  have hmean : avg g = θ := by
    have hi : IntervalIntegrable (wave η 0 0) volume 0 1 :=
      (tangent_wave_cont η).intervalIntegrable 0 1
    have hθi : IntervalIntegrable (fun _ : ℝ => θ) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    change (∫ x in (0:ℝ)..1, θ + wave η 0 0 x) = θ
    rw [intervalIntegral.integral_add hθi hi, wave_mean,
      intervalIntegral.integral_const]
    simp
  refine ⟨g, hg, hmean, ?_⟩
  let A : ℝ → ℝ := fun s => η * Real.exp (-(4 * Real.pi^2) * s)
  let R : ℝ → ℝ := rate f (free H g)
  have hR : ∀ s : ℝ, 0 < s → R s < 0 ∧ |R s| ≤ L * A s := by
    intro s hs
    have hA : 0 < A s := mul_pos hη (Real.exp_pos _)
    have hexp : Real.exp (-(4 * Real.pi^2) * s) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hs.le
    have hAη : A s ≤ η := mul_le_of_le_one_right hη.le hexp
    have heq : free H g s = fun x => θ + wave (A s) 0 0 x := by
      funext x
      change H s (fun y => θ + wave η 0 0 y) x = _
      rw [heat_modes hH θ η 0 0 s hs.le x]
      simp only [heatWave, A, zero_mul]
    change avg (f ∘ free H g s) < 0 ∧ |avg (f ∘ free H g s)| ≤ L * A s
    rw [heq]
    exact tangent_wave_rate hb hf hI ht hA hAη
  have hae : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), 0 < s :=
    ae_restrict_mem measurableSet_Ioi
  have hm : AEStronglyMeasurable R (volume.restrict (Ioi (0:ℝ))) := by
    refine (hH.time g hg f hf.cont).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with s hs
    exact ite_eq_left hs.le
  have hmajor : Integrable (fun s => L * A s)
      (volume.restrict (Ioi (0:ℝ))) :=
    tangent_decay_integrable L η
  have hRi : Integrable R (volume.restrict (Ioi (0:ℝ))) := by
    refine hmajor.mono' hm ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_eq_abs]
    exact (hR s hs).2
  have hn : ∀ s ∈ Ioi (0:ℝ), 0 < -R s := by
    intro s hs
    exact neg_pos.mpr (hR s hs).1
  have hp : 0 < ∫ s in Ioi (0:ℝ), -R s := by
    exact tangent_integral_pos (u := fun s => -R s)
      (s := Ioi 0) (t := Ioi 0) measurableSet_Ioi hRi.neg
      (fun s hs => (hn s hs).le)
      isOpen_Ioi ⟨1, zero_lt_one⟩ (fun _ hx => hx) hn
  rw [integral_neg] at hp
  exact neg_pos.mp hp

end Dilation
