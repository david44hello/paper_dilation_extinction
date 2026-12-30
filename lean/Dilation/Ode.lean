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

private lemma ode_slope {f y : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt y (f (y t)) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∃ c ∈ Ioo s t, f (y c) = (y t - y s) / (t - s) := by
  have hc : ContinuousOn y (Icc s t) := by
    intro r hr
    exact (hd r (hs.trans hr.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ y (Ioo s t) := by
    intro r hr
    exact (hd r (hs.trans hr.1.le)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hcm, hce⟩ := exists_deriv_eq_slope y hst hc hdiff
  exact ⟨c, hcm, (hd c (hs.trans hcm.1.le)).deriv.symm.trans hce⟩

private lemma ode_last_hit {y : ℝ → ℝ} {s t b : ℝ}
    (hc : ∀ r ≥ 0, ContinuousAt y r)
    (hs : 0 ≤ s) (hst : s ≤ t) (hsb : y s < b) (hbt : b < y t) :
    ∃ u ∈ Icc s t, y u = b ∧ ∀ v ∈ Ioc u t, b < y v := by
  have hcont : ContinuousOn y (Icc s t) := by
    intro r hr
    exact (hc r (hs.trans hr.1)).continuousWithinAt
  let g : ℝ → ℝ := fun r => y (max r 0)
  have hg : Continuous g := by
    let m : ℝ → ℝ := fun r => max r 0
    have hm : Continuous m := by
      unfold m
      fun_prop
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hmr : ContinuousAt m r := hm.continuousAt
    have hym : ContinuousAt y (m r) := hc (m r) (le_max_right r 0)
    exact hym.comp hmr
  have heq (r : ℝ) (hr : r ∈ Icc s t) : g r = y r := by
    simp only [g, max_eq_left (hs.trans hr.1)]
  let K : Set ℝ := Icc s t ∩ {r | g r = b}
  have hclosed : IsClosed {r | g r = b} :=
    isClosed_eq hg continuous_const
  have hK : IsCompact K :=
    (isCompact_Icc : IsCompact (Icc s t)).of_isClosed_subset
      (isClosed_Icc.inter hclosed) inter_subset_left
  obtain ⟨r, hr, hrb⟩ := intermediate_value_Icc hst hcont
    (show b ∈ Icc (y s) (y t) from ⟨hsb.le, hbt.le⟩)
  have hne : K.Nonempty := ⟨r, hr, (heq r hr).trans hrb⟩
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
  have hub : y u = b := (heq u hu.1).symm.trans hu.2
  refine ⟨u, hu.1, hub, ?_⟩
  intro v hv
  by_contra! hvb
  have hsv : s ≤ v := hu.1.1.trans hv.1.le
  have hcv : ContinuousOn y (Icc v t) :=
    hcont.mono (Icc_subset_Icc hsv le_rfl)
  obtain ⟨w, hw, hwb⟩ := intermediate_value_Icc hv.2 hcv
    (show b ∈ Icc (y v) (y t) from ⟨hvb, hbt.le⟩)
  have hw' : w ∈ Icc s t := ⟨hsv.trans hw.1, hw.2⟩
  have hwK : w ∈ K := ⟨hw', (heq w hw').trans hwb⟩
  have hwu : w ≤ u := hmax hwK
  exact (hv.1.trans_le hw.1).not_ge hwu

private lemma ode_barrier {f y : ℝ → ℝ} {θ : ℝ}
    (hn : ∀ x ∈ Ioo 0 θ, f x < 0)
    (hy : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t ≥ 0, HasDerivAt y (f (y t)) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hsθ : y s < θ) :
    y t ≤ y s := by
  by_contra! hlt
  obtain ⟨b, hsb, hb⟩ := exists_between (lt_min hsθ hlt)
  have hbθ : b < θ := hb.trans_le (min_le_left _ _)
  have hbt : b < y t := hb.trans_le (min_le_right _ _)
  have hc : ∀ r ≥ 0, ContinuousAt y r :=
    fun r hr => (hd r hr).continuousAt
  obtain ⟨u, hu, hub, hpost⟩ := ode_last_hit hc hs hst hsb hbt
  have hu0 : 0 ≤ u := hs.trans hu.1
  have hut : u < t := lt_of_le_of_ne hu.2 (by
    intro he
    exact hbt.ne (hub.symm.trans (congrArg y he)))
  have hyu : y u ∈ Ioo (0 : ℝ) θ := by
    rw [hub]
    exact ⟨(hy s hs).1.trans_lt hsb, hbθ⟩
  have hloc : y ⁻¹' Ioo (0 : ℝ) θ ∈ 𝓝 u :=
    (hc u hu0) (isOpen_Ioo.mem_nhds hyu)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let v := min t (u + δ)
  have huv : u < v := lt_min hut (by linarith)
  have hvt : v ≤ t := min_le_left _ _
  have hvδ : v ≤ u + δ := min_le_right _ _
  have hbv : b < y v := hpost v ⟨huv, hvt⟩
  obtain ⟨c, hcm, hce⟩ := ode_slope hd hu0 huv
  have hcb : c ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcm.1)]
    linarith [hcm.2]
  have hneg : f (y c) < 0 := hn (y c) (hball hcb)
  have hpos : 0 < f (y c) := by
    rw [hce]
    exact div_pos (sub_pos.mpr (hub.trans_lt hbv)) (sub_pos.mpr huv)
  exact hneg.not_ge hpos.le

private lemma ode_tendsto_zero {f y : ℝ → ℝ} {θ : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hn : ∀ x ∈ Ioo 0 θ, f x < 0)
    (hy : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t ≥ 0, HasDerivAt y (f (y t)) t)
    (ha : y 0 < θ) :
    Tendsto y atTop (𝓝 0) := by
  have upper (t : ℝ) (ht : 0 ≤ t) : y t ≤ y 0 :=
    ode_barrier hn hy hd le_rfl ht ha
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hex : ∃ t : ℝ, 0 ≤ t ∧ y t < ε := by
    by_contra hnone
    have hlow (t : ℝ) (ht : 0 ≤ t) : ε ≤ y t :=
      le_of_not_gt fun hlt => hnone ⟨t, ht, hlt⟩
    have h0 : ε ≤ y 0 := hlow 0 le_rfl
    have hsub : Icc ε (y 0) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc hε.le (ha.trans hθ.2).le
    have hne : (Icc ε (y 0)).Nonempty := ⟨ε, le_rfl, h0⟩
    obtain ⟨x, hx, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne (hf.mono hsub)
    have hfx : f x < 0 :=
      hn x ⟨hε.trans_le hx.1, hx.2.trans_lt ha⟩
    have hpos : 0 < -f x := neg_pos.mpr hfx
    let T := y 0 / (-f x)
    have hT : 0 < T := div_pos (hε.trans_le h0) hpos
    obtain ⟨c, hcm, hce⟩ := ode_slope hd le_rfl hT
    have hyc : y c ∈ Icc ε (y 0) :=
      ⟨hlow c hcm.1.le, upper c hcm.1.le⟩
    have hle : f (y c) ≤ f x := hmax hyc
    rw [sub_zero] at hce
    have hbound : (y T - y 0) / T ≤ f x := hce.symm.le.trans hle
    have hineq := (div_le_iff₀ hT).mp hbound
    have hprod : T * (-f x) = y 0 := div_mul_cancel₀ _ hpos.ne'
    rw [mul_neg, mul_comm] at hprod
    linarith only [hprod, hineq, hlow T hT.le, hε]
  obtain ⟨s, hs, hsmall⟩ := hex
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy t (hs.trans ht)).1]
  exact (ode_barrier hn hy hd hs ht ((upper s hs).trans_lt ha)).trans_lt hsmall

theorem scalar_limits {f y : ℝ → ℝ} {θ : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hn : ∀ x ∈ Ioo 0 θ, f x < 0) (hp : ∀ x ∈ Ioo θ 1, 0 < f x)
    (hy : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t ≥ 0, HasDerivAt y (f (y t)) t) :
    (y 0 < θ → Tendsto y atTop (𝓝 0)) ∧ (θ < y 0 → Tendsto y atTop (𝓝 1)) := by
  constructor
  · exact ode_tendsto_zero hf hθ hn hy hd
  intro ha
  let F : ℝ → ℝ := fun x => -f (1 - x)
  let Y : ℝ → ℝ := fun t => 1 - y t
  have hmaps : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hF : ContinuousOn F (Icc 0 1) := by
    have hc : Continuous (fun x : ℝ => 1 - x) := by fun_prop
    exact (hf.comp hc.continuousOn hmaps).neg
  have hθ' : 1 - θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hθ.2, sub_lt_self _ hθ.1⟩
  have hn' : ∀ x ∈ Ioo 0 (1 - θ), F x < 0 := by
    intro x hx
    have hx' : 1 - x ∈ Ioo θ 1 :=
      ⟨by linarith [hx.2], sub_lt_self _ hx.1⟩
    change -f (1 - x) < 0
    linarith [hp (1 - x) hx']
  have hy' : ∀ t ≥ 0, Y t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    exact hmaps (hy t ht)
  have hd' : ∀ t ≥ 0, HasDerivAt Y (F (Y t)) t := by
    intro t ht
    change HasDerivAt (fun r => 1 - y r) (-f (1 - (1 - y t))) t
    rw [sub_sub_cancel]
    exact (hd t ht).const_sub (1 : ℝ)
  have ha' : Y 0 < 1 - θ := by
    change 1 - y 0 < 1 - θ
    linarith
  have hlim : Tendsto (fun t => 1 - y t) atTop (𝓝 0) :=
    ode_tendsto_zero hF hθ' hn' hy' hd' ha'
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hres : Tendsto (fun t => 1 - (1 - y t)) atTop (𝓝 (1 - (0 : ℝ))) :=
    hconst.sub hlim
  simpa only [sub_sub_cancel, sub_zero] using hres

end Dilation
