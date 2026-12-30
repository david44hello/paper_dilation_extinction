-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

theorem bounds_of_smooth {f : Profile} (hc : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ L : ℝ, Bounds f L := by
  have hLip : ∃ K : NNReal, LipschitzOnWith K f (Icc (0 : ℝ) 1) := by
    exact hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨K, hK⟩ := hLip
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 (max M (K : ℝ)), ?_, hc.continuousOn, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hM x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x hx y hy
    have hxy : dist (f x) (f y) ≤ (K : ℝ) * dist x y := by
      apply hK.dist_le_mul <;> assumption
    rw [Real.dist_eq, Real.dist_eq] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

theorem avg_range {g : Profile} (hg : UnitData g) : avg g ∈ Icc (0:ℝ) 1 := by
  have hi : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi.1
  have hg' : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine h1.mono' hg.1.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.2.1 x).1]
      exact (hg.2.1 x).2
  unfold avg
  rw [intervalIntegral.integral_of_le zero_le_one]
  constructor
  · exact integral_nonneg fun x => (hg.2.1 x).1
  · calc
      (∫ x in Ioc (0 : ℝ) 1, g x) ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
        integral_mono hg' h1 (fun x => (hg.2.1 x).2)
      _ = 1 := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const]
        norm_num

private lemma interior_mvt {f : Profile} (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ c ∈ Ioo a b, deriv f c * (b - a) = f b - f a := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have hcont : ContinuousOn f (Icc a b) := hc.continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := by
    apply (hc.differentiableOn one_ne_zero).mono
    intro x hx
    exact hsub ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope f hab hcont hdiff
  refine ⟨c, hc', ?_⟩
  exact (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he

theorem below_tangent_of_second {f : Profile} {θ : ℝ} (hb : Bistable f θ)
    (hd : DifferentiableAt ℝ (deriv f) θ) (hn : deriv (deriv f) θ < 0) :
    ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ) := by
  have hs : ∀ᶠ c in 𝓝[≠] θ, slope (deriv f) θ c < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).eventually (Iio_mem_nhds hn)
  rw [eventually_nhdsWithin_iff] at hs
  have hinside : ∀ᶠ c in 𝓝 θ, c ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhds hb.inside.1 hb.inside.2
  have hlocal : ∀ᶠ c in 𝓝 θ, c ∈ Ioo (0 : ℝ) 1 ∧
      (c ≠ θ → slope (deriv f) θ c < 0) :=
    hinside.and hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hnear : ∀ c ∈ Ioo (θ - δ) (θ + δ), c ∈ Ioo (0 : ℝ) 1 ∧
      (c ≠ θ → slope (deriv f) θ c < 0) := by
    intro c hc
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  have hθ : θ ∈ Ioo (θ - δ) (θ + δ) := ⟨by linarith, by linarith⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
  intro hne
  change x ≠ θ at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, he⟩ :=
      interior_mvt hb.smooth (hnear x hx).1.1 hlt hb.inside.2
    have hcnear : c ∈ Ioo (θ - δ) (θ + δ) :=
      ⟨hx.1.trans hc.1, hc.2.trans hθ.2⟩
    have hneg := (hnear c hcnear).2 hc.2.ne
    rw [slope_def_field, div_neg_iff] at hneg
    have hdc : deriv f θ < deriv f c := by
      rcases hneg with h | h <;> linarith [h.1, h.2, hc.2]
    calc
      f x = deriv f c * (x - θ) := by
        rw [← neg_sub θ x, mul_neg, he, hb.root, zero_sub, neg_neg]
      _ < deriv f θ * (x - θ) :=
        mul_lt_mul_of_neg_right hdc (sub_neg.mpr hlt)
  · obtain ⟨c, hc, he⟩ :=
      interior_mvt hb.smooth hb.inside.1 hgt (hnear x hx).1.2
    have hcnear : c ∈ Ioo (θ - δ) (θ + δ) :=
      ⟨hθ.1.trans hc.1, hc.2.trans hx.2⟩
    have hneg := (hnear c hcnear).2 hc.1.ne'
    rw [slope_def_field, div_neg_iff] at hneg
    have hdc : deriv f c < deriv f θ := by
      rcases hneg with h | h <;> linarith [h.1, h.2, hc.1]
    rw [hb.root, sub_zero] at he
    calc
      f x = deriv f c * (x - θ) := he.symm
      _ < deriv f θ * (x - θ) :=
        mul_lt_mul_of_pos_right hdc (sub_pos.mpr hgt)

end Dilation
