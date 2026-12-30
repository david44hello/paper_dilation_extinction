-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma test_of_unitData {g : Profile} (hg : UnitData g) : Test g := by
  refine ⟨hg.1, hg.2.2, 1, ?_⟩
  intro x
  rw [abs_of_nonneg (hg.2.1 x).1]
  exact (hg.2.1 x).2

private lemma measurable_comp_unitData {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    Measurable (f ∘ u) := by
  have hm : Measurable (fun x => (⟨u x, hu.2.1 x⟩ : Icc (0:ℝ) 1)) := by
    apply Measurable.subtype_mk
    exact hu.1
  exact hf.cont.domRestrict.measurable.comp hm

private lemma norm_avg_comp_le {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    ‖avg (f ∘ u)‖ ≤ L := by
  have hb : ‖∫ x in (0:ℝ)..1, f (u x)‖ ≤ L * |(1:ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [Real.norm_eq_abs]
    exact hf.size _ (hu.2.1 x)
  simpa [avg, Function.comp_def] using hb

private lemma interval_limit_of_bound {b : ℝ} (hb : 0 ≤ b) (L : ℝ)
    (F : ℕ → Profile) (u : Profile)
    (hm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 b)))
    (hbound : ∀ n, ∀ x ∈ Ioc (0:ℝ) b, ‖F n x‖ ≤ L)
    (hlim : ∀ x ∈ Ioc (0:ℝ) b, Tendsto (fun n => F n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ x in (0:ℝ)..b, F n x) atTop
      (𝓝 (∫ x in (0:ℝ)..b, u x)) := by
  simp only [intervalIntegral.integral_of_le hb]
  refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => L) hm ?_ ?_ ?_
  · exact (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => L) volume 0 b).1
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hbound n x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hlim x hx

private lemma heat_pointwise_limit {H : Heat} (hH : HeatTheory H)
    {h : Profile} (hh : UnitData h) (g : ℕ → Profile) (hg : ∀ n, UnitData (g n))
    (hw : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) →
      Tendsto (fun n => ∫ x in (0:ℝ)..1, w x * g n x)
        atTop (𝓝 (∫ x in (0:ℝ)..1, w x * h x)))
    (s : ℝ) (hs : 0 < s) (x : ℝ) :
    Tendsto (fun n => H s (g n) x) atTop (𝓝 (H s h x)) := by
  have heq : (fun n => H s (g n) x) =
      (fun n => avg (fun y => kernel s x y * g n y)) := by
    funext n
    exact hH.formula (g n) (test_of_unitData (hg n)) s hs x
  rw [heq, hH.formula h (test_of_unitData hh) s hs x]
  exact hw (kernel s x) (hH.regular s hs x)

theorem finite_rate_limit {H : Heat} (hH : HeatTheory H) {f h : Profile} {L : ℝ}
    (hf : Bounds f L) (hh : UnitData h) (g : ℕ → Profile) (hg : ∀ n, UnitData (g n))
    (hw : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) →
      Tendsto (fun n => ∫ x in (0:ℝ)..1, w x * g n x)
        atTop (𝓝 (∫ x in (0:ℝ)..1, w x * h x))) (S : ℝ) (hS : 0 < S) :
    Tendsto (fun n => ∫ s in (0:ℝ)..S, rate f (free H (g n)) s) atTop
      (𝓝 (∫ s in (0:ℝ)..S, rate f (free H h) s)) := by
  refine interval_limit_of_bound hS.le L
    (fun n => rate f (free H (g n))) (rate f (free H h)) ?_ ?_ ?_
  · intro n
    have hm := hH.time (g n) (hg n) f hf.cont
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ite_eq_left hs.1.le
  · intro n s hs
    exact norm_avg_comp_le hf (hH.data (g n) (hg n) s hs.1.le)
  · intro s hs
    have hs' : 0 < s := hs.1
    refine interval_limit_of_bound (zero_le_one : (0:ℝ) ≤ 1) L
      (fun n => f ∘ H s (g n)) (f ∘ H s h) ?_ ?_ ?_
    · intro n
      exact (measurable_comp_unitData hf
        (hH.data (g n) (hg n) s hs'.le)).aestronglyMeasurable
    · intro n x _
      rw [Real.norm_eq_abs]
      exact hf.size _ ((hH.data (g n) (hg n) s hs'.le).2.1 x)
    · intro x _
      have ht : Tendsto (fun n => H s (g n) x) atTop
          (𝓝[Icc 0 1] (H s h x)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨heat_pointwise_limit hH hh g hg hw s hs' x, ?_⟩
        exact Eventually.of_forall fun n =>
          (hH.data (g n) (hg n) s hs'.le).2.1 x
      exact (hf.cont (H s h x) ((hH.data h hh s hs'.le).2.1 x)).tendsto.comp ht

end Dilation
