-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Bounds
public import Dilation.Expansion
public import Dilation.Mixing
public import Dilation.Decay
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

/-- Lemma 3.1. The constants are uniform in the measurable profile.
One unit of heat evolution contracts fluctuations. Reapplying the
estimate on successive translated intervals gives the exponential bound. -/
theorem small_period_borel {H : Heat} (hH : HeatTheory H) {f : Profile}
    (hc : ContDiffOn ℝ 1 f (Icc 0 1)) : Small H f := by
  obtain ⟨L, hf⟩ := bounds_of_smooth hc
  have hL := hf.pos
  refine ⟨max 4 (L^2), Real.sqrt (1/(16*L)), by positivity, by positivity, ?_⟩
  intro g hg P hP hp U hu s hs
  have hpl : P^2 * L ≤ 1/16 := by
    have h := pow_le_pow_left₀ hP.le hp 2
    rw [Real.sq_sqrt (by positivity)] at h
    have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 16*L)).mp h
    nlinarith
  constructor
  · let V := fun r x => U r x - avg (U r)
    have hv : ∀ t ≥ 0, ∀ x, |V t x| ≤ 1 := by
      intro t ht x
      have hx := (hu.data t ht).2.1 x
      have ha := avg_range (hu.data t ht)
      dsimp [V]
      exact abs_le.mpr ⟨by linarith [ha.2, hx.1], by linarith [ha.1, hx.2]⟩
    intro x
    exact (decay_of_restart V hv (unit_restart hH hf hu hpl) s hs x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (mean_expansion hH hf hg hu s hs).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity))

end Dilation
