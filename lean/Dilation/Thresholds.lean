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

private lemma gap_between (U V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) {x y : ℝ} (hxy : x < y)
    (hx : x ∈ U) (hy : y ∈ V) :
    ∃ z : ℝ, x < z ∧ z < y ∧ z ∉ U ∧ z ∉ V := by
  by_contra h
  have hcover : Icc x y ⊆ U ∪ V := by
    intro z hz
    by_cases hu : z ∈ U
    · exact Or.inl hu
    by_cases hv : z ∈ V
    · exact Or.inr hv
    have hxz : x < z := lt_of_le_of_ne hz.1 (by
      intro heq
      subst z
      exact hu hx)
    have hzy : z < y := lt_of_le_of_ne hz.2 (by
      intro heq
      subst z
      exact hv hy)
    exact (h ⟨z, hxz, hzy, hu, hv⟩).elim
  have hc : IsPreconnected (Icc x y) := isPreconnected_Icc
  obtain ⟨z, hz⟩ := hc U V hU hV hcover
    ⟨x, ⟨le_rfl, hxy.le⟩, hx⟩
    ⟨y, ⟨hxy.le, le_rfl⟩, hy⟩
  exact Set.disjoint_left.mp hd hz.2.1 hz.2.2

/-- Each of the three gaps contains a threshold scale. -/
theorem three_gaps (E I : Set ℝ) (hE : IsOpen E) (hI : IsOpen I)
    (hd : Disjoint E I) (hs : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ E)
    (hl : ∀ᶠ x in atTop, x ∈ I) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (haI : a ∈ I) (hbE : b ∈ E) :
    ∃ r s t : ℝ, 0 < r ∧ r < a ∧ a < s ∧ s < b ∧ b < t ∧
      r ∉ E ∧ r ∉ I ∧ s ∉ E ∧ s ∉ I ∧ t ∉ E ∧ t ∉ I := by
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 a :=
    Ioo_mem_nhdsGT ha
  obtain ⟨x, hxE, hx⟩ := (hs.and hsmall).exists
  obtain ⟨y, hyI, hby⟩ := (hl.and (eventually_gt_atTop b)).exists
  obtain ⟨r, hxr, hra, hrE, hrI⟩ :=
    gap_between E I hE hI hd hx.2 hxE haI
  obtain ⟨s, has, hsb, hsI, hsE⟩ :=
    gap_between I E hI hE hd.symm hab haI hbE
  obtain ⟨t, hbt, _, htE, htI⟩ :=
    gap_between E I hE hI hd hby hbE hyI
  exact ⟨r, s, t, lt_trans hx.1 hxr, hra, has, hsb, hbt,
    hrE, hrI, hsE, hsI, htE, htI⟩

end Dilation
