-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Expansion
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

theorem phi_integrable {H : Heat} {U : PeriodicFlow} {f g : Profile} {L θ : ℝ}
    (hH : HeatTheory H) (hf : Bounds f L) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hroot : f θ = 0) (hg : UnitData g) (hm : avg g = θ)
    (hsmall : Small H f)
    (hpde : ∀ P > 0, ∀ g, UnitData g → Mild H f g P (U P g)) :
    IntegrableOn (rate f (free H g)) (Ioi 0) := by
  obtain ⟨C, p₀, _hC, hp₀, hsmall⟩ := hsmall
  have hpoint (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
      |H s g x - θ| ≤ C * Real.exp (-s) := by
    have hlim :
        Tendsto (fun P : ℝ => C * Real.exp (-s) + 2 * (P^2 * L * s))
          (𝓝[>] (0 : ℝ)) (𝓝 (C * Real.exp (-s))) := by
      have hc : Continuous
          (fun P : ℝ => C * Real.exp (-s) + 2 * (P^2 * L * s)) := by
        fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hp₀] with P hP
    have hu := hpde P hP.1 g hg
    have hosc := (hsmall g hg P hP.1 hP.2.le (U P g) hu s hs).1 x
    have hclose := expansion_point_bound hH hf hu s hs x
    have hmean := (mean_expansion hH hf hg hu s hs).2
    rw [hm] at hmean
    rw [abs_le] at hclose hmean hosc ⊢
    constructor <;>
      linarith only [hclose.1, hclose.2, hmean.1, hmean.2, hosc.1, hosc.2]
  have hrate (s : ℝ) (hs : 0 ≤ s) :
      ‖rate f (free H g) s‖ ≤ L * (C * Real.exp (-s)) := by
    have hval (x : ℝ) :
        ‖(f ∘ H s g) x‖ ≤ L * (C * Real.exp (-s)) := by
      have hlip := hf.lip (H s g x) ((hH.data g hg s hs).2.1 x) θ hθ
      rw [hroot, sub_zero] at hlip
      rw [Real.norm_eq_abs]
      exact hlip.trans (mul_le_mul_of_nonneg_left (hpoint s hs x) hf.pos.le)
    change ‖∫ x in (0 : ℝ)..1, (f ∘ H s g) x‖ ≤ _
    calc
      _ ≤ L * (C * Real.exp (-s)) * |(1 : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x _
        exact hval x
      _ = _ := by simp
  have hexp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun s : ℝ => Real.exp ((-1 : ℝ) * s))
        (Ioi (0 : ℝ)) := by
      apply integrableOn_exp_mul_Ioi
      norm_num
    simpa using h
  unfold IntegrableOn at hexp ⊢
  refine ((hexp.const_mul C).const_mul L).mono' ?_ ?_
  · refine (hH.time g hg f hf.cont).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    exact ite_eq_left hs.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    exact hrate s hs.le

end Dilation
