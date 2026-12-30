-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Representative
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem ae_snd_Ioc_zero (s : ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc (0:ℝ) 1)).prod
      (volume.restrict (Ioc (0:ℝ) s))), z.2 ∈ Ioc (0:ℝ) s := by
  rw [ae_iff]
  have hsub : {z : ℝ × ℝ | z.2 ∉ Ioc (0:ℝ) s} ⊆
      (univ : Set ℝ) ×ˢ (Ioc (0:ℝ) s)ᶜ := by
    intro z hz
    exact ⟨mem_univ _, hz⟩
  apply measure_mono_null hsub
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl]
  simp

theorem replace_zero {H : Heat} (hH : HeatTheory H) {f g : Profile}
    {P : ℝ} {U : ℝ → Profile} (hg : LebesgueData g) (hu : Duhamel H f g P U) :
    ∃ (p : Profile) (V : ℝ → Profile), UnitData p ∧ avg p = avg g ∧
      (∀ s > 0, H s p = H s g) ∧ Duhamel H f p P V ∧ (∀ s > 0, V s = U s) := by
  obtain ⟨p, hp, hm, hheat⟩ := heat_representative hH hg
  let V : ℝ → Profile := fun t => if t = 0 then p else U t
  have hV0 : V 0 = p := by simp [V]
  have hV : ∀ t > 0, V t = U t := by
    intro t ht
    simp [V, ht.ne']
  refine ⟨p, V, hp, hm, hheat, ?_, hV⟩
  refine ⟨hV0, ?_, ?_, ?_⟩
  · intro s hs
    rw [hV s hs]
    exact hu.data s hs
  · intro t ht s hs x
    obtain ⟨hint, heq⟩ := hu.point t ht s hs x
    have hcongr :
        (fun r => H (s-r) (f ∘ V (t+r)) x) =ᵐ[volume.restrict (Ioc (0:ℝ) s)]
        (fun r => H (s-r) (f ∘ U (t+r)) x) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      apply Filter.Eventually.of_forall
      intro r hr
      simp only [hV (t+r) (add_pos_of_nonneg_of_pos ht hr.1)]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hint ⊢
      exact Integrable.congr hint hcongr.symm
    · rcases eq_or_lt_of_le hs with hs0 | hspos
      · subst s
        simp [hH.initial]
      · have hstart : H s (V t) = H s (U t) := by
          rcases eq_or_lt_of_le ht with ht0 | htpos
          · subst t
            rw [hV0, hu.initial, hheat s hspos]
          · rw [hV t htpos]
        rw [hV (t+s) (add_pos_of_nonneg_of_pos ht hspos), hstart,
          intervalIntegral.integral_of_le hs, integral_congr_ae hcongr]
        rw [intervalIntegral.integral_of_le hs] at heq
        exact heq
  · intro t ht s hs
    refine Integrable.congr (hu.joint t ht s hs) ?_
    filter_upwards [ae_snd_Ioc_zero s] with z hz
    simp only [hV (t+z.2) (add_pos_of_nonneg_of_pos ht hz.1)]

end Dilation
