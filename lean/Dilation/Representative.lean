-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem avg_congr_Ico {u v : Profile}
    (h : u =ᵐ[volume.restrict (Ico (0:ℝ) 1)] v) : avg u = avg v := by
  simp only [avg, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one),
    ← integral_Ico_eq_integral_Ioc]
  exact integral_congr_ae h

theorem kernel_representative {H : Heat} (hH : HeatTheory H) (g : Profile)
    (hg : AEMeasurable g volume) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    ∃ p : Profile, UnitData p ∧ avg p = avg g ∧
      p =ᵐ[volume.restrict (Ico (0:ℝ) 1)] g ∧ (∀ s > 0, ∀ x, H s p x = avg (fun y => kernel s x y * g y)) := by
  let p : Profile := fun x => min 1 (max 0 (hg.mk g (Int.fract x)))
  have hp : UnitData p := by
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable (fun x : ℝ => Int.fract x) := by
        unfold Int.fract
        fun_prop
      exact measurable_const.min (measurable_const.max (hg.measurable_mk.comp hm))
    · intro x
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · intro x
      simp only [p, Int.fract_add_one]
  have he : p =ᵐ[volume.restrict (Ico (0:ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae hg.ae_eq_mk] with x hx hxg
    dsimp [p]
    rw [Int.fract_eq_self.mpr hx, ← hxg, max_eq_right (hr x).1, min_eq_right (hr x).2]
  have ht : Test p := by
    refine ⟨hp.1, hp.2.2, 1, ?_⟩
    intro x
    rw [abs_of_nonneg (hp.2.1 x).1]
    exact (hp.2.1 x).2
  refine ⟨p, hp, avg_congr_Ico he, he, ?_⟩
  intro s hs x
  rw [hH.formula p ht s hs x]
  apply avg_congr_Ico
  filter_upwards [he] with y hy
  exact congrArg (fun z => kernel s x y * z) hy

theorem heat_representative {H : Heat} (hH : HeatTheory H) {g : Profile}
    (hg : LebesgueData g) :
    ∃ p : Profile, UnitData p ∧ avg p = avg g ∧ ∀ s > 0, H s p = H s g := by
  obtain ⟨p,hp,hm,_,he⟩ := kernel_representative hH g hg.1 hg.2.1
  refine ⟨p,hp,hm,?_⟩
  intro s hs
  funext x
  exact (he s hs x).trans (hH.ae_formula g hg s hs x).symm

theorem borel_representative {H : Heat} (hH : HeatTheory H) (f g : Profile)
    (hg : AEMeasurable g volume) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    ∃ p : Profile, UnitData p ∧ avg p = avg g ∧ Phi H f p = kernelPhi f g := by
  obtain ⟨p,hp,hm,_,he⟩ := kernel_representative hH g hg hr
  refine ⟨p,hp,hm,?_⟩
  unfold Phi kernelPhi
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change avg (fun x => f (H s p x)) =
    avg (fun x => f (avg (fun y => kernel s x y * g y)))
  simp_rw [he s hs]

end Dilation
