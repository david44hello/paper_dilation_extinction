-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Tiles
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

theorem stripe_data {B : Set ℝ} (hb : IsTile B) : UnitData (stripe B) := by
  classical
  have hB : MeasurableSet B := by
    obtain ⟨F, hF⟩ := hb.2
    rw [hF]
    exact MeasurableSet.biUnion F.countable_toSet fun _ _ => measurableSet_Ico
  refine ⟨?_, ?_, ?_⟩
  · have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
    have hc : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
    exact (hc.indicator hB).comp hf
  · intro x
    by_cases hx : Int.fract x ∈ B <;> simp [stripe, hx]
  · intro x
    simp [stripe, Int.fract_add_one]

theorem nonempty_tile {B : Set ℝ} (hm : 0 < avg (stripe B)) : B.Nonempty := by
  by_contra hn
  have hz : stripe B = fun _ => 0 := by
    funext x
    have hx : Int.fract x ∉ B := fun h => hn ⟨_, h⟩
    simp [stripe, hx]
  simp [avg, hz] at hm

theorem tendsto_Phi {H : Heat} {f g : Profile} (h : Phi H f g < 0) :
    Tendsto (fun t => ∫ s in (0:ℝ)..t, rate f (free H g) s) atTop (𝓝 (Phi H f g)) := by
  unfold Phi at h ⊢
  have hi : IntegrableOn (rate f (free H g)) (Ioi (0 : ℝ)) := by
    by_contra hn
    exact h.ne (integral_undef hn)
  apply intervalIntegral_tendsto_integral_Ioi <;>
    first | exact hi | exact tendsto_id

end Dilation
