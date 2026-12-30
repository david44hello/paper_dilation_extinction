-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Period
public import Dilation.Scales
public import Dilation.TilesData
public import Dilation.WeakLimit
public import Dilation.Perturb
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

/-- Select a single periodic indicator at the two scales. We can first
choose a finite observation time and then approximate an increased
density. This only needs dominated convergence on a finite interval. -/
theorem opposite_sides {H : Heat} {f : Profile} {U : PeriodicFlow}
    {θ L : ℝ} (hH : HeatTheory H) (hb : Bistable f θ) (hf : Bounds f L)
    (hpde : ∀ P > 0, ∀ g, UnitData g → Mild H f g P (U P g))
    {g : Profile} (hg : UnitData g) (hm : avg g = θ) (hneg : Phi H f g < 0) :
    ∃ B : Set ℝ, IsTile B ∧ B.Nonempty ∧
    ∃ a b s t lo hi : ℝ, 0 < a ∧ a < b ∧ 0 < s ∧ 0 < t ∧ lo < θ ∧ θ < hi ∧
      (∀ x, hi ≤ U a (stripe B) s x) ∧ (∀ x, U b (stripe B) t x ≤ lo) := by
  obtain ⟨C, p₀, hC, hp, small⟩ := small_period_borel hH hb.smooth
  let R := fun t => ∫ s in (0:ℝ)..t, rate f (free H g) s
  have hlim : Tendsto R atTop (𝓝 (- -Phi H f g)) := by
    rw [neg_neg]
    exact tendsto_Phi hneg
  obtain ⟨b, a, t, s, ε, ha, hab, hb₀, ht, hs, he, hed, hdown, hup⟩ :=
    choose_scales hC hf.pos (neg_pos.mpr hneg) hp (sub_pos.mpr hb.inside.2) R hlim
  have hb' := ha.trans hab
  obtain ⟨h, hh, hm', hrate⟩ := raise_density hH hf hg hm he hed ht
  obtain ⟨B, htiled, hmass, hweak⟩ := approx_tiles h hh.1 hh.2.1
  have hdata := fun n => stripe_data (htiled n)
  let J := fun p => ∫ r in (0:ℝ)..t, rate f (free H p) r
  let error := C * b^4 * t^2 + C * Real.exp (-t)
  have hJ : Tendsto (fun n => J (stripe (B n))) atTop (𝓝 (J h)) :=
    finite_rate_limit hH hf hh _ hdata hweak t ht
  have hstrict : ε + b^2 * J h + error < 0 := by
    change J h ≤ R t + L * ε * t at hrate
    dsimp [error]
    linarith [mul_le_mul_of_nonneg_left hrate (sq_nonneg b)]
  have hlim' : Tendsto (fun n => ε + b^2 * J (stripe (B n)) + error)
      atTop (𝓝 (ε + b^2 * J h + error)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hJ)).add tendsto_const_nhds
  obtain ⟨n, hn⟩ := (hlim'.eventually (gt_mem_nhds hstrict)).exists
  let p := stripe (B n)
  have hm₀ : avg p = θ + ε := (hmass n).trans hm'
  have hpos : 0 < avg p := hm₀.symm ▸ add_pos hb.inside.1 he
  have hd : UnitData p := hdata n
  have hu := hpde a ha p hd
  have hv := hpde b hb' p hd
  obtain ⟨hu₁, _⟩ := small p hd a ha (hab.le.trans hb₀) _ hu s hs.le
  obtain ⟨hv₁, hv₂⟩ := small p hd b hb' hb₀ _ hv t ht.le
  have hu₂ := (mean_expansion hH hf hd hu s hs.le).2
  refine ⟨B n, htiled n, nonempty_tile hpos, a, b, s, t,
    avg (U b p t) + C * Real.exp (-t), avg (U a p s) - C * Real.exp (-s),
    ha, hab, hs, ht, ?_, ?_, ?_, ?_⟩
  · change ε + b^2 * J p + error < 0 at hn
    change |avg (U b p t) - avg p - b^2 * J p| ≤ _ at hv₂
    dsimp [error] at hn
    linarith only [hn, hm₀, (abs_le.mp hv₂).2]
  · linarith only [hup, hm₀, (abs_le.mp hu₂).1]
  · intro x
    change _ ≤ U a p s x
    linarith only [(abs_le.mp (hu₁ x)).1]
  · intro x
    change U b p t x ≤ _
    linarith only [(abs_le.mp (hv₁ x)).2]

end Dilation
