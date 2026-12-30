-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.HeatLift
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem planar_test {g : Profile} (hg : UnitData g) : Test g := by
  refine ⟨hg.1, hg.2.2, 1, fun x => ?_⟩
  rw [abs_of_nonneg (hg.2.1 x).1]
  exact (hg.2.1 x).2

private theorem planar_reaction_test {f g : Profile} {L : ℝ}
    (hf : Bounds f L) (hg : UnitData g) : Test (f ∘ g) := by
  refine ⟨?_, ?_, L, fun x => hf.size (g x) (hg.2.1 x)⟩
  · have hm : Measurable (fun x => (⟨g x, hg.2.1 x⟩ : Icc (0 : ℝ) 1)) := by
      apply Measurable.subtype_mk
      exact hg.1
    exact hf.cont.domRestrict.measurable.comp hm
  · intro x
    exact congrArg f (hg.2.2 x)

private theorem planar_admissible {N : ℕ} (i : Fin N) (P : ℝ)
    {g : Profile} (hg : UnitData g) : Admissible (lifted i P g) := by
  refine ⟨?_, fun x => hg.2.1 (x i / P)⟩
  have hc : Continuous (fun x : Space N => x i / P) := by
    fun_prop
  exact (hg.1.comp hc.measurable).aemeasurable

private theorem planar_time_change {k s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (A B : Profile) (hA : IntervalIntegrable A volume 0 s)
    (heq : ∀ r ∈ Ioc 0 s, B (k * r) = A r) :
    IntervalIntegrable B volume 0 (k * s) ∧
      (∫ t in (0 : ℝ)..(k * s), B t) = k * ∫ r in (0 : ℝ)..s, A r := by
  have hks : 0 ≤ k * s := mul_nonneg hk.le hs
  have hcancel (r : ℝ) : k⁻¹ * (k * r) = r := by
    rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hi : IntervalIntegrable (fun t => A (k⁻¹ * t)) volume 0 (k * s) := by
    simpa [div_eq_mul_inv, mul_comm] using
      hA.comp_mul_left (c := k⁻¹) (by finiteness)
  have he : (fun t => A (k⁻¹ * t)) =ᵐ[volume.restrict (Ioc 0 (k * s))] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hle : k⁻¹ * t ≤ s := by
      calc
        k⁻¹ * t ≤ k⁻¹ * (k * s) :=
          mul_le_mul_of_nonneg_left ht.2 (inv_pos.mpr hk).le
        _ = s := hcancel s
    have h := heq (k⁻¹ * t) ⟨mul_pos (inv_pos.mpr hk) ht.1, hle⟩
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at h
    exact h.symm
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hks] at hi ⊢
    exact (integrable_congr he).mp hi
  · calc
      (∫ t in (0 : ℝ)..(k * s), B t) =
          ∫ t in (0 : ℝ)..(k * s), A (k⁻¹ * t) := by
            rw [intervalIntegral.integral_of_le hks,
              intervalIntegral.integral_of_le hks]
            exact integral_congr_ae he.symm
      _ = k * ∫ r in (0 : ℝ)..s, A r := by
        rw [intervalIntegral.integral_comp_mul_left] <;>
          simp [hk.ne', smul_eq_mul]

theorem CauchyTheory.planar {N : ℕ} {f : Profile} {H : Heat}
    {U : PeriodicFlow} {F : Evolution N} (pde : CauchyTheory f H U F)
    {L : ℝ} (hf : Bounds f L) (i : Fin N) (P : ℝ) (hp : 0 < P)
    (g : Profile) (hg : UnitData g) (s : ℝ) (hs : 0 ≤ s) (x : Space N) :
    F (lifted i P g) (P^2*s) x = U P g s (x i / P) := by
  have hd := pde.source P hp g hg
  have hp2 : 0 < P ^ 2 := pow_pos hp 2
  have hdata : ∀ r ≥ 0, UnitData (U P g r) := by
    intro r hr
    rcases hr.eq_or_lt with he | hlt
    · rw [← he, hd.initial]
      exact hg
    · exact hd.data r hlt
  let v : ℝ → State N := fun t => lifted i P (U P g (t / P ^ 2))
  have hv (r : ℝ) : v (P ^ 2 * r) = lifted i P (U P g r) := by
    have hc : P ^ 2 * r / P ^ 2 = r :=
      (div_eq_iff hp2.ne').2 (mul_comm _ _)
    simp only [v, hc]
  have hsol : Solves f (lifted i P g) v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [v, zero_div, hd.initial]
    · intro t ht
      exact planar_admissible i P (hdata _ (div_nonneg ht hp2.le))
    · let q : ℝ × Space N → ℝ × ℝ :=
        fun z => (z.1 / P ^ 2, z.2 i / P)
      have hq : Continuous q := by
        unfold q
        fun_prop
      have hm : MapsTo q (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) := by
        intro z hz
        exact ⟨div_pos hz.1 hp2, mem_univ _⟩
      exact (pde.continuous P hp g hg).comp hq.continuousOn hm
    · intro t ht y
      obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ t = P ^ 2 * r := by
        refine ⟨t / P ^ 2, div_pos ht hp2, ?_⟩
        rw [mul_comm (P ^ 2), div_mul_cancel₀ _ hp2.ne']
      have hpoint := hd.point 0 le_rfl r hr.le (y i / P)
      simp only [zero_add, hd.initial] at hpoint
      let A : Profile := fun u => H (r - u) (f ∘ U P g u) (y i / P)
      let B : Profile := fun u => diffuse (P ^ 2 * r - u) (f ∘ v u) y
      have hBA : ∀ u ∈ Ioc 0 r, B (P ^ 2 * u) = A u := by
        intro u hu
        dsimp only [B, A]
        rw [hv u, ← mul_sub]
        exact heat_lift pde.heat i hp
          (planar_reaction_test hf (hd.data u hu.1))
          (sub_nonneg.mpr hu.2) y
      obtain ⟨hB, hI⟩ := planar_time_change hp2 hr.le A B hpoint.1 hBA
      refine ⟨hB, ?_⟩
      change v (P ^ 2 * r) y = diffuse (P ^ 2 * r) (lifted i P g) y +
        ∫ u in (0 : ℝ)..(P ^ 2 * r), B u
      rw [hv r, heat_lift pde.heat i hp (planar_test hg) hr.le y, hI]
      exact hpoint.2
  have huniq := pde.unique (lifted i P g) (planar_admissible i P hg)
    v hsol (P ^ 2 * s) (mul_nonneg hp2.le hs)
  exact (congrFun huniq x).symm.trans (congrFun (hv s) x)

end Dilation
