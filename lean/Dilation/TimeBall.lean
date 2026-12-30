-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

theorem ball_after {N : ℕ} {θ : ℝ} {f : Profile} {F : Evolution N} {H : Heat}
    {U : PeriodicFlow} (pde : CauchyTheory f H U F) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (aw : LargeBall θ F) (α : ℝ) (hα : α ∈ Ioo θ 1) :
    ∃ R > 0, ∀ a, Admissible a → ∀ T ≥ 0,
      (∀ x, ‖x‖ ≤ R → α ≤ F a T x) → Invades (F a) := by
  obtain ⟨R, hR, hinv⟩ := aw α hα
  refine ⟨R, hR, ?_⟩
  let B : Set (Space N) := {x | (∑ j, (x j)^2) < R^2}
  have hcont : Continuous (fun x : Space N => ∑ j, (x j)^2) := by
    fun_prop
  have hB : MeasurableSet B := by
    exact (isOpen_lt hcont
      (show Continuous (fun _ : Space N => R^2) from continuous_const)).measurableSet
  have hb : Admissible (ballData (N := N) α R) := by
    change Admissible (B.indicator (fun _ => α))
    refine ⟨(measurable_const.indicator hB).aemeasurable, ?_⟩
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact ⟨(hθ.1.trans hα.1).le, hα.2.le⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hnorm : ∀ x ∈ B, ‖x‖ ≤ R := by
    intro x hx
    change (∑ j, (x j)^2) < R^2 at hx
    rw [pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs]
    have hi : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (f := fun j : Fin N => (x j)^2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    apply le_of_not_gt
    intro hgt
    have hsq : R^2 ≤ (x i)^2 := by
      calc
        R^2 ≤ |x i|^2 := by
          simpa only [pow_two] using mul_self_le_mul_self hR.le hgt.le
        _ = (x i)^2 := sq_abs _
    exact (not_lt_of_ge hsq) (hi.trans_lt hx)
  intro a ha T hT hlarge
  have hdata := (pde.solves a ha).2.1
  have hinit : ballData α R ≤ F a T := by
    intro x
    change B.indicator (fun _ => α) x ≤ F a T x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact hlarge x (hnorm x hx)
    · rw [Set.indicator_of_notMem hx]
      exact ((hdata T hT).2 x).1
  have hcomp := pde.fromTime a (ballData α R) ha hb T hT hinit
  intro r hr ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hinv r hr ε hε)
  refine eventually_atTop.2 ⟨T + max 0 s, ?_⟩
  intro t ht x hx
  have hshift : max 0 s ≤ t - T := by linarith
  have ht0 : 0 ≤ t - T := (le_max_left _ _).trans hshift
  have hts : s ≤ t - T := (le_max_right _ _).trans hshift
  have ht' : 0 ≤ t := by linarith
  have hle := hcomp (t - T) ht0 x
  rw [show T + (t - T) = t by ring] at hle
  have hlower := (abs_lt.mp (hs (t - T) hts x hx)).1
  have hupper := ((hdata t ht').2 x).2
  apply abs_lt.mpr
  constructor <;> linarith

end Dilation
