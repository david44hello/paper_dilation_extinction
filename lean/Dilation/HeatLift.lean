-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem normalWeight_mass {H : Heat} (hH : HeatTheory H) :
    (∫ z : ℝ, normalWeight z) = 1 := by
  have hone : Test (fun _ => 1) := by
    refine ⟨measurable_const, fun _ => rfl, 1, ?_⟩
    intro x
    simp
  have h := hH.markov _ hone 1 0 (by intro x; simp) 1 zero_le_one 0
  have heq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [hH.convolution _ hone 1 zero_lt_one 0] at heq
  simpa only [mul_one] using heq

theorem heat_lift {N : ℕ} {H : Heat} (hH : HeatTheory H)
    (i : Fin N) {P : ℝ} (hp : 0 < P) {g : Profile} (hg : Test g)
    {s : ℝ} (hs : 0 ≤ s) (x : Space N) :
    diffuse (P^2*s) (lifted i P g) x = H s g (x i / P) := by
  rcases hs.eq_or_lt with rfl | hspos
  · simp [diffuse, hH.initial, lifted]
  have ht : P ^ 2 * s ≠ 0 := (mul_pos (pow_pos hp 2) hspos).ne'
  have hscale (y : ℝ) :
      (x i + Real.sqrt (P ^ 2 * s) * y) / P =
        x i / P + Real.sqrt s * y := by
    rw [Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hp.le]
    field_simp
  let F : Fin N → ℝ → ℝ := fun j z =>
    normalWeight z * (if j = i then g (x i / P + Real.sqrt s * z) else 1)
  have hmass := normalWeight_mass hH
  rw [diffuse, ite_eq_right ht, hH.convolution g hg s hspos]
  calc
    _ = ∫ z : Space N, ∏ j, F j (z j) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.mem_univ, ite_true, lifted, hscale]
    _ = ∏ j, ∫ y : ℝ, F j y := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin N => (volume : Measure ℝ)) F
    _ = ∫ z : ℝ, normalWeight z * g (x i / P + Real.sqrt s * z) := by
      rw [Finset.prod_eq_single i]
      · simp [F]
      · intro j _ hji
        simpa only [F, ite_eq_right hji, mul_one] using hmass
      · simp

end Dilation
