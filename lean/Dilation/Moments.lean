-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private def modeCos (n : ℤ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * (2 * Real.pi) * x)

private def modeDC (n : ℤ) : ℝ :=
  if n = 0 then 1 else 0

private lemma modeCos_zero (x : ℝ) : modeCos 0 x = 1 := by
  simp [modeCos]

private lemma wave_eq (a b c x : ℝ) :
    wave a b c x =
      a * modeCos 1 x + b * modeCos 2 x + c * modeCos 3 x := by
  have h₂ : (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi := by ring
  have h₃ : (3 : ℝ) * (2 * Real.pi) = 6 * Real.pi := by ring
  norm_num [wave, modeCos, h₂, h₃]

private lemma modeCos_mean (n : ℤ) :
    (∫ x : ℝ in (0:ℝ)..1, modeCos n x) = modeDC n := by
  by_cases hn : n = 0
  · subst n
    simp [modeCos_zero, modeDC, intervalIntegral.integral_const]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hne : (n : ℝ) * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero hn' (by positivity)
  have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) =
        ((n * 2 : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (n * 2)
  unfold modeDC
  rw [ite_eq_right hn]
  unfold modeCos
  rw [intervalIntegral.integral_comp_mul_left, integral_cos]
  · simp [hs]
  · exact hne

private lemma modeCos_mul (m n : ℤ) (x : ℝ) :
    modeCos m x * modeCos n x =
      (1 / 2 : ℝ) * (modeCos (m + n) x + modeCos (m - n) x) := by
  unfold modeCos
  rw [Int.cast_add, Int.cast_sub, add_mul, add_mul, sub_mul, sub_mul,
    Real.cos_add, Real.cos_sub]
  ring

private def modePair (m n : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (modeDC (m + n) + modeDC (m - n))

private lemma modeCos_pair_mean (m n : ℤ) :
    (∫ x : ℝ in (0:ℝ)..1, modeCos m x * modeCos n x) =
      modePair m n := by
  simp_rw [modeCos_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · rw [modeCos_mean, modeCos_mean]
    rfl
  all_goals
    apply Continuous.intervalIntegrable
    unfold modeCos
    fun_prop

theorem wave_mean (a b c : ℝ) : (∫ x : ℝ in (0:ℝ)..1, wave a b c x) = 0 := by
  simp_rw [wave_eq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, modeCos_mean]
    norm_num [modeDC]
  all_goals
    apply Continuous.intervalIntegrable
    unfold modeCos
    fun_prop

private lemma modeCos_wave_mean (n : ℤ) (a b c : ℝ) :
    (∫ x : ℝ in (0:ℝ)..1, modeCos n x * wave a b c x) =
      a * modePair 1 n + b * modePair 2 n + c * modePair 3 n := by
  have h (x : ℝ) :
      modeCos n x * wave a b c x =
        a * (modeCos 1 x * modeCos n x) +
        b * (modeCos 2 x * modeCos n x) +
        c * (modeCos 3 x * modeCos n x) := by
    rw [wave_eq]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, modeCos_pair_mean]
  all_goals
    apply Continuous.intervalIntegrable
    unfold modeCos
    fun_prop

private lemma wave_sq (a b c x : ℝ) :
    wave a b c x ^ 2 =
      (a^2 + b^2 + c^2) / 2 +
      (a*b + b*c) * modeCos 1 x +
      (a^2 / 2 + a*c) * modeCos 2 x +
      a*b * modeCos 3 x +
      (b^2 / 2 + a*c) * modeCos 4 x +
      b*c * modeCos 5 x +
      (c^2 / 2) * modeCos 6 x := by
  calc
    _ = a^2 * (modeCos 1 x * modeCos 1 x) +
        b^2 * (modeCos 2 x * modeCos 2 x) +
        c^2 * (modeCos 3 x * modeCos 3 x) +
        2*a*b * (modeCos 2 x * modeCos 1 x) +
        2*a*c * (modeCos 3 x * modeCos 1 x) +
        2*b*c * (modeCos 3 x * modeCos 2 x) := by
          rw [wave_eq]
          ring
    _ = _ := by
      norm_num [modeCos_mul, modeCos_zero]
      ring

set_option maxHeartbeats 800000 in
private lemma poly_wave_mean (a b c u v w r s t z : ℝ) :
    (∫ x : ℝ in (0:ℝ)..1,
      (u + v * modeCos 1 x + w * modeCos 2 x +
        r * modeCos 3 x + s * modeCos 4 x +
        t * modeCos 5 x + z * modeCos 6 x) * wave a b c x) =
      (v*a + w*b + r*c) / 2 := by
  simp only [add_mul, mul_assoc]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, wave_mean,
      modeCos_wave_mean]
    norm_num [modePair, modeDC]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    simp only [modeCos, wave]
    fun_prop

private lemma quadratic_wave (θ a b c x : ℝ) :
    (θ + wave a b c x) * (1 - (θ + wave a b c x)) =
      (θ * (1 - θ) - (a^2 + b^2 + c^2) / 2) +
      ((1 - 2*θ) * a - (a*b + b*c)) * modeCos 1 x +
      ((1 - 2*θ) * b - (a^2 / 2 + a*c)) * modeCos 2 x +
      ((1 - 2*θ) * c - a*b) * modeCos 3 x +
      (-(b^2 / 2 + a*c)) * modeCos 4 x +
      (-(b*c)) * modeCos 5 x +
      (-(c^2 / 2)) * modeCos 6 x := by
  calc
    _ = θ * (1 - θ) + (1 - 2*θ) * wave a b c x -
        wave a b c x ^ 2 := by ring
    _ = _ := by
      rw [wave_sq, wave_eq]
      ring

theorem cubic_mean (θ a b c : ℝ) :
    (∫ x : ℝ in (0:ℝ)..1, (θ + wave a b c x) * (1 - (θ + wave a b c x)) * wave a b c x) =
      (1 - 2 * θ) * (a^2 + b^2 + c^2) / 2 - (3/4 * a^2 * b + 3/2 * a * b * c) := by
  simp_rw [quadratic_wave]
  rw [poly_wave_mean]
  ring

end Dilation
