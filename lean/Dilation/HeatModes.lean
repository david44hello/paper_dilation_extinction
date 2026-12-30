-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Moments
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

def heatWave (θ a b c s x : ℝ) : ℝ :=
  θ + wave (a * Real.exp (-(4*Real.pi^2)*s)) (b * Real.exp (-(4*(4*Real.pi^2))*s))
    (c * Real.exp (-(9*(4*Real.pi^2))*s)) x

theorem wave_periodic (a b c : ℝ) : Function.Periodic (wave a b c) 1 := by
  intro x
  unfold wave
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      show 4 * Real.pi * (x + 1) =
        4 * Real.pi * x + 2 * Real.pi + 2 * Real.pi by ring,
      show 6 * Real.pi * (x + 1) =
        6 * Real.pi * x + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring]
  simp only [Real.cos_add_two_pi]

private theorem mode_bound (a d t u : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    |a * Real.exp (-d * t) * Real.cos u| ≤ |a| := by
  have he : Real.exp (-d * t) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one u)).trans
    (mul_le_of_le_one_right (abs_nonneg a) he)

private theorem heatWave_bound (θ a b c t x : ℝ) (ht : 0 ≤ t) :
    |heatWave θ a b c t x| ≤ |θ| + (|a| + |b| + |c|) := by
  unfold heatWave wave
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact mode_bound a (4 * Real.pi ^ 2) t _ (by positivity) ht
    · exact mode_bound b (4 * (4 * Real.pi ^ 2)) t _ (by positivity) ht
  · exact mode_bound c (9 * (4 * Real.pi ^ 2)) t _ (by positivity) ht

private def mode (a k t x : ℝ) : ℝ :=
  a * Real.exp (-(k ^ 2) * t) * Real.cos (k * x)

private def modeX (a k t x : ℝ) : ℝ :=
  -(a * Real.exp (-(k ^ 2) * t) * k) * Real.sin (k * x)

private theorem linear_deriv (k x : ℝ) :
    HasDerivAt (fun y : ℝ => k * y) k x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul k

private theorem mode_dx (a k t x : ℝ) :
    HasDerivAt (mode a k t) (modeX a k t x) x := by
  unfold mode modeX
  convert (linear_deriv k x).cos.const_mul
    (a * Real.exp (-(k ^ 2) * t)) using 1
  ring

private theorem mode_dxx (a k t x : ℝ) :
    HasDerivAt (modeX a k t) (-(k ^ 2) * mode a k t x) x := by
  unfold modeX mode
  convert (linear_deriv k x).sin.const_mul
    (-(a * Real.exp (-(k ^ 2) * t) * k)) using 1
  ring

private theorem mode_dt (a k t x : ℝ) :
    HasDerivAt (fun r => mode a k r x) (-(k ^ 2) * mode a k t x) t := by
  unfold mode
  convert ((linear_deriv (-(k ^ 2)) t).exp.const_mul a).mul_const
    (Real.cos (k * x)) using 1
  ring

private theorem heatWave_derivs (θ a b c t : ℝ) :
    (∀ x, HasDerivAt (fun r => heatWave θ a b c r x)
      (deriv (deriv (heatWave θ a b c t)) x) t) ∧
    Differentiable ℝ (heatWave θ a b c t) ∧
    Differentiable ℝ (deriv (heatWave θ a b c t)) := by
  let p : ℝ := 2 * Real.pi
  let q : ℝ := 4 * Real.pi
  let k : ℝ := 6 * Real.pi
  let w : ℝ → Profile := fun r y =>
    θ + (mode a p r y + mode b q r y + mode c k r y)
  have hw : heatWave θ a b c = w := by
    funext r y
    dsimp only [w, p, q, k, heatWave, wave, mode]
    rw [show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring,
        show (4 * Real.pi) ^ 2 = 4 * (4 * Real.pi ^ 2) by ring,
        show (6 * Real.pi) ^ 2 = 9 * (4 * Real.pi ^ 2) by ring]
  rw [hw]
  let v : Profile := fun y =>
    modeX a p t y + modeX b q t y + modeX c k t y
  let z : Profile := fun y =>
    -(p ^ 2) * mode a p t y + -(q ^ 2) * mode b q t y +
      -(k ^ 2) * mode c k t y
  have hx : ∀ y, HasDerivAt (w t) (v y) y := by
    intro y
    exact (((mode_dx a p t y).add (mode_dx b q t y)).add
      (mode_dx c k t y)).const_add θ
  have hxx : ∀ y, HasDerivAt v (z y) y := by
    intro y
    exact ((mode_dxx a p t y).add (mode_dxx b q t y)).add
      (mode_dxx c k t y)
  have ht : ∀ y, HasDerivAt (fun r => w r y) (z y) t := by
    intro y
    exact (((mode_dt a p t y).add (mode_dt b q t y)).add
      (mode_dt c k t y)).const_add θ
  have hv : deriv (w t) = v := by
    funext y
    exact (hx y).deriv
  rw [hv]
  refine ⟨?_, fun y => (hx y).differentiableAt,
    fun y => (hxx y).differentiableAt⟩
  intro y
  rw [(hxx y).deriv]
  exact ht y

theorem heat_modes {H : Heat} (hH : HeatTheory H) (θ a b c : ℝ) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    H s (fun y => θ + wave a b c y) x = heatWave θ a b c s x := by
  have hzero : heatWave θ a b c 0 = (fun y => θ + wave a b c y) := by
    funext y
    simp [heatWave]
  rw [← hzero]
  refine hH.classical_unique (heatWave θ a b c) ?_ ?_ ?_ ?_ ?_ s hs x
  · unfold heatWave wave
    fun_prop
  · intro t _ y
    unfold heatWave
    exact congrArg (fun u : ℝ => θ + u) (wave_periodic _ _ _ y)
  · refine ⟨|θ| + (|a| + |b| + |c|), ?_⟩
    intro t ht y
    exact heatWave_bound θ a b c t y ht
  · intro t _
    exact (heatWave_derivs θ a b c t).1
  · intro t _
    exact (heatWave_derivs θ a b c t).2

end Dilation
