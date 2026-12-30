-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Boxes
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

def shield {N : ℕ} (L δ t : ℝ) (x : Space N) : ℝ :=
  δ * Real.exp ((L+2*N)*t) * (1 + ∑ i, x i ^ 2)

private theorem shield_time_deriv {N : ℕ} (L δ t : ℝ) (x : Space N) :
    HasDerivAt (fun r => shield L δ r x)
      ((L+2*N) * shield L δ t x) t := by
  have ht : HasDerivAt (fun r : ℝ => r) 1 t := hasDerivAt_id t
  have h := (((ht.const_mul (L + 2*N)).exp).const_mul δ).mul_const
    (1 + ∑ i, x i ^ 2)
  simp only [shield, one_mul, mul_assoc, mul_left_comm, mul_comm] at h ⊢
  exact h

private theorem shield_spatial_deriv {N : ℕ} (L δ t : ℝ)
    (x : Space N) (i : Fin N) :
    Differentiable ℝ (shield L δ t ∘ coord x i) ∧
    Differentiable ℝ (deriv (shield L δ t ∘ coord x i)) ∧
    deriv (deriv (shield L δ t ∘ coord x i)) (x i) =
      δ * Real.exp ((L+2*N)*t) * 2 := by
  let a := δ * Real.exp ((L+2*N)*t)
  let b := ∑ j ∈ Finset.univ.erase i, x j ^ 2
  have hfun : shield L δ t ∘ coord x i =
      fun r : ℝ => a * (1 + (r * r + b)) := by
    funext r
    change a * (1 + ∑ j, coord x i r j ^ 2) =
      a * (1 + (r * r + b))
    have hrest : (∑ j ∈ Finset.univ.erase i, coord x i r j ^ 2) = b := by
      unfold b
      apply Finset.sum_congr rfl
      intro j hj
      rw [coord, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => coord x i r j ^ 2) (Finset.mem_univ i), hrest]
    simp [coord, pow_two]
  have h₁ (r : ℝ) : HasDerivAt (shield L δ t ∘ coord x i)
      (a * (r + r)) r := by
    rw [hfun]
    have hr : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id r
    have h := (((hr.mul hr).add_const b).const_add (1 : ℝ)).const_mul a
    simp only [Pi.mul_apply, one_mul, mul_one] at h
    exact h
  have deq : deriv (shield L δ t ∘ coord x i) =
      fun r : ℝ => a * (r + r) := by
    funext r
    exact (h₁ r).deriv
  have h₂ (r : ℝ) : HasDerivAt (deriv (shield L δ t ∘ coord x i))
      (a * 2) r := by
    rw [deq]
    have hr : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id r
    have h := (hr.add hr).const_mul a
    simp only [Pi.add_apply, show (1 : ℝ) + 1 = 2 by norm_num] at h
    exact h
  exact ⟨fun r => (h₁ r).differentiableAt,
    fun r => (h₂ r).differentiableAt, (h₂ (x i)).deriv⟩

theorem shield_barrier {N : ℕ} (L δ : ℝ) (hd : 0 < δ) :
    Barrier (N := N) L (shield L δ) := by
  have hs (x : Space N) : 0 ≤ ∑ i, x i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold shield
    fun_prop
  · intro t _ x
    unfold shield
    exact mul_nonneg (mul_nonneg hd.le (Real.exp_pos _).le)
      (add_nonneg zero_le_one (hs x))
  · intro t _ x
    refine ⟨(shield_time_deriv L δ t x).differentiableAt, ?_, ?_⟩
    · intro i
      obtain ⟨h₁, h₂, _⟩ := shield_spatial_deriv L δ t x i
      exact ⟨h₁, h₂⟩
    · have hsum :
          (∑ i, deriv (deriv (shield L δ t ∘ coord x i)) (x i)) =
            (N : ℝ) * (δ * Real.exp ((L+2*N)*t) * 2) := by
        calc
          _ = ∑ _i : Fin N, δ * Real.exp ((L+2*N)*t) * 2 := by
            apply Finset.sum_congr rfl
            intro i _
            exact (shield_spatial_deriv L δ t x i).2.2
          _ = _ := by simp [nsmul_eq_mul]
      rw [hsum, (shield_time_deriv L δ t x).deriv]
      have hp : 0 ≤ 2 * (N : ℝ) * (δ * Real.exp ((L+2*N)*t)) *
          (∑ i, x i ^ 2) :=
        mul_nonneg (by positivity) (hs x)
      simp only [shield] at hp ⊢
      linarith only [hp]

theorem shield_small {N : ℕ} (L T : ℝ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ δ > 0, ∀ x : Space N, ‖x‖ ≤ R → shield L δ T x ≤ ε := by
  let A := Real.exp ((L+2*N)*T)
  let B := 1 + (N : ℝ) * R ^ 2
  have ha : 0 < A := Real.exp_pos _
  have hb : 0 < B := by
    unfold B
    positivity
  have hab : 0 < A * B := mul_pos ha hb
  refine ⟨ε / (A * B), div_pos he hab, ?_⟩
  intro x hx
  have hsum : (∑ i, x i ^ 2) ≤ (N : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : ‖x i‖ ≤ R := (norm_le_pi_norm x i).trans hx
        rw [Real.norm_eq_abs] at hi
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) hi 2
      _ = _ := by simp [nsmul_eq_mul]
  have hB : 1 + (∑ i, x i ^ 2) ≤ B := by
    unfold B
    exact add_le_add le_rfl hsum
  change ε / (A * B) * A * (1 + ∑ i, x i ^ 2) ≤ ε
  calc
    _ ≤ ε / (A * B) * A * B :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg (div_pos he hab).le ha.le)
    _ = ε := by
      rw [mul_assoc, div_mul_cancel₀ _ hab.ne']

end Dilation
