-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Fourier
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private lemma mix_avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg, intervalIntegral.integral_const]

private lemma mix_avg_sub {u v : Profile}
    (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1) :
    avg (fun x => u x - v x) = avg u - avg v := by
  unfold avg
  exact intervalIntegral.integral_sub hu hv

private lemma mix_avg_const_mul (c : ℝ) (u : Profile) :
    avg (fun x => c * u x) = c * avg u := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]

private lemma mix_avg_mono {u v : Profile}
    (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ v x) :
    avg u ≤ avg v := by
  exact intervalIntegral.integral_mono_on zero_le_one hu hv h

private lemma mix_avg_diff {u v : Profile} {C : ℝ}
    (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |u x - v x| ≤ C) :
    |avg u - avg v| ≤ C := by
  have hi : IntervalIntegrable (fun x => u x - v x) volume 0 1 :=
    hu.sub hv
  rw [← mix_avg_sub hu hv, abs_le]
  constructor
  · calc
      -C = avg (fun _ => -C) := (mix_avg_const _).symm
      _ ≤ avg (fun x => u x - v x) :=
        mix_avg_mono intervalIntegrable_const hi
          (fun x hx => (abs_le.mp (h x hx)).1)
  · calc
      avg (fun x => u x - v x) ≤ avg (fun _ => C) :=
        mix_avg_mono hi intervalIntegrable_const
          (fun x hx => (abs_le.mp (h x hx)).2)
      _ = C := mix_avg_const _

private lemma mix_data_test {u : Profile} (hu : UnitData u) :
    Test u := by
  refine ⟨hu.1, hu.2.2, 1, ?_⟩
  intro x
  rw [abs_of_nonneg (hu.2.1 x).1]
  exact (hu.2.1 x).2

private lemma mix_test_integrable {u : Profile} (hu : Test u) :
    IntervalIntegrable u volume 0 1 := by
  obtain ⟨hm, _, C, hC⟩ := hu
  have hc : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 :=
    intervalIntegrable_const
  have aux : ∀ {μ : Measure ℝ}, Integrable (fun _ : ℝ => C) μ →
      Integrable u μ := by
    intro μ hi
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hC x
  exact ⟨aux hc.1, aux hc.2⟩

private lemma mix_mul_integrable {u v : Profile}
    (hu : UnitData u) (hv : IntervalIntegrable v volume 0 1) :
    IntervalIntegrable (fun x => v x * u x) volume 0 1 := by
  have aux : ∀ {μ : Measure ℝ}, Integrable v μ →
      Integrable (fun x => v x * u x) μ := by
    intro μ hi
    refine hi.mono
      (hi.aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu.2.1 x).1]
    exact (hu.2.1 x).2
  exact ⟨aux hv.1, aux hv.2⟩

private lemma mix_avg_mem {u : Profile} (hu : UnitData u) :
    avg u ∈ Icc (0 : ℝ) 1 := by
  have hi := mix_test_integrable (mix_data_test hu)
  constructor
  · calc
      0 = avg (fun _ => 0) := (mix_avg_const _).symm
      _ ≤ avg u := mix_avg_mono intervalIntegrable_const hi
        (fun x _ => (hu.2.1 x).1)
  · calc
      avg u ≤ avg (fun _ => 1) := mix_avg_mono hi intervalIntegrable_const
        (fun x _ => (hu.2.1 x).2)
      _ = 1 := mix_avg_const _

private lemma mix_comp_test {f u : Profile} {L : ℝ}
    (hf : Bounds f L) (hu : UnitData u) :
    Test (f ∘ u) := by
  refine ⟨?_, ?_, L, fun x => hf.size (u x) (hu.2.1 x)⟩
  · have hm : Measurable
        (fun x => (⟨u x, hu.2.1 x⟩ : Icc (0 : ℝ) 1)) := by
      apply Measurable.subtype_mk
      exact hu.1
    exact (continuousOn_iff_continuous_domRestrict.mp hf.cont).measurable.comp hm
  · intro x
    exact congrArg f (hu.2.2 x)

private lemma mix_kernel_mass {H : Heat} (hH : HeatTheory H) (x : ℝ) :
    avg (kernel 1 x) = 1 := by
  have hone : Test (fun _ => 1) := by
    refine ⟨measurable_const, fun _ => rfl, 1, ?_⟩
    intro y
    norm_num
  have h := hH.markov (fun _ => 1) hone 1 0
    (fun _ => by simp) 1 zero_le_one x
  have heq : H 1 (fun _ => 1) x = 1 :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [hH.formula _ hone 1 zero_lt_one x] at heq
  simpa only [mul_one] using heq

private lemma mix_kernel_bound (x y : ℝ) :
    |kernel 1 x y - 1| ≤ 1 / 8 := by
  simpa only [kernel, mul_one, add_sub_cancel_left] using kernel_one x y

private lemma mix_heat_bound {H : Heat} {u : Profile} {A : ℝ}
    (hH : HeatTheory H) (hu : UnitData u)
    (hV : ∀ y, |u y - avg u| ≤ A) (x : ℝ) :
    |H 1 u x - avg u| ≤ A / 8 := by
  have htest := mix_data_test hu
  have hui := mix_test_integrable htest
  have hk : ContinuousOn (kernel 1 x) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hH.regular 1 zero_lt_one x
  have hki : IntervalIntegrable (kernel 1 x) volume 0 1 :=
    hk.intervalIntegrable
  have hkui := mix_mul_integrable hu hki
  have h1i : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hc : ContinuousOn (fun y => avg u * (kernel 1 x y - 1))
      (uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul (hk.sub continuousOn_const)
  have hci : IntervalIntegrable
      (fun y => avg u * (kernel 1 x y - 1)) volume 0 1 :=
    hc.intervalIntegrable
  have hz : avg (fun y => avg u * (kernel 1 x y - 1)) = 0 := by
    rw [mix_avg_const_mul, mix_avg_sub hki h1i, mix_kernel_mass hH x,
      mix_avg_const, sub_self, mul_zero]
  have hb : |avg (fun y => kernel 1 x y * u y - u y) -
      avg (fun y => avg u * (kernel 1 x y - 1))| ≤ A / 8 := by
    apply mix_avg_diff (hkui.sub hui) hci
    intro y _
    rw [show kernel 1 x y * u y - u y - avg u * (kernel 1 x y - 1) =
        (kernel 1 x y - 1) * (u y - avg u) by ring, abs_mul]
    calc
      _ ≤ (1 / 8 : ℝ) * A :=
        mul_le_mul (mix_kernel_bound x y) (hV y)
          (abs_nonneg _) (by norm_num)
      _ = A / 8 := by ring
  rw [mix_avg_sub hkui hui, hz, sub_zero] at hb
  rw [hH.formula u htest 1 zero_lt_one x]
  exact hb

private lemma mix_reaction_bound {H : Heat} {f u : Profile} {L A s : ℝ}
    (hH : HeatTheory H) (hf : Bounds f L) (hu : UnitData u)
    (hV : ∀ y, |u y - avg u| ≤ A) (hs : 0 ≤ s) (x : ℝ) :
    |H s (f ∘ u) x - avg (f ∘ u)| ≤ 2 * L * A := by
  have htest := mix_comp_test hf hu
  have hm := mix_avg_mem hu
  have hb : ∀ y, |(f ∘ u) y - f (avg u)| ≤ L * A := by
    intro y
    exact (hf.lip (u y) (hu.2.1 y) (avg u) hm).trans
      (mul_le_mul_of_nonneg_left (hV y) hf.pos.le)
  have h₁ := hH.markov (f ∘ u) htest (f (avg u)) (L * A) hb s hs x
  have h₂ : |avg (f ∘ u) - avg (fun _ => f (avg u))| ≤ L * A :=
    mix_avg_diff (mix_test_integrable htest) intervalIntegrable_const
      (fun y _ => hb y)
  rw [mix_avg_const] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma mix_duhamel_bound {H : Heat} {f g : Profile} {L P : ℝ}
    {U : ℝ → Profile} (hH : HeatTheory H) (hf : Bounds f L)
    (hu : Mild H f g P U) (t : ℝ) (ht : 0 ≤ t) (A : ℝ)
    (hV : ∀ r ∈ Icc t (t+1), ∀ x, |U r x - avg (U r)| ≤ A)
    (x : ℝ) :
    |avg (fun r => H (1-r) (f ∘ U (t+r)) x) -
      avg (fun r => rate f U (t+r))| ≤ 2 * L * A := by
  apply mix_avg_diff (hu.point t ht 1 zero_le_one x).1
    (hu.weak t ht 1 zero_le_one).1
  intro r hr
  have htr : t + r ∈ Icc t (t + 1) := by
    constructor <;> linarith [hr.1, hr.2]
  exact mix_reaction_bound hH hf (hu.data (t+r) (add_nonneg ht hr.1))
    (hV (t+r) htr) (sub_nonneg.mpr hr.2) x

theorem unit_restart {H : Heat} {f g : Profile} {L P : ℝ} {U : ℝ → Profile}
    (hH : HeatTheory H) (hf : Bounds f L) (hu : Mild H f g P U)
    (hp : P^2 * L ≤ 1/16)
    (t : ℝ) (ht : 0 ≤ t) (A : ℝ) (hA : 0 ≤ A)
    (hV : ∀ r ∈ Icc t (t+1), ∀ x, |U r x - avg (U r)| ≤ A) :
    ∀ x, |U (t+1) x - avg (U (t+1))| ≤ A/4 := by
  intro x
  have htmem : t ∈ Icc t (t+1) := ⟨le_rfl, by linarith⟩
  have hheat := mix_heat_bound hH (hu.data t ht) (hV t htmem) x
  have hforce := mix_duhamel_bound hH hf hu t ht A hV x
  let a : Profile := fun r => H (1-r) (f ∘ U (t+r)) x
  let b : Profile := fun r => rate f U (t+r)
  have hab : |avg a - avg b| ≤ 2 * L * A := hforce
  rw [(hu.point t ht 1 zero_le_one x).2, (hu.weak t ht 1 zero_le_one).2]
  change |H 1 (U t) x + P^2 * avg a -
    (avg (U t) + P^2 * avg b)| ≤ A/4
  calc
    _ = |(H 1 (U t) x - avg (U t)) + P^2 * (avg a - avg b)| := by
      congr 1
      ring
    _ ≤ |H 1 (U t) x - avg (U t)| + |P^2 * (avg a - avg b)| :=
      abs_add_le _ _
    _ ≤ A / 8 + P^2 * (2 * L * A) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg P)]
      exact add_le_add hheat (mul_le_mul_of_nonneg_left hab (sq_nonneg P))
    _ ≤ A / 4 := by
      linarith [mul_le_mul_of_nonneg_right hp hA]

end Dilation
