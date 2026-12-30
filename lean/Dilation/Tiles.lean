-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

def IsTile (B : Set ℝ) : Prop :=
  B ⊆ Ico (0:ℝ) 1 ∧ ∃ F : Finset (ℝ × ℝ), B = ⋃ p ∈ F, Ico p.1 p.2

def stripe (B : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if Int.fract x ∈ B then 1 else 0

private def meshPoint (n i : ℕ) : ℝ :=
  (i : ℝ) / ((n : ℝ) + 1)

private lemma mesh_zero (n : ℕ) : meshPoint n 0 = 0 := by
  simp [meshPoint]

private lemma mesh_last (n : ℕ) : meshPoint n (n + 1) = 1 := by
  unfold meshPoint
  rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]

private lemma mesh_mono (n : ℕ) : Monotone (meshPoint n) := by
  intro i j hij
  unfold meshPoint
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

private lemma mesh_step (n i : ℕ) :
    meshPoint n i ≤ meshPoint n (i + 1) :=
  mesh_mono n (Nat.le_succ i)

private lemma mesh_width (n i : ℕ) :
    meshPoint n (i + 1) - meshPoint n i = 1 / ((n : ℝ) + 1) := by
  unfold meshPoint
  rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]

private lemma mesh_nonneg (n i : ℕ) : 0 ≤ meshPoint n i := by
  unfold meshPoint
  positivity

private lemma mesh_upper (n i : ℕ) (hi : i < n + 1) :
    meshPoint n (i + 1) ≤ 1 := by
  calc
    meshPoint n (i + 1) ≤ meshPoint n (n + 1) :=
      mesh_mono n (Nat.succ_le_of_lt hi)
    _ = 1 := mesh_last n

private lemma mesh_subset (n i : ℕ) (hi : i < n + 1) :
    Ico (meshPoint n i) (meshPoint n (i + 1)) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  exact ⟨(mesh_nonneg n i).trans hx.1, hx.2.le.trans (mesh_upper n i hi)⟩

private lemma cell_const_integrable (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ico a b) := by
  exact integrableOn_const (by simp [Real.volume_Ico])

private lemma cell_const_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Ico a b, c) = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma cell_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    IntegrableOn g (Ico a b) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ico a b)) :=
    cell_const_integrable a b 1
  refine h1.mono' hg.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  change ‖g x‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

private def tileCut (g : ℝ → ℝ) (n i : ℕ) : ℝ :=
  meshPoint n i +
    ∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), g x

private lemma tileCut_bounds {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1) (n i : ℕ) :
    meshPoint n i ≤ tileCut g n i ∧
      tileCut g n i ≤ meshPoint n (i + 1) := by
  have h0 : 0 ≤ ∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), g x :=
    integral_nonneg (fun x => (hb x).1)
  have h1 :
      (∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), g x) ≤
        meshPoint n (i + 1) - meshPoint n i := by
    calc
      _ ≤ ∫ _ in Ico (meshPoint n i) (meshPoint n (i + 1)), (1 : ℝ) :=
        integral_mono (cell_integrable hg hb _ _)
          (cell_const_integrable _ _ 1) (fun x => (hb x).2)
      _ = _ := by rw [cell_const_integral (mesh_step n i), mul_one]
  unfold tileCut
  constructor
  · exact le_add_of_nonneg_right h0
  · linarith

private def tilePairs (g : ℝ → ℝ) (n : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.range (n + 1)).image fun i => (meshPoint n i, tileCut g n i)

private def meshTiles (g : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ p ∈ tilePairs g n, Ico p.1 p.2

private lemma mem_meshTiles {g : ℝ → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ meshTiles g n ↔
      ∃ i < n + 1, x ∈ Ico (meshPoint n i) (tileCut g n i) := by
  classical
  unfold meshTiles tilePairs
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    obtain ⟨hpF, hxp⟩ := mem_iUnion.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpF
    exact ⟨i, Finset.mem_range.mp hi, hxp⟩
  · rintro ⟨i, hi, hxi⟩
    refine mem_iUnion.mpr ⟨(meshPoint n i, tileCut g n i), ?_⟩
    refine mem_iUnion.mpr ⟨?_, hxi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

private lemma meshTiles_isTile {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    IsTile (meshTiles g n) := by
  refine ⟨?_, tilePairs g n, rfl⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_meshTiles.mp hx
  exact ⟨(mesh_nonneg n i).trans hxi.1,
    hxi.2.trans_le ((tileCut_bounds hg hb n i).2.trans (mesh_upper n i hi))⟩

private lemma stripe_bounds (B : Set ℝ) (x : ℝ) :
    stripe B x ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold stripe
  split <;> simp

private lemma stripe_on_cell {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (n i : ℕ) (hi : i < n + 1) {x : ℝ}
    (hx : x ∈ Ico (meshPoint n i) (meshPoint n (i + 1))) :
    stripe (meshTiles g n) x =
      (Ico (meshPoint n i) (tileCut g n i)).indicator
        (fun _ : ℝ => (1 : ℝ)) x := by
  classical
  have hx0 : 0 ≤ x := (mesh_nonneg n i).trans hx.1
  have hx1 : x < 1 := hx.2.trans_le (mesh_upper n i hi)
  have hfract : Int.fract x = x := by
    unfold Int.fract
    rw [Int.floor_eq_zero_iff.mpr ⟨hx0, hx1⟩, Int.cast_zero, sub_zero]
  have hm : x ∈ meshTiles g n ↔
      x ∈ Ico (meshPoint n i) (tileCut g n i) := by
    constructor
    · intro h
      obtain ⟨j, hj, hxj⟩ := mem_meshTiles.mp h
      rcases lt_trichotomy j i with hji | hji | hij
      · have hle : tileCut g n j ≤ meshPoint n i :=
          (tileCut_bounds hg hb n j).2.trans
            (mesh_mono n (Nat.succ_le_of_lt hji))
        exact False.elim ((not_lt_of_ge (hle.trans hx.1)) hxj.2)
      · subst j
        exact hxj
      · have hle : meshPoint n (i + 1) ≤ meshPoint n j :=
          mesh_mono n (Nat.succ_le_of_lt hij)
        exact False.elim ((not_lt_of_ge (hle.trans hxj.1)) hx.2)
    · intro h
      exact mem_meshTiles.mpr ⟨i, hi, h⟩
  by_cases h : x ∈ Ico (meshPoint n i) (tileCut g n i)
  · rw [Set.indicator_of_mem h]
    simp only [stripe, hfract, ite_eq_left (hm.mpr h)]
  · rw [Set.indicator_of_notMem h]
    simp only [stripe, hfract, ite_eq_right (mt hm.mp h)]

private lemma stripe_cell {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (n i : ℕ) (hi : i < n + 1) :
    IntegrableOn (stripe (meshTiles g n))
      (Ico (meshPoint n i) (meshPoint n (i + 1))) ∧
    (∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)),
      stripe (meshTiles g n) x) =
    ∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), g x := by
  have hc := tileCut_bounds hg hb n i
  have heq :
      stripe (meshTiles g n) =ᵐ[volume.restrict
        (Ico (meshPoint n i) (meshPoint n (i + 1)))]
      (Ico (meshPoint n i) (tileCut g n i)).indicator
        (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact stripe_on_cell hg hb n i hi hx
  have hint :
      Integrable
        ((Ico (meshPoint n i) (tileCut g n i)).indicator
          (fun _ : ℝ => (1 : ℝ)))
        (volume.restrict (Ico (meshPoint n i) (meshPoint n (i + 1)))) :=
    Integrable.indicator (cell_const_integrable _ _ 1) measurableSet_Ico
  refine ⟨hint.congr heq.symm, ?_⟩
  have hsub : Ico (meshPoint n i) (tileCut g n i) ⊆
      Ico (meshPoint n i) (meshPoint n (i + 1)) :=
    Ico_subset_Ico le_rfl hc.2
  rw [integral_congr_ae heq, setIntegral_indicator measurableSet_Ico,
    inter_eq_self_of_subset_right hsub, cell_const_integral hc.1, mul_one]
  unfold tileCut
  rw [add_sub_cancel_left]

private lemma sum_on_mesh (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ i < n + 1,
      IntegrableOn f (Ico (meshPoint n i) (meshPoint n (i + 1)))) :
    (∫ x in (0 : ℝ)..1, f x) =
      ∑ i ∈ Finset.range (n + 1),
        ∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), f x := by
  have hint : ∀ i < n + 1,
      IntervalIntegrable f volume (meshPoint n i) (meshPoint n (i + 1)) := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mesh_step n i)]
    rw [IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hf i hi
  have hs := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [mesh_zero, mesh_last] at hs
  refine hs.symm.trans ?_
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [intervalIntegral.integral_of_le (mesh_step n i),
    integral_Ico_eq_integral_Ioc]

private lemma weighted_cell_integrable {w f : ℝ → ℝ} {a b : ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hsub : Ico a b ⊆ Icc (0 : ℝ) 1)
    (hf : IntegrableOn f (Ico a b))
    (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun x => w x * f x) (Ico a b) := by
  have hw' : Integrable w (volume.restrict (Ico a b)) :=
    (hw.integrableOn_compact isCompact_Icc).mono_set hsub
  change Integrable f (volume.restrict (Ico a b)) at hf
  refine hw'.norm.mono'
    (hw'.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall ?_)
  intro x
  change ‖w x * f x‖ ≤ ‖w x‖
  rw [norm_mul, Real.norm_eq_abs (f x), abs_of_nonneg (bf x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (bf x).2

private lemma weighted_sum_on_mesh (n : ℕ) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hf : ∀ i < n + 1,
      IntegrableOn f (Ico (meshPoint n i) (meshPoint n (i + 1))))
    (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, w x * f x) =
      ∑ i ∈ Finset.range (n + 1),
        ∫ x in Ico (meshPoint n i) (meshPoint n (i + 1)), w x * f x := by
  apply sum_on_mesh
  intro i hi
  exact weighted_cell_integrable hw (mesh_subset n i hi) (hf i hi) bf

private lemma weighted_cell_error {w f g : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b)
    (hw : ContinuousOn w (Icc 0 1))
    (hsub : Ico a b ⊆ Icc (0 : ℝ) 1)
    (hf : IntegrableOn f (Ico a b))
    (hg : IntegrableOn g (Ico a b))
    (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (bg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (heq : (∫ x in Ico a b, f x) = ∫ x in Ico a b, g x)
    (hclose : ∀ x ∈ Ico a b, |w x - w a| ≤ ε) :
    |(∫ x in Ico a b, w x * f x) - (∫ x in Ico a b, w x * g x)| ≤
      (b - a) * ε := by
  have hwf : Integrable (fun x => w x * f x) (volume.restrict (Ico a b)) :=
    weighted_cell_integrable hw hsub hf bf
  have hwg : Integrable (fun x => w x * g x) (volume.restrict (Ico a b)) :=
    weighted_cell_integrable hw hsub hg bg
  change Integrable f (volume.restrict (Ico a b)) at hf
  change Integrable g (volume.restrict (Ico a b)) at hg
  have hmain : Integrable (fun x => w x * f x - w x * g x)
      (volume.restrict (Ico a b)) := hwf.sub hwg
  have hdiff : Integrable (fun x => w a * (f x - g x))
      (volume.restrict (Ico a b)) := (hf.sub hg).const_mul (w a)
  have hid : ∀ x, (w x - w a) * (f x - g x) =
      (w x * f x - w x * g x) - w a * (f x - g x) := by
    intro x
    ring
  have herr :
      (∫ x in Ico a b, (w x - w a) * (f x - g x)) =
        (∫ x in Ico a b, w x * f x) - (∫ x in Ico a b, w x * g x) := by
    simp_rw [hid]
    rw [integral_sub hmain hdiff, integral_sub hwf hwg,
      integral_const_mul, integral_sub hf hg, heq, sub_self, mul_zero, sub_zero]
  rw [← herr, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← cell_const_integral hab ε]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (cell_const_integrable a b ε) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  change ‖(w x - w a) * (f x - g x)‖ ≤ ε
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hfg : |f x - g x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [(bf x).1, (bg x).2]
    · linarith [(bf x).2, (bg x).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hfg).trans (hclose x hx)

private lemma mesh_eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  nlinarith

theorem approx_tiles (g : ℝ → ℝ) (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    ∃ B : ℕ → Set ℝ, (∀ n, IsTile (B n)) ∧
      (∀ n, (∫ x in (0:ℝ)..1, stripe (B n) x) = ∫ x in (0:ℝ)..1, g x) ∧
      ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) →
        Tendsto (fun n => ∫ x in (0:ℝ)..1, w x * stripe (B n) x)
          atTop (𝓝 (∫ x in (0:ℝ)..1, w x * g x)) := by
  have hs (n i : ℕ) (hi : i < n + 1) := stripe_cell hg hb n i hi
  refine ⟨meshTiles g, meshTiles_isTile hg hb, ?_, ?_⟩
  · intro n
    rw [sum_on_mesh n (stripe (meshTiles g n)) (fun i hi => (hs n i hi).1),
      sum_on_mesh n g (fun _ _ => cell_integrable hg hb _ _)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact (hs n i (Finset.mem_range.mp hi)).2
  · intro w hw
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hw)
        (ε / 2) (half_pos hε)
    filter_upwards [mesh_eventually_small hδ] with n hn
    rw [Real.dist_eq,
      weighted_sum_on_mesh n hw (fun i hi => (hs n i hi).1)
        (stripe_bounds (meshTiles g n)),
      weighted_sum_on_mesh n hw (fun _ _ => cell_integrable hg hb _ _) hb,
      ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          (meshPoint n (i + 1) - meshPoint n i) * (ε / 2) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hsub := mesh_subset n i hi'
        have ha : meshPoint n i ∈ Icc (0 : ℝ) 1 :=
          ⟨mesh_nonneg n i, (mesh_step n i).trans (mesh_upper n i hi')⟩
        refine weighted_cell_error (mesh_step n i) hw hsub
          (hs n i hi').1 (cell_integrable hg hb _ _)
          (stripe_bounds (meshTiles g n)) hb (hs n i hi').2 ?_
        intro x hx
        have hd : dist x (meshPoint n i) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          calc
            x - meshPoint n i <
                meshPoint n (i + 1) - meshPoint n i :=
              sub_lt_sub_right hx.2 _
            _ = 1 / ((n : ℝ) + 1) := mesh_width n i
            _ < δ := hn
        have hv : dist (w x) (w (meshPoint n i)) < ε / 2 := by
          apply hmod <;> first | exact hsub hx | exact ha | exact hd
        rw [Real.dist_eq] at hv
        exact hv.le
      _ = ε / 2 := by
        rw [← Finset.sum_mul, Finset.sum_range_sub, mesh_last, mesh_zero,
          sub_zero, one_mul]

end Dilation
