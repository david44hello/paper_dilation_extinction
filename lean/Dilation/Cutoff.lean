-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
public import Dilation.Boxes
public import Dilation.Tiles
public import Dilation.Barrier
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Dilation

private theorem start_row_apply {N : ℕ} (i : Fin N) (B : Set ℝ)
    {P : ℝ} (hp : 0 < P) (n : ℕ) (x : Space N) :
    start (dilate P (row i B n)) x =
      if ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ) then
        stripe B (x i / P)
      else 0 := by
  classical
  have hmem : x ∈ dilate P (row i B n) ↔
      Int.fract (x i / P) ∈ B ∧
        ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ) := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hdiv (j : Fin N) : (P • y) j / P = y j := by
        change P * y j / P = y j
        exact (div_eq_iff hp.ne').2 (mul_comm _ _)
      simp only [hdiv]
      exact hy
    · intro h
      refine ⟨fun j => x j / P, h, ?_⟩
      funext j
      change P * (x j / P) = x j
      rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  by_cases h : ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ)
  · have hs : x ∈ dilate P (row i B n) ↔ Int.fract (x i / P) ∈ B :=
      hmem.trans (and_iff_left h)
    rw [ite_eq_left h]
    simp only [start, Set.indicator, hs, stripe]
  · have hout : x ∉ dilate P (row i B n) :=
      fun hx => h (hmem.mp hx).2
    rw [ite_eq_right h, start, Set.indicator_of_notMem hout]

theorem stripe_order {N : ℕ} (i : Fin N) {B : Set ℝ}
    (hg : UnitData (stripe B)) {P : ℝ} (hp : 0 < P) (n : ℕ) :
    Admissible (start (dilate P (row i B n))) ∧
    Admissible (lifted i P (stripe B)) ∧
    start (dilate P (row i B n)) ≤ lifted i P (stripe B) := by
  classical
  have hproj (j : Fin N) : Measurable (fun x : Space N => x j / P) :=
    (measurable_pi_apply j).div measurable_const
  have hbox : MeasurableSet
      {x : Space N | ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ)} := by
    have heq :
        {x : Space N | ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ)} =
          ⋂ j : Fin N, (fun x : Space N => x j / P) ⁻¹'
            Ico (-(n : ℝ)) (n : ℝ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico]
    rw [heq]
    exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage (hproj j)
  have hm : Measurable (lifted i P (stripe B)) :=
    hg.1.comp (hproj i)
  refine ⟨⟨?_, ?_⟩, ⟨hm.aemeasurable, fun x => hg.2.1 (x i / P)⟩, ?_⟩
  · have heq : start (dilate P (row i B n)) =
        fun x : Space N =>
          if ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ) then
            stripe B (x i / P)
          else 0 :=
      funext (start_row_apply i B hp n)
    rw [heq]
    have hzero : Measurable (fun _ : Space N => (0 : ℝ)) := measurable_const
    exact (Measurable.ite hbox hm hzero).aemeasurable
  · intro x
    rw [start_row_apply i B hp n x]
    split
    · exact hg.2.1 (x i / P)
    · exact ⟨le_rfl, zero_le_one⟩
  · intro x
    rw [start_row_apply i B hp n x]
    split
    · exact le_rfl
    · exact (hg.2.1 (x i / P)).1

private theorem shield_outside_row {N : ℕ} (L : ℝ) {δ P : ℝ}
    (hd : 0 < δ) (hp : 0 < P) {n : ℕ}
    (hn : 1 / (δ * P) < (n : ℝ)) (x : Space N)
    (hout : ¬ ∀ j, -(n : ℝ) ≤ x j / P ∧ x j / P < (n : ℝ)) :
    1 ≤ shield L δ 0 x := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp hout
  have habs : (n : ℝ) * P ≤ |x j| := by
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    apply hj
    constructor
    · apply le_of_lt
      apply (lt_div_iff₀ hp).2
      rw [neg_mul]
      exact hl
    · exact (div_lt_iff₀ hp).2 hu
  have hsum : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2)
      (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
  have hsq : |x j| ≤ 1 + x j ^ 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (x j - 1), sq_nonneg (x j + 1), sq_nonneg (x j)]
  simp only [shield, mul_zero, Real.exp_zero, mul_one]
  calc
    1 ≤ (n : ℝ) * (δ * P) := ((div_lt_iff₀ (mul_pos hd hp)).mp hn).le
    _ = δ * ((n : ℝ) * P) := by ring
    _ ≤ δ * (1 + ∑ k, x k ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      exact habs.trans (hsq.trans (add_le_add le_rfl hsum))

private theorem row_initial_comparison {N : ℕ} (L : ℝ)
    (i : Fin N) {B : Set ℝ} (hg : UnitData (stripe B))
    {δ P : ℝ} (hd : 0 < δ) (hp : 0 < P) {n : ℕ}
    (hn : 1 / (δ * P) < (n : ℝ)) (x : Space N) :
    lifted i P (stripe B) x - start (dilate P (row i B n)) x ≤
      shield L δ 0 x := by
  classical
  rw [start_row_apply i B hp n x]
  split
  · change stripe B (x i / P) - stripe B (x i / P) ≤ shield L δ 0 x
    rw [sub_self]
    exact (shield_barrier (N := N) L δ hd).2.1 0 le_rfl x
  · rename_i hout
    rw [sub_zero]
    exact (hg.2.1 (x i / P)).2.trans
      (shield_outside_row L hd hp hn x hout)

theorem compare_row {N : ℕ} {f : Profile} {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (theory : CauchyTheory f H U F) {L : ℝ} (hf : Bounds f L)
    (i : Fin N) {B : Set ℝ} (hg : UnitData (stripe B))
    {P T R ε : ℝ} (hp : 0 < P) (ht : 0 ≤ T) (hr : 0 < R) (he : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ x, ‖x‖ ≤ R →
      F (lifted i P (stripe B)) T x - trial F (row i B n) P T x ≤ ε := by
  classical
  obtain ⟨δ, hd, hsmall⟩ := shield_small (N := N) L T hr he
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * P))
  have hnpos : 0 < (n : ℝ) :=
    lt_trans (one_div_pos.mpr (mul_pos hd hp)) hn
  have hn' : 0 < n := by exact_mod_cast hnpos
  obtain ⟨hb, ha, _⟩ := stripe_order i hg hp n
  have hlip : ∀ z ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      y < z → f z - f y ≤ L * (z - y) := by
    intro z hz y hy hyz
    calc
      f z - f y ≤ |f z - f y| := le_abs_self _
      _ ≤ L * |z - y| := hf.lip z hz y hy
      _ = L * (z - y) := by rw [abs_of_pos (sub_pos.mpr hyz)]
  have hw : Barrier (N := N) L (shield L δ) :=
    shield_barrier L δ hd
  have hinit : ∀ x, lifted i P (stripe B) x -
      start (dilate P (row i B n)) x ≤ shield L δ 0 x :=
    row_initial_comparison L i hg hd hp hn
  refine ⟨n, hn', ?_⟩
  intro x hx
  exact (theory.comparison _ _ ha hb L hlip _ hw hinit T ht x).trans
    (hsmall x hx)

end Dilation
