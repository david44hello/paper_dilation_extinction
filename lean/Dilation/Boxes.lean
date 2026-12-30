-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

def row {N : ℕ} (i : Fin N) (B : Set ℝ) (n : ℕ) : Set (Space N) :=
  {x | Int.fract (x i) ∈ B ∧ ∀ j, -(n:ℝ) ≤ x j ∧ x j < (n:ℝ)}

private def rowPair {N : ℕ} (i : Fin N) (n : ℕ) (q : ℤ × (ℝ × ℝ)) :
    Space N × Space N :=
  (fun j => if j = i then (q.1 : ℝ) + q.2.1 else -(n : ℝ),
   fun j => if j = i then (q.1 : ℝ) + q.2.2 else (n : ℝ))

private lemma fract_of_Ico {x : ℝ} {k : ℤ}
    (h : x - (k : ℝ) ∈ Ico (0 : ℝ) 1) :
    Int.fract x = x - (k : ℝ) := by
  have hk : ⌊x⌋ = k := by
    apply Int.floor_eq_iff.mpr
    constructor
    · linarith [h.1]
    · linarith [h.2]
  rw [Int.fract, hk]

private lemma row_is_boxes {N : ℕ} (i : Fin N) (B : Set ℝ)
    (hsub : B ⊆ Ico (0 : ℝ) 1)
    (hF : ∃ F : Finset (ℝ × ℝ), B = ⋃ p ∈ F, Ico p.1 p.2)
    (n : ℕ) : Boxes (row i B n) := by
  classical
  obtain ⟨F, hF⟩ := hF
  let K := Finset.Ico (-(n : ℤ)) (n : ℤ)
  refine ⟨(K ×ˢ F).image (rowPair i n), ?_⟩
  ext x
  simp only [row, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    have hxi := hx.1
    rw [hF] at hxi
    simp only [Set.mem_iUnion] at hxi
    obtain ⟨p, hp, hxp⟩ := hxi
    have hk : ⌊x i⌋ ∈ K := by
      apply Finset.mem_Ico.mpr
      constructor
      · apply Int.le_floor.mpr
        simpa using (hx.2 i).1
      · apply Int.floor_lt.mpr
        simpa using (hx.2 i).2
    refine ⟨rowPair i n (⌊x i⌋, p), ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨(⌊x i⌋, p), Finset.mem_product.mpr ⟨hk, hp⟩, rfl⟩
    · intro j
      by_cases hj : j = i
      · subst j
        change p.1 ≤ x i - (⌊x i⌋ : ℝ) ∧
          x i - (⌊x i⌋ : ℝ) < p.2 at hxp
        simp [rowPair]
        constructor <;> linarith [hxp.1, hxp.2]
      · simpa [rowPair, hj] using hx.2 j
  · rintro ⟨p, hp, hx⟩
    obtain ⟨⟨k, q⟩, hkq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hk, hq⟩ := Finset.mem_product.mp hkq
    have hk' : -(n : ℤ) ≤ k ∧ k < (n : ℤ) :=
      Finset.mem_Ico.mp hk
    have hklo : -(n : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk'.1
    have hkhi : (k : ℝ) + 1 ≤ (n : ℝ) := by
      have h : k + 1 ≤ (n : ℤ) := by omega
      exact_mod_cast h
    have hi : (k : ℝ) + q.1 ≤ x i ∧ x i < (k : ℝ) + q.2 := by
      simpa [rowPair] using hx i
    have ht : x i - (k : ℝ) ∈ B := by
      rw [hF]
      simp only [Set.mem_iUnion]
      refine ⟨q, hq, ?_⟩
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have ht' := hsub ht
    constructor
    · rw [fract_of_Ico ht']
      exact ht
    · intro j
      by_cases hj : j = i
      · subst j
        constructor <;> linarith [ht'.1, ht'.2]
      · simpa [rowPair, hj] using hx j

private lemma box_volume_pos {N : ℕ} (a b : Space N)
    (hab : ∀ j, a j < b j) :
    0 < volume {x : Space N | ∀ j, a j ≤ x j ∧ x j < b j} := by
  let U : Set (Space N) :=
    ⋂ j : Fin N, (fun x : Space N => x j) ⁻¹' Ioo (a j) (b j)
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_Ioo.preimage (continuous_apply j)
  have hne : U.Nonempty := by
    refine ⟨fun j => (a j + b j) / 2, ?_⟩
    apply Set.mem_iInter.mpr
    intro j
    change a j < (a j + b j) / 2 ∧ (a j + b j) / 2 < b j
    constructor <;> linarith [hab j]
  have hsub : U ⊆ {x : Space N | ∀ j, a j ≤ x j ∧ x j < b j} := by
    intro x hx j
    have hj : x j ∈ Ioo (a j) (b j) := Set.mem_iInter.mp hx j
    exact ⟨hj.1.le, hj.2⟩
  exact lt_of_lt_of_le (ho.measure_pos volume hne) (measure_mono hsub)

private lemma boxes_measurable_pos {N : ℕ} {E : Set (Space N)}
    (hb : Boxes E) (hne : E.Nonempty) :
    MeasurableSet E ∧ 0 < volume E := by
  classical
  obtain ⟨F, hF⟩ := hb
  let C : Space N × Space N → Set (Space N) :=
    fun p => {x | ∀ j, p.1 j ≤ x j ∧ x j < p.2 j}
  have hE : E = ⋃ p : ↥F, C p.val := by
    rw [hF]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨⟨p, hp⟩, hx⟩
    · rintro ⟨p, hx⟩
      exact ⟨p.val, p.property, hx⟩
  constructor
  · rw [hE]
    refine MeasurableSet.iUnion fun p => ?_
    have hC : C p.val =
        ⋂ j : Fin N, (fun x : Space N => x j) ⁻¹' Ico (p.val.1 j) (p.val.2 j) := by
      ext x
      simp [C]
    rw [hC]
    refine MeasurableSet.iInter fun j => ?_
    exact measurableSet_Ico.preimage (measurable_pi_apply j)
  · obtain ⟨x, hx⟩ := hne
    rw [hE] at hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    have hab : ∀ j, p.val.1 j < p.val.2 j := by
      intro j
      exact lt_of_le_of_lt (hp j).1 (hp j).2
    have hsub : C p.val ⊆ E := by
      rw [hE]
      exact Set.subset_iUnion (fun q : ↥F => C q.val) p
    exact lt_of_lt_of_le (box_volume_pos p.val.1 p.val.2 hab)
      (measure_mono hsub)

private lemma row_nonempty {N : ℕ} (i : Fin N) (B : Set ℝ)
    (hsub : B ⊆ Ico (0 : ℝ) 1) (hne : B.Nonempty)
    (n : ℕ) (hn : 1 ≤ n) : (row i B n).Nonempty := by
  obtain ⟨t, ht⟩ := hne
  have ht' := hsub ht
  have ht0 : t - ((0 : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1 := by
    simpa using ht'
  have hfract : Int.fract t = t := by
    simpa using fract_of_Ico ht0
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  refine ⟨fun _ => t, ?_⟩
  change Int.fract t ∈ B ∧ ∀ _ : Fin N, -(n : ℝ) ≤ t ∧ t < (n : ℝ)
  rw [hfract]
  refine ⟨ht, fun _ => ?_⟩
  exact ⟨by linarith [ht'.1], lt_of_lt_of_le ht'.2 hn'⟩

private lemma row_bounded {N : ℕ} (i : Fin N) (B : Set ℝ) (n : ℕ) :
    Bornology.IsBounded (row i B n) := by
  have hc : IsCompact
      (Icc (fun _ : Fin N => -(n : ℝ)) (fun _ : Fin N => (n : ℝ))) :=
    isCompact_Icc
  apply hc.isBounded.subset
  intro x hx
  exact ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2.le⟩

theorem row_boxes {N : ℕ} (i : Fin N) (B : Set ℝ) (hsub : B ⊆ Ico (0:ℝ) 1)
    (hF : ∃ F : Finset (ℝ × ℝ), B = ⋃ p ∈ F, Ico p.1 p.2)
    (hne : B.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    Boxes (row i B n) ∧ MeasurableSet (row i B n) ∧ Bornology.IsBounded (row i B n) ∧
    0 < volume (row i B n) := by
  have hb := row_is_boxes i B hsub hF n
  have he := row_nonempty i B hsub hne n hn
  obtain ⟨hm, hp⟩ := boxes_measurable_pos hb he
  exact ⟨hb, hm, row_bounded i B n, hp⟩

end Dilation
