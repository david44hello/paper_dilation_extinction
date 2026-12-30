-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem periodic_ae_real {p g : Profile} (hp : Function.Periodic p 1)
    (hg : Function.Periodic g 1)
    (h : p =ᵐ[volume.restrict (Ico (0:ℝ) 1)] g) :
    ∀ᵐ x : ℝ ∂volume, p x = g x := by
  have hu : ∀ᵐ x : ℝ ∂volume, x ∈ Ico (0:ℝ) 1 → p x = g x :=
    (ae_restrict_iff' measurableSet_Ico).mp h
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ k : ℤ,
      x - (k : ℝ) ∈ Ico (0:ℝ) 1 → p (x - (k : ℝ)) = g (x - (k : ℝ)) := by
    rw [ae_all_iff]
    intro k
    have ht : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)) volume volume := by
      apply measurePreserving_add_right
    simpa only [sub_eq_add_neg] using ht.quasiMeasurePreserving.ae hu
  filter_upwards [hall] with x hx
  have hmem : x - (⌊x⌋ : ℝ) ∈ Ico (0:ℝ) 1 :=
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hper (f : Profile) (hf : Function.Periodic f 1) :
      f x = f (x - (⌊x⌋ : ℝ)) := by
    simpa only [zsmul_eq_mul, mul_one, sub_add_cancel] using
      hf.zsmul ⌊x⌋ (x - (⌊x⌋ : ℝ))
  exact (hper p hp).trans ((hx ⌊x⌋ hmem).trans (hper g hg).symm)

open MeasureTheory.Measure in
private theorem ae_div_real {p g : Profile}
    (h : ∀ᵐ x : ℝ ∂volume, p x = g x) {P : ℝ} (hP : 0 < P) :
    ∀ᵐ x : ℝ ∂volume, p (x / P) = g (x / P) := by
  have hs : MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => P⁻¹ • x)
      (volume : Measure ℝ) (volume : Measure ℝ) := by
    apply quasiMeasurePreserving_smul
    exact inv_ne_zero hP.ne'
  have he : (fun x : ℝ => P⁻¹ • x) = (fun x : ℝ => x / P) := by
    funext x
    rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he] at hs
  exact MeasureTheory.QuasiMeasurePreserving.ae hs h

theorem lift_ae {p g : Profile} (hp : Function.Periodic p 1)
    (hg : Function.Periodic g 1)
    (h : p =ᵐ[volume.restrict (Ico (0:ℝ) 1)] g)
    {N : ℕ} (i : Fin N) {P : ℝ} (hP : 0 < P) :
    lifted i P p =ᵐ[volume] lifted i P g := by
  have hd := ae_div_real (periodic_ae_real hp hg h) hP
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin N => (volume : Measure ℝ)) i).ae hd

end Dilation
