-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Patterns
public import Dilation.Cutoff
public import Dilation.Ode
public import Dilation.Thresholds
public import Dilation.Planar
public import Dilation.MeanLaw
public import Dilation.TimeBall
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

private theorem extinction {N : ℕ} {f : Profile} {θ : ℝ} {H : Heat}
    {U : PeriodicFlow} {F : Evolution N} (hc : CauchyTheory f H U F) (hb : Bistable f θ)
    {a : State N} (ha : Admissible a) {T c : ℝ} (ht : 0 ≤ T)
    (hlt : c < θ) (h : ∀ x, F a T x ≤ c) : Extinct (F a) := by
  have hsol := (hc.solves a ha).2.1
  have hc₀ := ((hsol T ht).2 0).1.trans (h 0)
  obtain ⟨y, hy₀, hy, hd, hcmp⟩ := hc.scalar c ⟨hc₀, hlt.le.trans hb.inside.2.le⟩
  have hy' := (scalar_limits hb.smooth.continuousOn hb.inside hb.neg hb.pos hy hd).1
    (hy₀.trans_lt hlt)
  intro ε he
  have htend : Tendsto (fun t : ℝ => y (t-T)) atTop (𝓝 0) :=
    hy'.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id |>.congr
      (fun x => (sub_eq_add_neg x T).symm))
  filter_upwards [eventually_ge_atTop T, htend.eventually (gt_mem_nhds he)] with t htt hε
  intro x
  rw [abs_of_nonneg ((hsol t (ht.trans htt)).2 x).1]
  exact (hcmp a ha T ht h t htt x).trans_lt hε

private theorem disjoint_outcomes {N : ℕ} {v : ℝ → State N}
    (he : Extinct v) (hi : Invades v) : False := by
  obtain ⟨t, h₁, h₂⟩ := ((he (1/3) (by norm_num)).and
    (hi 1 one_pos (1/3) (by norm_num))).exists
  linarith [(abs_lt.mp (h₁ 0)).2, (abs_lt.mp (h₂ 0 (by simp))).1]

private theorem finish {N : ℕ} {F : Evolution N} (ahr : AHR F)
    (E : Set (Space N)) (hbox : Boxes E) (hm : MeasurableSet E)
    (hb : Bornology.IsBounded E) (hv : 0 < volume E) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hi : Invades (trial F E a)) (he : Extinct (trial F E b)) :
    Reversal F := by
  obtain ⟨hext, hinv, hs, hl⟩ := ahr E hm hb hv
  have hd : Disjoint {μ : ℝ | 0 < μ ∧ Extinct (trial F E μ)}
      {μ : ℝ | 0 < μ ∧ Invades (trial F E μ)} :=
    disjoint_left.mpr fun _ hx hy => disjoint_outcomes hx.2 hy.2
  have hb' := ha.trans hab
  obtain ⟨r,s,t,hr,hra,has,hsb,hbt,hrE,hrI,hsE,hsI,htE,htI⟩ :=
    three_gaps _ _ hext hinv hd hs hl ha hab ⟨ha,hi⟩ ⟨hb',he⟩
  exact ⟨E,hbox,hm,hb,hv,a,b,ha,hab,hi,he,r,s,t,hr,hra,has,hsb,hbt,
    ⟨fun h => hrE ⟨hr,h⟩, fun h => hrI ⟨hr,h⟩⟩,
    ⟨fun h => hsE ⟨ha.trans has,h⟩, fun h => hsI ⟨ha.trans has,h⟩⟩,
    ⟨fun h => htE ⟨hb'.trans hbt,h⟩, fun h => htI ⟨hb'.trans hbt,h⟩⟩⟩

/-- Theorem 1.1. Dilating one and the same finite union of boxes gives
invasion and then extinction, with three intervening threshold regimes. -/
theorem dilation_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : UnitData g) (hm : avg g = θ) (hneg : Phi H f g < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  obtain ⟨L, hf⟩ := bounds_of_smooth hb.smooth
  obtain ⟨B, hB, hne, a,b,s,t,lo,hi,ha,hab,hs,ht,hlo,hhi,hgood,hbad⟩ :=
    opposite_sides pde.heat hb hf
      (fun P hP q hq => mean_law pde.heat hf hq (pde.source P hP q hq)) hg hm hneg
  let i : Fin N := ⟨0,hN⟩
  have hd := stripe_data hB
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min hhi hb.inside.2)
  obtain ⟨hαh,hα1⟩ := lt_min_iff.mp hα'
  obtain ⟨R,hR,hinv⟩ := ball_after pde hb.inside aw α ⟨hα,hα1⟩
  have hT : 0 ≤ a^2*s := by positivity
  obtain ⟨n, hn, hcmp⟩ := compare_row pde hf i hd ha hT hR (sub_pos.mpr hαh)
  obtain ⟨hbox,hmE,hbE,hvE⟩ := row_boxes i B hB.1 hB.2 hne n hn
  refine finish ahr (row i B n) hbox hmE hbE hvE ha hab ?_ ?_
  · apply hinv _ (stripe_order i hd ha n).1 (a^2*s) hT
    intro x hx
    have h := hcmp x hx
    rw [pde.planar hf i a ha _ hd s hs.le x] at h
    change α ≤ trial F (row i B n) a (a^2*s) x
    linarith only [h, hgood (x i / a)]
  · have hbp := ha.trans hab
    obtain ⟨h₁,h₂,h₃⟩ := stripe_order i hd hbp n
    have ht' : 0 ≤ b^2*t := by positivity
    apply extinction pde hb h₁ ht' hlo
    intro x
    apply (pde.ordered _ _ h₁ h₂ h₃ _ ht' x).trans
    rw [pde.planar hf i b hbp _ hd t ht.le x]
    exact hbad _

end Dilation
