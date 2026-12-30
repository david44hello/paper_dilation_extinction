-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

abbrev Profile := ℝ → ℝ

def UnitData (g : Profile) : Prop :=
  Measurable g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Periodic g 1

def avg (g : Profile) : ℝ := ∫ x in (0:ℝ)..1, g x

def rate (f : Profile) (U : ℝ → Profile) (s : ℝ) := avg (f ∘ U s)

structure Bistable (f : Profile) (θ : ℝ) : Prop where
  inside : θ ∈ Ioo (0:ℝ) 1
  smooth : ContDiffOn ℝ 1 f (Icc 0 1)
  zero : f 0 = 0
  root : f θ = 0
  one : f 1 = 0
  neg : ∀ x ∈ Ioo 0 θ, f x < 0
  pos : ∀ x ∈ Ioo θ 1, 0 < f x
  left : derivWithin f (Icc 0 1) 0 < 0
  right : derivWithin f (Icc 0 1) 1 < 0
  unstable : 0 < deriv f θ
  mass : 0 < ∫ x in (0:ℝ)..1, f x

abbrev Heat := ℝ → Profile → Profile
abbrev PeriodicFlow := ℝ → Profile → ℝ → Profile

def free (H : Heat) (g : Profile) (s : ℝ) : Profile := H s g

def Phi (H : Heat) (f g : Profile) : ℝ :=
  ∫ s in Ioi (0:ℝ), rate f (free H g) s

def kernel (s x y : ℝ) : ℝ :=
  1 + ∑' n : ℕ, 2 * Real.exp (-(4 * Real.pi^2 * ((n:ℝ)+1)^2) * s) *
    Real.cos (2 * Real.pi * ((n:ℝ)+1) * (x-y))

def Test (g : Profile) : Prop :=
  Measurable g ∧ Function.Periodic g 1 ∧ ∃ M : ℝ, ∀ x, |g x| ≤ M

def normalWeight (z : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(z^2) / 4)

def LebesgueData (g : Profile) : Prop :=
  AEMeasurable g volume ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Periodic g 1

/-- Linear heat solution, with the unit-period fundamental solution and
uniqueness against smooth classical solutions. -/
structure HeatTheory (H : Heat) : Prop where
  initial : ∀ g, H 0 g = g
  formula : ∀ g, Test g → ∀ s > 0, ∀ x,
    H s g x = avg (fun y => kernel s x y * g y)
  ae_formula : ∀ g, LebesgueData g → ∀ s > 0, ∀ x,
    H s g x = avg (fun y => kernel s x y * g y)
  convolution : ∀ g, Test g → ∀ s > 0, ∀ x,
    H s g x = ∫ z, normalWeight z * g (x + Real.sqrt s * z)
  regular : ∀ s > 0, ∀ x, ContinuousOn (kernel s x) (Icc 0 1)
  data : ∀ g, UnitData g → ∀ s ≥ 0, UnitData (H s g)
  time : ∀ g, UnitData g → ∀ f, ContinuousOn f (Icc 0 1) →
    Measurable (fun s => if 0 ≤ s then rate f (free H g) s else 0)
  mean : ∀ g, UnitData g → ∀ s ≥ 0, avg (H s g) = avg g
  signed_mean : ∀ g, Test g → ∀ s ≥ 0, avg (H s g) = avg g
  order : ∀ g h, UnitData g → UnitData h → g ≤ h → ∀ s ≥ 0, H s g ≤ H s h
  markov : ∀ g, Test g → ∀ a A : ℝ, (∀ x, |g x - a| ≤ A) →
    ∀ s ≥ 0, ∀ x, |H s g x - a| ≤ A
  classical_unique : ∀ (w : ℝ → Profile),
    ContDiff ℝ 2 (fun z : ℝ × ℝ => w z.1 z.2) →
    (∀ s ≥ 0, Function.Periodic (w s) 1) →
    (∃ M : ℝ, ∀ s ≥ 0, ∀ x, |w s x| ≤ M) →
    (∀ s ≥ 0, ∀ x, HasDerivAt (fun r => w r x) (deriv (deriv (w s)) x) s) →
    (∀ s ≥ 0, Differentiable ℝ (w s) ∧ Differentiable ℝ (deriv (w s))) →
    (∀ s ≥ 0, ∀ x, H s (w 0) x = w s x)

/-- Periodic Duhamel equation. The initial profile can be merely
Lebesgue measurable. The space-time integral is over a finite strip. -/
structure Duhamel (H : Heat) (f g : Profile) (P : ℝ) (U : ℝ → Profile) : Prop where
  initial : U 0 = g
  data : ∀ s > 0, UnitData (U s)
  point : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x,
    IntervalIntegrable (fun r => H (s-r) (f ∘ U (t+r)) x) volume 0 s ∧
    U (t+s) x = H s (U t) x +
      P^2 * ∫ r in (0:ℝ)..s, H (s-r) (f ∘ U (t+r)) x
  joint : ∀ t ≥ 0, ∀ s ≥ 0, Integrable
    (fun z : ℝ × ℝ => H (s-z.2) (f ∘ U (t+z.2)) z.1)
    ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) s)))

def SmallMeasurable (H : Heat) (f : Profile) : Prop :=
  ∃ C p₀ : ℝ, 0 < C ∧ 0 < p₀ ∧
    ∀ (g : Profile), LebesgueData g → ∀ P : ℝ, 0 < P → P ≤ p₀ →
    ∀ U, Duhamel H f g P U → ∀ s ≥ 0,
      (∀ x, |U s x - avg (U s)| ≤ C * Real.exp (-s)) ∧
      |avg (U s) - avg g - P^2 * (∫ r in (0:ℝ)..s, rate f (free H g) r)| ≤ C * P^4 * s^2

abbrev Space (N : ℕ) := Fin N → ℝ

def Boxes {N : ℕ} (E : Set (Space N)) : Prop :=
  ∃ F : Finset (Space N × Space N), E = ⋃ p ∈ F, {x | ∀ i, p.1 i ≤ x i ∧ x i < p.2 i}

abbrev State (N : ℕ) := Space N → ℝ
abbrev Evolution (N : ℕ) := State N → ℝ → State N

def Admissible {N : ℕ} (a : State N) : Prop :=
  AEMeasurable a volume ∧ ∀ x, a x ∈ Icc (0:ℝ) 1

/-- Product Gaussian heat flow in normalized displacement variables. -/
def diffuse {N : ℕ} (t : ℝ) (a : State N) (x : Space N) : ℝ :=
  if t = 0 then a x else
    ∫ z : Space N, (∏ j, normalWeight (z j)) * a (fun j => x j + Real.sqrt t * z j)

/-- The bounded mild Cauchy problem on real N-space. -/
def Solves {N : ℕ} (f : Profile) (a : State N) (v : ℝ → State N) : Prop :=
  v 0 = a ∧ (∀ t ≥ 0, Admissible (v t)) ∧
  ContinuousOn (fun z : ℝ × Space N => v z.1 z.2) (Ioi 0 ×ˢ univ) ∧
  ∀ t > 0, ∀ x, IntervalIntegrable (fun r => diffuse (t-r) (f ∘ v r) x) volume 0 t ∧
    v t x = diffuse t a x + ∫ r in (0:ℝ)..t, diffuse (t-r) (f ∘ v r) x

def coord {N : ℕ} (x : Space N) (i : Fin N) (r : ℝ) : Space N := Function.update x i r

def Barrier {N : ℕ} (L : ℝ) (w : ℝ → State N) : Prop :=
  Continuous (fun p : ℝ × Space N => w p.1 p.2) ∧
  (∀ t ≥ 0, ∀ x, 0 ≤ w t x) ∧
  ∀ t > 0, ∀ x,
    DifferentiableAt ℝ (fun r => w r x) t ∧
    (∀ i, Differentiable ℝ (w t ∘ coord x i) ∧
      Differentiable ℝ (deriv (w t ∘ coord x i))) ∧
    (∑ i, deriv (deriv (w t ∘ coord x i)) (x i)) + L * w t x ≤
      deriv (fun r => w r x) t

def lifted {N : ℕ} (i : Fin N) (P : ℝ) (g : Profile) : State N :=
  fun x => g (x i / P)

def Extinct {N : ℕ} (v : ℝ → State N) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |v t x| < ε

def Invades {N : ℕ} (v : ℝ → State N) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ R → |v t x - 1| < ε

def dilate {N : ℕ} (μ : ℝ) (E : Set (Space N)) : Set (Space N) :=
  (fun x => μ • x) '' E

def start {N : ℕ} (E : Set (Space N)) : State N := E.indicator (fun _ => 1)

def trial {N : ℕ} (F : Evolution N) (E : Set (Space N)) (μ : ℝ) :=
  F (start (dilate μ E))

def Threshold {N : ℕ} (v : ℝ → State N) := ¬ Extinct v ∧ ¬ Invades v

def Reversal {N : ℕ} (F : Evolution N) : Prop :=
  ∃ E : Set (Space N), Boxes E ∧ MeasurableSet E ∧ Bornology.IsBounded E ∧ 0 < volume E ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Invades (trial F E a) ∧ Extinct (trial F E b) ∧
    ∃ r s t : ℝ, 0 < r ∧ r < a ∧ a < s ∧ s < b ∧ b < t ∧
      Threshold (trial F E r) ∧ Threshold (trial F E s) ∧ Threshold (trial F E t)

/-- Standard bounded-data Cauchy theory, including comparison against
scalar solutions and linear supersolutions for differences. -/
structure CauchyTheory {N : ℕ} (f : Profile) (H : Heat)
    (U : PeriodicFlow) (F : Evolution N) : Prop where
  heat : HeatTheory H
  solves : ∀ a, Admissible a → Solves f a (F a)
  unique : ∀ a, Admissible a → ∀ v, Solves f a v → ∀ t ≥ 0, v t = F a t
  ordered : ∀ a b, Admissible a → Admissible b → a ≤ b → ∀ t ≥ 0, F a t ≤ F b t
  orderedAE : ∀ a b, Admissible a → Admissible b →
    a ≤ᵐ[volume] b → ∀ t > 0, F a t ≤ F b t
  comparison : ∀ a b, Admissible a → Admissible b → ∀ L : ℝ,
    (∀ z ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y < z → f z - f y ≤ L * (z-y)) →
    ∀ w : ℝ → State N, Barrier L w → (∀ x, a x - b x ≤ w 0 x) →
      ∀ t ≥ 0, ∀ x, F a t x - F b t x ≤ w t x
  scalar : ∀ c ∈ Icc (0:ℝ) 1, ∃ y : Profile, y 0 = c ∧
    (∀ t ≥ 0, y t ∈ Icc (0:ℝ) 1) ∧ (∀ t ≥ 0, HasDerivAt y (f (y t)) t) ∧
    ∀ a, Admissible a → ∀ T ≥ 0, (∀ x, F a T x ≤ c) →
    ∀ t ≥ T, ∀ x, F a t x ≤ y (t-T)
  fromTime : ∀ a b, Admissible a → Admissible b → ∀ T ≥ 0,
    b ≤ F a T → ∀ t ≥ 0, F b t ≤ F a (T+t)
  source : ∀ P > 0, ∀ g, UnitData g → Duhamel H f g P (U P g)
  continuous : ∀ P > 0, ∀ g, UnitData g →
    ContinuousOn (fun z : ℝ × ℝ => U P g z.1 z.2) (Ioi 0 ×ˢ univ)

def ballData {N : ℕ} (α R : ℝ) : State N :=
  {x : Space N | (∑ j, (x j)^2) < R^2}.indicator (fun _ => α)

/-- Large-ball invasion at the initial time, AHR (1.6). -/
def LargeBall {N : ℕ} (θ : ℝ) (F : Evolution N) : Prop :=
  ∀ α ∈ Ioo θ 1, ∃ R > 0, Invades (F (ballData α R))

/-- Alfaro, Hamel and Roques, Prop. 3.2, restricted to the open
sets and their small and large dilation regimes. -/
def AHR {N : ℕ} (F : Evolution N) : Prop :=
  ∀ E : Set (Space N), MeasurableSet E → Bornology.IsBounded E → 0 < volume E →
    IsOpen {μ : ℝ | 0 < μ ∧ Extinct (trial F E μ)} ∧
    IsOpen {μ : ℝ | 0 < μ ∧ Invades (trial F E μ)} ∧
    (∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ ∧ Extinct (trial F E μ)) ∧
    (∀ᶠ μ in atTop, 0 < μ ∧ Invades (trial F E μ))

def wave (a b c x : ℝ) : ℝ :=
  a * Real.cos (2 * Real.pi * x) + b * Real.cos (4 * Real.pi * x) +
  c * Real.cos (6 * Real.pi * x)

def cubic (θ x : ℝ) := x * (1-x) * (x-θ)

def threeModes (θ : ℝ) (x : ℝ) : ℝ :=
  let a := (1-θ)/3
  θ + wave a a a x

def kernelPhi (f g : Profile) : ℝ :=
  ∫ s in Ioi (0:ℝ), avg (fun x => f (avg (fun y => kernel s x y * g y)))

/-- Theorem 1.1. Under (1.2), a Borel 1-periodic profile in [0,1] of mean θ with negative Φ
gives a finite union of boxes with invasion at the smaller scale, extinction at the larger scale
and three threshold dilations in every dimension N ≥ 1. Assumed inputs are CauchyTheory,
LargeBall, AHR. -/
theorem dilation_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : UnitData g) (hm : avg g = θ) (hneg : Phi H f g < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

/-- Theorem 1.1 (measurable data). Under (1.2), reversal and three thresholds hold in every
dimension N ≥ 1 for an everywhere [0,1]-valued Lebesgue-measurable profile with mean θ on [0,1]
and negative kernelPhi. Assumed inputs are CauchyTheory, LargeBall, AHR. -/
theorem measurable_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : AEMeasurable g volume)
    (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) (hm : avg g = θ) (hneg : kernelPhi f g < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

/-- Equation (1.3). Under (1.2), the mean reaction along the heat flow is absolutely integrable
in positive time for [0,1]-valued Lebesgue-measurable 1-periodic data of mean θ. Assumed inputs
are CauchyTheory. -/
theorem correction_integrable {N : ℕ} {θ : ℝ} {f g : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hg : LebesgueData g) (hm : avg g = θ)
    (pde : CauchyTheory f H U F) :
    IntegrableOn (rate f (free H g)) (Ioi 0) := by
  sorry

/-- Corollary 1.2 (1). Under (1.2), strict separation below the tangent in a punctured
neighborhood of θ gives reversal and three thresholds for N ≥ 1. Assumed inputs are
CauchyTheory, LargeBall, AHR. -/
theorem tangent_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hc : ∀ᶠ x in 𝓝[≠] θ, f x < deriv f θ * (x-θ))
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

/-- Corollary 1.2 (1), example. Under (1.2), if the derivative is differentiable at θ and the
second derivative there is negative, reversal and three thresholds hold for N ≥ 1. Assumed
inputs are CauchyTheory, LargeBall, AHR. -/
theorem concave_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) (hd : DifferentiableAt ℝ (deriv f) θ)
    (hn : deriv (deriv f) θ < 0)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

/-- Corollary 1.2 (2). For f(x) = x(1−x)(x−θ) and 265/608 < θ < 1/2, reversal and three
thresholds hold for N ≥ 1. Assumed inputs are CauchyTheory, LargeBall, AHR. -/
theorem cubic_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hl : 265 / 608 < θ) (hu : θ < 1/2)
    (pde : CauchyTheory (cubic θ) H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

/-- Corollary 1.2 (2), reaction. The cubic f(x) = x(1−x)(x−θ) satisfies (1.2) for 265/608 < θ <
1/2. -/
theorem cubic_bistable {θ : ℝ} (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    Bistable (cubic θ) θ := by
  sorry

/-- Corollary 1.2 (2), calculation. For the cubic and θ plus the first three cosine modes of
equal amplitude (1−θ)/3, the correction multiplied by 4π² is ((1−θ)/3)² times (265−608θ)/1008.
Assumed inputs are HeatTheory. -/
theorem cubic_value {H : Heat} (hH : HeatTheory H) (θ : ℝ) :
    4 * Real.pi^2 * Phi H (cubic θ) (threeModes θ) =
      ((1-θ)/3)^2 / 1008 * (265 - 608*θ) := by
  sorry

/-- Corollary 1.2 (2), profile. For the cubic with 265/608 < θ < 1/2, the three-mode profile is
Borel, [0,1]-valued and 1-periodic, has mean θ and gives a negative correction. Assumed inputs
are HeatTheory. -/
theorem cubic_pattern {H : Heat} (hH : HeatTheory H) {θ : ℝ}
    (hl : 265 / 608 < θ) (hu : θ < 1/2) :
    UnitData (threeModes θ) ∧ avg (threeModes θ) = θ ∧
    Phi H (cubic θ) (threeModes θ) < 0 := by
  sorry

/-- Lemma 3.1. For f of class C¹ on [0,1] there are C, p₀ > 0 giving the oscillation and
mean-expansion estimates for every rescaled Duhamel solution with [0,1]-valued
Lebesgue-measurable 1-periodic data, 0 < P ≤ p₀ and s ≥ 0. Assumed inputs are HeatTheory. -/
theorem small_period {H : Heat} (hH : HeatTheory H) {f : Profile}
    (hc : ContDiffOn ℝ 1 f (Icc 0 1)) : SmallMeasurable H f := by
  sorry

/-- Lemma 3.1 (physical variables). For f of class C¹ on [0,1] there are C, p₀ > 0 giving both
estimates for the real-line evolution with [0,1]-valued Lebesgue-measurable 1-periodic profile,
0 < P ≤ p₀ and s ≥ 0, rescaling space by P and time by P². Assumed inputs are CauchyTheory. -/
theorem physical_period {f : Profile} {H : Heat} {U : PeriodicFlow} {F : Evolution 1}
    (hc : ContDiffOn ℝ 1 f (Icc 0 1)) (pde : CauchyTheory f H U F) :
    ∃ C p₀ : ℝ, 0 < C ∧ 0 < p₀ ∧
    ∀ (g : Profile), LebesgueData g → ∀ P : ℝ, 0 < P → P ≤ p₀ →
    ∀ s ≥ 0,
      let v : Profile := fun x => F (lifted 0 P g) (P^2*s) (fun _ => P*x)
      (∀ x, |v x - avg v| ≤ C * Real.exp (-s)) ∧
      |avg v - avg g - P^2 * (∫ r in (0:ℝ)..s, rate f (free H g) r)| ≤ C * P^4 * s^2 := by
  sorry

/-- Abstract, strict concavity. Under (1.2), strict concavity on a neighborhood of θ
gives reversal and three thresholds for N ≥ 1. Assumed inputs are CauchyTheory,
LargeBall, AHR. -/
theorem strict_concavity_reversal {N : ℕ} (hN : 0 < N) {θ : ℝ} {f : Profile}
    {H : Heat} {U : PeriodicFlow} {F : Evolution N}
    (hb : Bistable f θ) {S : Set ℝ} (hS : S ∈ 𝓝 θ) (h : StrictConcaveOn ℝ S f)
    (pde : CauchyTheory f H U F) (aw : LargeBall θ F) (ahr : AHR F) :
    Reversal F := by
  sorry

end Dilation
