-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Dilation.Measurable
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Dilation

/-- A concrete nonconstant example at θ = 9/20. -/
theorem example_reaction : Bistable (cubic (9/20)) (9/20) ∧
    threeModes (9/20) 0 = 1 ∧ threeModes (9/20) (1/2) ≠ 1 := by
  refine ⟨cubic_bistable (by norm_num) (by norm_num), ?_, ?_⟩
  · norm_num [threeModes, wave]
  · unfold threeModes wave
    rw [show 2 * Real.pi * (1/2) = Real.pi by ring,
      show 4 * Real.pi * (1/2) = 2 * Real.pi by ring,
      show 6 * Real.pi * (1/2) = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi, Real.cos_two_pi]
    norm_num

/-- At θ = 9/20 the explicit profile meets the data and sign conditions
of the main theorem for every heat operator with the stated properties. -/
theorem example_profile {H : Heat} (hH : HeatTheory H) :
    Bistable (cubic (9/20)) (9/20) ∧ UnitData (threeModes (9/20)) ∧
    avg (threeModes (9/20)) = 9/20 ∧ Phi H (cubic (9/20)) (threeModes (9/20)) < 0 :=
  ⟨example_reaction.1, cubic_pattern hH (by norm_num) (by norm_num)⟩

end Dilation
