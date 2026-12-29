import CriticalFK.S43Statements

/-! Nested CLE4 on the sphere: agreement with the disks in a fixed window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace CriticalFK.S43

/-- **Exact local coupling.** The nested loops of a large disk and the nested loops of the whole plane can be coupled such that, except on an event
of small probability, they have the same loops (with the same multiplicities) inside a fixed window. Stronger than the weak convergence of
`WholePlane`: it controls all bounded measurable functions of the loops in the window at once, which `S49.E1_loops` needs.
Reason: the additive constant of the field of a large disk is nearly uniform modulo `2λ` near 0, so the two fields, read modulo `2λ`, agree in a
larger window with high probability; there is a loop which separates the two windows; and what lies inside of it is read from the field in the larger
window. owner: P38 (it is part of the construction of the whole-plane law). from: U6_1a, NestedDisk, WholePlane. -/
def WholePlaneLocalCoupling : Prop :=
  ∀ ν : ProbabilityMeasure ST3.LoopCollection, IsWholePlaneNestedCLE4 ν →
    ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ νR : ProbabilityMeasure ST3.LoopCollection,
      IsNestedCLE4In (disk R) νR →
        ∃ P : ProbabilityMeasure (ST3.LoopCollection × ST3.LoopCollection),
          (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.fst = νR ∧
          (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.snd = ν ∧
          (P : Measure (ST3.LoopCollection × ST3.LoopCollection))
            {p | ∃ a : ST3.NonconstantLoop, a.val.trace ⊆ disk r ∧ p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ENNReal.ofReal ε

end CriticalFK.S43
