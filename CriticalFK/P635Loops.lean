import CriticalFK.P495Central
import CriticalFK.P635Fan
import CriticalFK.S49Statements2
import CriticalFK.S49Statements1

/-! P635: loop regularity on the original cut-record and fan sample spaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter IGBlueprint
open scoped Classical

namespace CriticalFK.P635
open S49 (flat)

/-- A property of almost every cut record survives adding the two length
marks and the auxiliary lines. No measurability of the property is assumed. -/
theorem ae_fan_record {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hP : S50.IsFan J P) {q : S08.CutRecord → Prop} (hq : ∀ᵐ r ∂J, q r) :
    ∀ᵐ y ∂P, q y.marks.1 := by
  have hm : Measurable S50.Fan.marks := measurable_fst
  apply ae_of_ae_map hm.aemeasurable
    (p := fun z : S50.Marks => q z.1)
  rw [hP.base]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae hq)

/-- The chosen loop in a cut record is locally regular, using the same
whole-plane loop law as the record's Campbell marginal. -/
theorem ae_regular_loop_of (hR : S49.LoopsRemovable) (hN : S49.LoopNames)
    {J : Measure S08.CutRecord} (hJ : S50.IsCut J) :
    ∀ᵐ r ∂J, P614.Regular (flat (S50.Rec.loop r).trace) := by
  obtain ⟨C, _, hC, _, hwhole⟩ := hR
  have hnames : S49.whole = (ST3.cle4Law : Measure ST3.LoopCollection) :=
    congrArg (fun Q : ProbabilityMeasure ST3.LoopCollection => (Q : Measure ST3.LoopCollection)) hN.2.2.2
  rw [hnames] at hwhole
  have h1 := P495.decorated_of_loops (P := (ST2.Pcrit : Measure ST2.State)) hwhole
  have h2 : ∀ᵐ r ∂J, ∀ i : ST3.Occurrence r.1.2.1,
      flat (ST3.occurrenceLoop i).trace ∈ C := by
    apply ae_of_ae_map hJ.2.2.2.1
      (p := fun r : S08.DecoratedPalmPoint =>
        ∀ i : ST3.Occurrence r.2.1, flat (ST3.occurrenceLoop i).trace ∈ C)
    rw [hJ.1]
    exact h1
  have h3 : ∀ᵐ r ∂J, ∃ i : ST3.Occurrence r.1.2.1,
      ST3.occurrenceLoop i = S50.Rec.loop r := by
    apply ae_of_ae_map hJ.2.2.2.1
      (p := fun r : S08.DecoratedPalmPoint =>
        ∃ i : ST3.Occurrence r.2.1, ST3.occurrenceLoop i = r.2.2.1)
    rw [hJ.1]
    exact P495.palm_is_loop
  filter_upwards [h2, h3] with r hr ⟨i, hi⟩
  exact hC _ (hi ▸ hr i)

theorem ae_regular_fan_loop_of (hR : S49.LoopsRemovable) (hN : S49.LoopNames)
    {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hJ : S50.IsCut J) (hP : S50.IsFan J P) :
    ∀ᵐ y ∂P, P614.Regular (flat (S50.Rec.loop y.marks.1).trace) :=
  ae_fan_record hP (ae_regular_loop_of hR hN hJ)

end CriticalFK.P635

#print axioms CriticalFK.P635.ae_fan_record
#print axioms CriticalFK.P635.ae_regular_loop_of
#print axioms CriticalFK.P635.ae_regular_fan_loop_of
