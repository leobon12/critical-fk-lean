import CriticalFK.P659Weights
import CriticalFK.S48StatementsSphere
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The deterministic cut readout on the original Palm sample. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01 S03

theorem sample_class_measurable (n : ℕ+) : Measurable (fun y : ST1.Sample n => y.1) :=
  P191.measurable_sigma_out _ (fun _ => measurable_const)

theorem palmWeight_measurable (P : ℝ) : Measurable (palmWeight P) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) → ℝ≥0∞ := fun M =>
    palmWeight P ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩
  exact (measurable_of_countable f).comp ((sample_class_measurable _).comp measurable_fst)

def emptyCode : P191.CutCode :=
  ⟨(0,0), ⟨⟨fun i => Fin.elim0 i, by simp⟩, pointDisk, pointDisk⟩⟩

def readCode (x : PalmSample) : P191.CutCode :=
  ((selectedCut (markedLoop x) (palmBlue x) (palmRed x)).map
    (Sigma.mk (palmBlue x, palmRed x))).getD emptyCode

theorem readCode_measurable : Measurable readCode := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) → P191.CutCode := fun M =>
    readCode ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩
  exact (measurable_of_countable f).comp
    ((sample_class_measurable _).comp measurable_fst)

theorem readCode_of_selected {x : PalmSample}
    {q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x))}
    (hq : selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q) :
    readCode x = ⟨(palmBlue x,palmRed x),q⟩ := by
  simp [readCode,hq]

theorem weight_support {P : ℝ} {x : PalmSample} (hx : palmWeight P x ≠ 0) :
    x.2.2.2 = false ∧ 0 < palmBlue x ∧ centralWindow (palmBlue x) (palmRed x) := by
  by_contra h
  exact hx (by simp [palmWeight,h])

theorem readCode_perimeters (hr : S03.U3_ring) {P : ℝ} {x : PalmSample}
    (hx : palmWeight P x ≠ 0) :
    (readCode x).1 = (palmBlue x,palmRed x) := by
  obtain ⟨q,hq⟩ := P85.selected_exists hr (m := markedLoop x) (weight_support hx).1 rfl rfl
  rw [readCode_of_selected hq]

theorem readCode_cut (hr : S03.U3_ring) {P : ℝ} {x : PalmSample}
    (hx : palmWeight P x ≠ 0) :
    ∃ e, S48.CutDarts
      ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 (readCode x) e := by
  obtain ⟨q,hq⟩ := P85.selected_exists hr (m := markedLoop x) (weight_support hx).1 rfl rfl
  rw [readCode_of_selected hq]
  exact S48.cutDarts_of_ringCut (weight_support hx).1 rfl _ (P85.selected_spec hq)

theorem pairLaw_readCode_cut (hr : S03.U3_ring) (P : ℝ) :
    ∀ᵐ x ∂pairLaw P, ∃ e, S48.CutDarts
      ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 (readCode x) e := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => readCode_cut hr hx

/-- At a counted start the readout is precisely the cut Dirac. -/
theorem cutDirac_readCode (hr : S03.U3_ring) (x : PalmSample)
    (hb : x.2.2.2 = false) :
    P191.cutDirac x.2.1.1.1 (markedLoop x).loop x.2.2 = Measure.dirac (readCode x) := by
  obtain ⟨q,hq⟩ := P85.selected_exists hr (m := markedLoop x) hb rfl rfl
  rw [readCode_of_selected hq]
  unfold P191.cutDirac
  rw [dif_pos ⟨rfl,hb⟩]
  change P191.cutPoint _ _ (selectedCut (markedLoop x) (palmBlue x) (palmRed x)) = _
  simpa only [palmBlue,palmRed,hq,P191.cutPoint]

end CriticalFK.P659

#print axioms CriticalFK.P659.pairLaw_readCode_cut
