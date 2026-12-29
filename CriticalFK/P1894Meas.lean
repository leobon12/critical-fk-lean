import CriticalFK.P1894Number
import CriticalFK.P223Loops
import CriticalFK.P1166Measurable
import CriticalFK.P203SignedReadout

/-! P1894: the numbers of the loops are Borel functions of the wall system. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1894
open S10

theorem slot_set {B : Set S10.Wall} (hB : MeasurableSet B) (n : ℕ) : MeasurableSet {S : WallSystem | ∃ W, S n = some W ∧ W ∈ B} := by
  have h : MeasurableSet ((some : S10.Wall → Option S10.Wall) '' B) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
  have e : {S : WallSystem | ∃ W, S n = some W ∧ W ∈ B} = (fun S : WallSystem => S n) ⁻¹' (some '' B) := by
    ext S; exact ⟨fun ⟨W, h1, h2⟩ => ⟨W, h2, h1.symm⟩, fun ⟨W, h1, h2⟩ => ⟨W, h2.symm, h1⟩⟩
  rw [e]; exact measurable_pi_apply n h

theorem fits_set (V : Window) (k : ℕ) : MeasurableSet {W : S10.Wall | Fits V k W.loop} := by
  have hl : Measurable fun W : S10.Wall => W.loop := P206.measurable_wallCode.fst
  have h : MeasurableSet {L : ST3.Loop | Fits V k L} :=
    (P38.measurableSet_trace_subset_open (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen)).inter
      ((P223.measurable_loop_meet_compact isClosed_closedBall.isCompact).inter (measurableSet_le measurable_const P1166.measurable_diameter))
  exact hl h

theorem sole_set (V : Window) (k n : ℕ) : MeasurableSet {S : WallSystem | Sole V S k n} := by
  simp only [Sole, ofPred_and, ofPred_forall]
  exact (slot_set (fits_set V k) n).inter (.iInter fun m => (slot_set (fits_set V k) m).imp (.const _))

theorem has_set (V : Window) (k n : ℕ) : MeasurableSet {S : WallSystem | Has V S k n} := by
  simp only [Has, ofPred_and, ofPred_forall]
  exact (sole_set V k n).inter (.iInter fun l => .iInter fun _ => (sole_set V l n).compl)

theorem left_set (n : ℕ) : MeasurableSet {S : WallSystem | ∃ W, S n = some W ∧ pole ∈ W.left} := slot_set (P223.measurable_mem_left pole) n
theorem right_set (n : ℕ) : MeasurableSet {S : WallSystem | ∃ W, S n = some W ∧ pole ∉ W.left} := slot_set (P223.measurable_mem_left pole).compl n

theorem up_set (V : Window) (k : ℕ) : MeasurableSet {S : WallSystem | Up V S k} := by
  simp only [Up, ofPred_exists, ofPred_and]
  exact .iUnion fun n => (has_set V k n).inter (by simpa only [ofPred_exists, ofPred_and] using left_set n)

theorem dn_set (V : Window) (k : ℕ) : MeasurableSet {S : WallSystem | Dn V S k} := by
  simp only [Dn, ofPred_exists, ofPred_and]
  exact .iUnion fun n => (has_set V k n).inter (by simpa only [ofPred_exists, ofPred_and] using right_set n)

/-- Reference of slot n: is infinity on the left? -/
def ref (S : WallSystem) (n : ℕ) : Bool := decide (∃ W, S n = some W ∧ pole ∈ W.left)

theorem ref_measurable (n : ℕ) : Measurable fun S : WallSystem => ref S n := measurable_to_bool (by
  have : (fun S : WallSystem => ref S n) ⁻¹' {true} = {S | ∃ W, S n = some W ∧ pole ∈ W.left} := by ext S; simp [ref]
  rw [this]; exact left_set n)

end CriticalFK.P1894
