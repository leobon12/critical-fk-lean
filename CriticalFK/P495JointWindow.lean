import CriticalFK.P495Joint
import CriticalFK.P495Window

/-! P495: restricting the joint finite cut law to the tested perimeter window. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

theorem finiteMarked_size (m : ℕ) :
    ∀ᵐ x ∂finiteMarkedLaw m, (x.1.1 : ℕ) = m + 1 := by
  have hm : Measurable (fun x : FiniteMarked => (x.1.1 : ℕ)) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  have hN : MeasurableSet {x : FiniteMarked | ¬ (x.1.1 : ℕ) = m + 1} :=
    (hm (measurableSet_singleton (m + 1))).compl
  rw [ae_iff, finiteMarkedLaw, Measure.bind_apply hN P191.countingKernel_measurable.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [P191.finiteSphere_size m] with x hx
  have hmk : Measurable (fun p : SourceLoop x × Bool => (⟨x, p⟩ : FiniteMarked)) :=
    P191.symm_measurable.comp (P191.insertLoop_measurable x)
  rw [Measure.map_apply hmk hN]
  have he : (fun p : SourceLoop x × Bool => (⟨x, p⟩ : FiniteMarked)) ⁻¹'
      {y : FiniteMarked | ¬ (y.1.1 : ℕ) = m + 1} = ∅ := by
    ext p
    simp [hx]
  simp only [he, measure_empty, Pi.zero_apply]

/-- The code remembers which of its two perimeters the finite marked law tests. -/
def codeSideWindow (a b : ℝ) (m : ℕ) : Set (P191.CutCode × Bool) :=
  {q | S03.scaleWindow a b (m + 1) (if q.2 then q.1.1.2 else q.1.1.1)}

def finiteJointWindow (a b : ℝ) (m : ℕ) : Measure (FiniteMarked × P191.CutCode) :=
  (cutJoint m).restrict (cutRead ⁻¹' codeSideWindow a b m)

theorem cutJoint_window_events (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (m : ℕ) :
    cutRead ⁻¹' codeSideWindow a b m =ᵐ[cutJoint m]
      Prod.fst ⁻¹' {x : FiniteMarked |
        a ≤ markedDegree x / S03.B x.1.1 ∧ markedDegree x / S03.B x.1.1 ≤ b} := by
  have hsize : ∀ᵐ x ∂cutJoint m, (x.1.1.1 : ℕ) = m + 1 :=
    ae_of_ae_map measurable_fst.aemeasurable
      (p := fun x : FiniteMarked => (x.1.1 : ℕ) = m + 1)
      (cutJoint_fst hRing m ▸ finiteMarked_size m)
  filter_upwards [cutJoint_actual hRing m, hsize] with x hx hs
  obtain ⟨t, e, he⟩ := hx
  have hk := congrArg Prod.fst he.2.2.1
  have hl := congrArg Prod.snd he.2.2.1
  apply propext
  change S03.scaleWindow a b (m + 1) (if x.1.2.2 then x.2.1.2 else x.2.1.1) ↔ _
  rw [hk, hl]
  simp only [S03.scaleWindow, mem_preimage, mem_ofPred_eq, markedDegree, hs]

theorem finiteJointWindow_fst (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (m : ℕ) :
    (finiteJointWindow a b m).map Prod.fst = finiteWindowLaw a b m := by
  rw [finiteJointWindow, Measure.restrict_congr_set (cutJoint_window_events hRing a b m),
    ← Measure.restrict_map measurable_fst (P191.measurable_window a b), cutJoint_fst hRing]
  rfl

theorem finiteJointWindow_read (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (m : ℕ) :
    (finiteJointWindow a b m).map cutRead =
      ((P191.fillingIntensity (m + 1)).prod S08.fairSide).restrict (codeSideWindow a b m) := by
  rw [finiteJointWindow, ← Measure.restrict_map measurable_cutRead .of_discrete, cutJoint_read hRing]

theorem normalized_finiteJointWindow_fst (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (m : ℕ) :
    (normalizedFinite (finiteJointWindow a b m)).map Prod.fst =
      normalizedFinite (finiteWindowLaw a b m) := by
  rw [map_normalized _ measurable_fst, finiteJointWindow_fst hRing]

theorem normalized_finiteJointWindow_read (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (m : ℕ) :
    (normalizedFinite (finiteJointWindow a b m)).map cutRead =
      normalizedFinite (((P191.fillingIntensity (m + 1)).prod S08.fairSide).restrict
        (codeSideWindow a b m)) := by
  rw [map_normalized _ measurable_cutRead, finiteJointWindow_read hRing]

#print axioms finiteMarked_size
#print axioms normalized_finiteJointWindow_fst
#print axioms normalized_finiteJointWindow_read
end CriticalFK.P495
