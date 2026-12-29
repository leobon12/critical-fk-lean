import CriticalFK.P1020Interfaces
import InteractingSLE.Spec.Sec5.Aux61OldBTriv

/-! Nonvacuity and bad-branch checks for the new interfaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1020

/-- Revealing the entire field leaves a zero residual on the empty set. -/
theorem full_local_set {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField) (hh : Measurable h) :
    P25.LSet mΩ P h (fun _ => QuantumZipper.H) h (fun _ _ => 0) where
  le := le_rfl
  meas := measurable_const
  rel _ := ⟨Subset.rfl, by simp⟩
  gm := hh
  cond := by
    intro φ
    have hz : (0 : HField) φ = 0 := rfl
    simp only [Set.sdiff_self, sub_self, hz, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, InteractingSLE.Sec5.Aux61OldB.zeroGFFTestCov_empty,
      Real.exp_zero, Complex.ofReal_one]
    rw [condExp_const le_rfl]
  harm := ae_of_all _ fun _ z hz => by simp at hz
  eq := ae_of_all _ fun _ φ hφ => by
    have he : (φ : ℂ → ℝ) = 0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport (fun hz => by simpa using hφ hz)
    have hf : φ = 0 := DFunLike.ext _ _ (congrFun he)
    simp [hf]
  cells := ae_of_all _ fun _ z hz => by simp at hz

/-- A genuine full-set local-set witness with an empty success branch. -/
def SideProbe.empty (D : DiskSample) : SideProbe D := by
  let φ := (P25.exists_chart D.bounded).choose
  have hφ := (P25.exists_chart D.bounded).choose_spec
  have hh := P25.isGFF_fieldH hφ D.bounded.2 D.measurable_h D.law_h
  exact {
    chart := φ
    conformal := hφ
    record := D.mΩ
    G := ∅
    B := fun _ => QuantumZipper.H
    g := fun ω => P25.fieldH hφ D.c (D.h ω)
    v := fun _ _ => 0
    z := Complex.I
    z_inside := by norm_num
    σ := 1
    sign := Or.inl rfl
    local_set := full_local_set D.P _ hh.measurable
    success := MeasurableSet.empty
    avoids := ae_of_all _ fun _ h => h.elim
    bound := ae_of_all _ fun _ h => h.elim
    endpoint := ae_of_all _ fun _ h => h.elim }

theorem interface_witnesses (D : DiskSample) :
    Nonempty (MarkedIntersection D) ∧ Nonempty (StepRecord D) ∧ Nonempty (SideProbe D) :=
  ⟨⟨MarkedIntersection.empty D⟩, ⟨StepRecord.empty D⟩, ⟨SideProbe.empty D⟩⟩

#print axioms full_local_set
#print axioms interface_witnesses

end CriticalFK.P1020
