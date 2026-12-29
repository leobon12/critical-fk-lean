import CriticalFK.P495Window
import CriticalFK.P191Regular

/-! P495: the extra sphere-regularity input needed by the full-loop transfer. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S08 S09 S48

/-- An almost sure property of the collection survives counting its marked loops.
No measurability assumption on the property is required. -/
theorem decorated_of_loops {P : Measure ST2.State} {ν : Measure ST3.LoopCollection}
    [SFinite P] [SFinite ν] {q : ST3.LoopCollection → Prop}
    (h : ∀ᵐ Γ ∂ν, q Γ) :
    ∀ᵐ r ∂decoratedLoopPalm P ν, q r.2.1 := by
  have h₁ : ∀ᵐ x ∂P.prod ν, q x.2 := Measure.quasiMeasurePreserving_snd.ae h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h₁)
  let f : DecoratedPalmPoint → ST2.State × ST3.LoopCollection := fun r => (r.1, r.2.1)
  have mf : Measurable f := by fun_prop
  unfold decoratedLoopPalm
  refine P189.ae_bind P170.decorated_measurable.aemeasurable
    (N := f ⁻¹' N) (mf hNm) (fun r hr => ?_) ?_
  · by_contra hc
    exact hr (hN hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    have mg : Measurable (fun y : ST3.Loop × Bool => (x.1, x.2, y.1, y.2)) := by fun_prop
    rw [Measure.map_apply mg (mf hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun y hy => hx hy)

/-- The named sphere-law statement supplies regularity on any actual cut-record law. -/
theorem record_sphere_regular (hSphere : CriticalFK.S02.CLE4SphereLaw)
    {J : Measure CutRecord} (hJ : J.map Prod.fst = criticalDecoratedPalm) :
    ∀ᵐ r ∂J, r.1.2.1.IsSimpleDisjoint := by
  apply ae_of_ae_map (μ := J) measurable_fst.aemeasurable
    (p := fun r : DecoratedPalmPoint => r.2.1.IsSimpleDisjoint)
  rw [hJ]
  exact decorated_of_loops hSphere.2.2.2.1

/-- Proposed strengthened E3. Its new clause concerns the original sphere collection. -/
def LengthAgreementWithSphere : Prop :=
  ∀ J : Measure CutRecord, J.map Prod.fst = criticalDecoratedPalm →
    J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) →
    AEMeasurable Prod.fst J → AEMeasurable recordPair J →
    (∀ᵐ r ∂J, r.Valid 2) →
    ∀ᵐ r ∂J, r.1.2.1.IsSimpleDisjoint ∧
      (∀ side, RegularDisk (sideDisk (recordPair r) side 0)) ∧
      ∀ (side : Bool) (i : ST3.Occurrence (r.2.2.2 side))
          (j : ST3.Occurrence r.1.2.1),
        (ST3.occurrenceLoop j).trace = closureExtension (r.2.2.1 side) ''
          {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop i).trace} →
        intrinsicLength r.1.1 (ST3.occurrenceLoop j) =
          r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (ST3.occurrenceLoop i)

theorem LengthAgreementWithSphere_of (hLength : CriticalFK.S48.LengthAgreement)
    (hSphere : CriticalFK.S02.CLE4SphereLaw) : LengthAgreementWithSphere := by
  intro J h₁ h₂ m₁ m₂ hv
  exact (record_sphere_regular hSphere h₁).and (hLength J h₁ h₂ m₁ m₂ hv)

#print axioms decorated_of_loops
#print axioms LengthAgreementWithSphere_of
end CriticalFK.P495
