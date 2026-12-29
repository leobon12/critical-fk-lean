import CriticalFK.P495Pairs
import CriticalFK.P495Lift
import CriticalFK.P495Window
import CriticalFK.P495Central

/-! P495: the almost sure exact-pair coupling on the actual cut-record space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

/-- The regularity and length information retained when the pair is lifted to an actual cut. -/
structure RecordGood (r : S08.CutRecord) : Prop where
  valid : r.Valid 2
  simple : r.1.2.1.IsSimpleDisjoint
  length : intrinsicLength r.1.1 r.1.2.2.1 = r.2.1.1.1
  regular : ∀ side, RegularDisk (sideDisk (recordPair r) side 0)
  agreement : ∀ (side : Bool) (i : ST3.Occurrence (r.2.2.2 side)) (j : ST3.Occurrence r.1.2.1),
    (ST3.occurrenceLoop j).trace = S08.closureExtension (r.2.2.1 side) ''
      {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop i).trace} →
    intrinsicLength r.1.1 (ST3.occurrenceLoop j) =
      r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (ST3.occurrenceLoop i)
  central : ∃ i : ST3.Occurrence r.1.2.1, ST3.occurrenceLoop i = r.1.2.2.1
  central_simple : r.1.2.2.1.IsSimple
  central_planar : OnePoint.infty ∉ r.1.2.2.1.trace
  central_null : (r.1.1.2 : Measure ST3.Sphere) r.1.2.2.1.trace = 0

/-- This retains the cut charts and all the conclusions of `LengthAgreement`, as well as
the complete sequence of codes. The finite index `m` corresponds to `m+1` edges. -/
theorem exactPairs_records_along (hpair : CriticalFK.S48.ExactPairs)
    (hcut : CriticalFK.S08.P5_9) (hlength : CriticalFK.S48.LengthAgreement)
    (hSphere : CriticalFK.S02.CLE4SphereLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (side : Bool)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ J : Measure S08.CutRecord,
      J.map Prod.fst = S08.criticalDecoratedPalm ∧
      J.map recordPair = S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
        (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) ∧
      (∀ᵐ q ∂J, RecordGood q) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∃ Q : Measure ((ℕ → P191.CutCode) × S08.CutRecord), IsProbabilityMeasure Q ∧
          (∀ j, Q.map (fun x => x.1 j) =
            normalizedFinite (codeWindow a b side (r (s j) + 1))) ∧
          Q.map Prod.snd = normalizedFinite (recordWindow J a b) ∧
          ∀ᵐ x ∂Q, RecordGood x.2 ∧
            ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (r (s j) + 1) (x.1 j) (recordPair x.2) := by
  obtain ⟨J, j₁, j₂, jv, jm₁, jm₂⟩ := hcut.1
  have hgood : ∀ᵐ q ∂J, RecordGood q := by
    have hlen := record_length j₂ jv
    have hreg := hlength J j₁ j₂ jm₁ jm₂ jv
    filter_upwards [jv, record_sphere_regular hSphere j₁, hlen, hreg,
      record_central_regular hcut hSphere j₁] with q hv hs hl hg hc
    exact ⟨hv, hs, hl, hg.1, hg.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  obtain ⟨s, hs, Q, hQ, h₁, h₂, N, hNm, hN0, hnear⟩ :=
    exactPairs_along hpair ha hab side hr
  have hprob : IsProbabilityMeasure (normalizedFinite (recordWindow J a b)) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_recordPair.aemeasurable).1
    rw [normalized_recordWindow_pair j₂, ← h₂]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hQ
  have hnear' : ∀ᵐ x ∂Q, ∀ ε > 0, ∀ᶠ j in atTop,
      PairNear ε (r (s j) + 1) (x.1 j) x.2 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact hnear x hx
  obtain ⟨R, hR, R₁, R₂, Rnear⟩ := lift_right_ae (Q := Q)
    (P := fun c z => ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (r (s j) + 1) (c j) z)
    (J := normalizedFinite (recordWindow J a b)) measurable_recordPair
    ((normalized_recordWindow_pair j₂ a b).trans h₂.symm) hnear'
  refine ⟨J, j₁, j₂, hgood, s, hs, R, hR, ?_, R₂, ?_⟩
  · intro j
    have e := congrArg (Measure.map (fun c : ℕ → P191.CutCode => c j)) R₁
    rw [Measure.map_map (measurable_pi_apply j) measurable_fst,
      Measure.map_map (measurable_pi_apply j) measurable_fst] at e
    exact e.trans (h₁ j)
  · have hgood' : ∀ᵐ q ∂normalizedFinite (recordWindow J a b), RecordGood q :=
      Measure.ae_smul_measure (ae_restrict_of_ae hgood) _
    have hgoodR := ae_of_ae_map measurable_snd.aemeasurable (R₂ ▸ hgood')
    exact hgoodR.and Rnear

#print axioms exactPairs_records_along
end CriticalFK.P495
