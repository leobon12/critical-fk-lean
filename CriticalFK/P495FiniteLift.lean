import CriticalFK.P495SideCut
import CriticalFK.P495Record
import CriticalFK.P495SequenceLift

/-! P495: the joint sequence of actual finite cuts and actual limit cut records. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

/-- The marks present in this intermediate lift have their original conditional law.
The subsequent area coupling must replace them before claiming marked nearness. -/
theorem finiteCuts_records_along (hpair : CriticalFK.S48.ExactPairs)
    (hcut : CriticalFK.S08.P5_9) (hlength : CriticalFK.S48.LengthAgreement)
    (hSphere : CriticalFK.S02.CLE4SphereLaw) (hRing : CriticalFK.S03.U3_ring)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (side : Bool)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ J : Measure S08.CutRecord,
      J.map Prod.fst = S08.criticalDecoratedPalm ∧
      J.map recordPair = S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
        (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∃ R : Measure ((ℕ → FiniteMarked) × ((ℕ → P191.CutCode) × S08.CutRecord)),
          IsProbabilityMeasure R ∧
          (∀ j, R.map (fun x => x.1 j) =
            normalizedFinite (finiteSideWindow a b side (r (s j)))) ∧
          R.map (fun x => x.2.2) = normalizedFinite (recordWindow J a b) ∧
          ∀ᵐ x ∂ R, RecordGood x.2.2 ∧
            (∀ j, FiniteCut (x.1 j) (x.2.1 j) ∧ (x.1 j).2.2 = side ∧
              ((x.1 j).1.1 : ℕ) = r (s j) + 1) ∧
            ∀ ε > 0, ∀ᶠ j in atTop,
              PairNear ε (r (s j) + 1) (x.2.1 j) (recordPair x.2.2) := by
  obtain ⟨J, J₁, J₂, -, s, hs, Q, hQ, Q₁, Q₂, Qgood⟩ :=
    exactPairs_records_along hpair hcut hlength hSphere ha hab side hr
  let K : ℕ → Measure (FiniteMarked × P191.CutCode) := fun j =>
    normalizedFinite (finiteSideJoint a b side (r (s j)))
  have K₂ (j : ℕ) : (K j).map Prod.snd = Q.map (fun x => x.1 j) :=
    (normalized_finiteSideJoint_snd hRing a b side (r (s j))).trans (Q₁ j).symm
  have Kprob (j : ℕ) : IsProbabilityMeasure (K j) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1
    rw [K₂ j]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply j).comp measurable_fst).aemeasurable).2 hQ
  have Kgood (j : ℕ) : ∀ᵐ x ∂K j,
      FiniteCut x.1 x.2 ∧ x.1.2.2 = side ∧ (x.1.1.1 : ℕ) = r (s j) + 1 :=
    Measure.ae_smul_measure (finiteSideJoint_good hRing a b side (r (s j))) _
  obtain ⟨R, hR, R₂, Rj, Rgood⟩ := lift_sequence_ae Kprob K₂ Qgood
    (T := fun j x c => FiniteCut x c ∧ x.2.2 = side ∧
      (x.1.1 : ℕ) = r (s j) + 1) Kgood
  refine ⟨J, J₁, J₂, s, hs, R, hR, ?_, ?_, ?_⟩
  · intro j
    have h := congrArg (Measure.map Prod.fst) (Rj j)
    rw [Measure.map_map measurable_fst (by fun_prop)] at h
    exact h.trans (normalized_finiteSideJoint_fst hRing a b side (r (s j)))
  · have h := congrArg (Measure.map Prod.snd) R₂
    rw [Measure.map_map measurable_snd measurable_snd] at h
    exact h.trans Q₂
  · filter_upwards [Rgood] with x hx
    exact ⟨hx.1.1, hx.2, hx.1.2⟩

#print axioms finiteCuts_records_along
end CriticalFK.P495
