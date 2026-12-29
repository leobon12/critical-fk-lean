import CriticalFK.P471Approach
import CriticalFK.P471TourMeas
import CriticalFK.P471PrefixClock

/-! Exact equality of recovered clocks for the target sequences in Q17. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

def clockPrefixEvent (c : ℝ) (w : LabelData × (S05.D × Fld dWin)) : Prop :=
  let d := S07.freshMarked w.2.1 w.1.2.1
  let dn := fun n => S07.freshMarked w.2.1 (w.1.2.2 n)
  let g := geo c d.1.2 d.2 w.2.2
  let gn := fun n => geo c d.1.2 (dn n).2 w.2.2
  ∀ S, ∀ᶠ n in atTop, ∃ H : CommonPrefix d (dn n) g (gn n) S,
    ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 (dn n) (gn n) (H.time r)

theorem sequenceBase_clock (happroach : Q17_approach) (htransport : Q13_transport)
    {μ : Measure LabelData} (hμ : LabelSequence μ) (c : ℝ) :
    ∀ᵐ w ∂(sequenceBase μ).prod (levelLaw c),
      clockPrefixEvent c (MeasurableEquiv.prodAssoc w) := by
  have := sequenceBase_probability hμ
  have ht := sequenceBase_targets hμ
  have hg := ae_toured_random htransport (sequenceBase μ) c
    measurable_sequenceSource measurable_sequenceTarget (ht.mono fun _ h => h.1)
  have hgn : ∀ n, ∀ᵐ w ∂(sequenceBase μ).prod (levelLaw c),
      Toured (geo c (sequenceSource w.1) (sequenceTargets w.1 n) w.2) := fun n =>
    ae_toured_random htransport (sequenceBase μ) c measurable_sequenceSource
      (measurable_sequenceTargets n) (ht.mono fun _ h => (h.2.1 n).1)
  have ha := happroach μ c hμ
  rw [sequenceLaw_eq] at ha
  have ha' := ae_of_ae_map MeasurableEquiv.prodAssoc.measurable.aemeasurable ha
  have : IsProbabilityMeasure (levelLaw c) :=
    P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  filter_upwards [ha', hg, ae_all_iff.2 hgn,
    Measure.quasiMeasurePreserving_fst.ae ht] with w ha hg hgn ht
  intro S
  let d := S07.freshMarked w.1.2 w.1.1.2.1
  let dn := fun n => S07.freshMarked w.1.2 (w.1.1.2.2 n)
  have hd : P112.Marks d := ht.1
  have hdn : ∀ n, P112.Marks (dn n) := fun n => (ht.2.1 n).1
  have hcol := target_collar_eventually (d := d) hd hg.fair.1
    (fun n => (ht.2.1 n).1.2.1) ht.2.2 S
  filter_upwards [ha S, hcol] with n hn hcol
  obtain ⟨T, hT⟩ := hn
  obtain ⟨H, -⟩ := commonPrefix_of_sameUntil hd (hdn n) rfl
    hg.fair.1 (hgn n).fair.1 hT hcol
  exact ⟨H, fun r hr => H.clock hd (hdn n) hg (hgn n) rfl 2 hr⟩

/-- On every fixed finite prefix, nearby targets have the same quantum clock. -/
theorem sequenceLaw_clock (happroach : Q17_approach) (htransport : Q13_transport)
    {μ : Measure LabelData} (hμ : LabelSequence μ) (c : ℝ) :
    ∀ᵐ w ∂sequenceLaw μ c, clockPrefixEvent c w := by
  rw [sequenceLaw_eq]
  exact MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff.2
    (sequenceBase_clock happroach htransport hμ c)

#print axioms sequenceLaw_clock
end CriticalFK.P471
