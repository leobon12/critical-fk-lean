import CriticalFK.P471RandomTargets
import CriticalFK.P471SequenceLaw

/-! Q17, step 7: nearby target labels give the same finite initial exploration. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P471

theorem label_injective {ν : Measure ℂ} {s : ℝ} {x : ℂ}
    (hs : 0 < s) (hν : S04.CircleLength ν s) (hx : x ∈ S04.boundaryCircle) :
    InjOn (S04.boundaryLabel ν x) (Ico (0 : ℝ) 1) := by
  intro u hu v hv he
  have h := P91.turn_label hs hν hx hu
  rw [he] at h
  exact h.symm.trans (P91.turn_label hs hν hx hv)

theorem label_goodMarks {ν : Measure ℂ} {s u : ℝ} {x : ℂ}
    (hs : 0 < s) (hν : S04.CircleLength ν s) (hx : x ∈ S04.boundaryCircle)
    (hu : u ∈ Ioo (0 : ℝ) 1) : S44.GoodMarks x (S04.boundaryLabel ν x u) := by
  have h0 : S04.boundaryLabel ν x 0 = x := by
    simpa only [P91.cdf_zero, P91.circleFrom_zero] using
      P91.label_cdf hs hν hx (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  exact ⟨hx, P91.label_mem ν hx u, fun he => hu.1.ne
    (label_injective hs hν hx ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩ (h0.trans he))⟩

abbrev sequenceSource (p : SequenceBase) : ℂ := p.2.2
abbrev sequenceTarget (p : SequenceBase) : ℂ :=
  S04.boundaryLabel p.2.1.2.2 p.2.2 p.1.2.1
abbrev sequenceTargets (p : SequenceBase) (n : ℕ) : ℂ :=
  S04.boundaryLabel p.2.1.2.2 p.2.2 (p.1.2.2 n)

theorem measurable_sequenceSource : Measurable sequenceSource := measurable_snd.snd

theorem measurable_sequenceTarget : Measurable sequenceTarget :=
  P91.measurable_label.comp
    (measurable_snd.fst.snd.snd.prodMk (measurable_snd.snd.prodMk measurable_fst.snd.fst))

theorem measurable_sequenceTargets (n : ℕ) : Measurable fun p => sequenceTargets p n :=
  P91.measurable_label.comp
    (measurable_snd.fst.snd.snd.prodMk (measurable_snd.snd.prodMk
      ((measurable_pi_apply n).comp measurable_fst.snd.snd)))

theorem sequenceBase_labels {μ : Measure LabelData} (hμ : S44.LabelSequence μ) :
    ∀ᵐ p ∂sequenceBase μ, 0 < p.1.1 ∧ 0 < p.1.2.1 ∧ p.1.2.1 < 1 ∧
      (∀ n, 0 < p.1.2.2 n ∧ p.1.2.2 n < 1 ∧ p.1.2.2 n ≠ p.1.2.1) ∧
        Tendsto p.1.2.2 atTop (𝓝 p.1.2.1) := by
  have h := hμ.2
  rw [← sequenceBase_fst hμ] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem sequenceBase_targets {μ : Measure LabelData} (hμ : S44.LabelSequence μ) :
    ∀ᵐ p ∂sequenceBase μ, S44.GoodMarks (sequenceSource p) (sequenceTarget p) ∧
      (∀ n, S44.GoodMarks (sequenceSource p) (sequenceTargets p n) ∧
        sequenceTarget p ≠ sequenceTargets p n) ∧
      Tendsto (sequenceTargets p) atTop (𝓝 (sequenceTarget p)) := by
  filter_upwards [sequenceBase_labels hμ, sequenceBase_good hμ] with p hp hd
  refine ⟨label_goodMarks hp.1 hd.1 hd.2 ⟨hp.2.1, hp.2.2.1⟩, ?_,
    (P91.label_cont hp.1 hd.1 hd.2).continuousAt.tendsto.comp hp.2.2.2.2⟩
  intro n
  have hn := hp.2.2.2.1 n
  refine ⟨label_goodMarks hp.1 hd.1 hd.2 ⟨hn.1, hn.2.1⟩, fun he => hn.2.2 ?_⟩
  exact label_injective hp.1 hd.1 hd.2 ⟨hn.1.le, hn.2.1⟩
    ⟨hp.2.1.le, hp.2.2.1⟩ he.symm

def approachEvent (c : ℝ) (w : LabelData × (S05.D × Fld dWin)) : Prop :=
  ∀ s, ∀ᶠ n in atTop, ∃ t,
    S44.SameUntil w.2.1.2
      (S04.boundaryLabel w.2.1.1.2.2 w.2.1.2 w.1.2.1)
      (S04.boundaryLabel w.2.1.1.2.2 w.2.1.2 (w.1.2.2 n))
      (S44.geo c w.2.1.2 (S04.boundaryLabel w.2.1.1.2.2 w.2.1.2 w.1.2.1) w.2.2)
      (S44.geo c w.2.1.2 (S04.boundaryLabel w.2.1.1.2.2 w.2.1.2 (w.1.2.2 n)) w.2.2) s t

theorem sequenceBase_approach (htarget : S44.Q13_target) (htransport : S44.Q13_transport)
    {μ : Measure LabelData} (hμ : S44.LabelSequence μ) (c : ℝ) :
    ∀ᵐ w ∂(sequenceBase μ).prod (S44.levelLaw c),
      approachEvent c (MeasurableEquiv.prodAssoc w) := by
  have := sequenceBase_probability hμ
  exact approach_random_targets htransport htarget (sequenceBase μ) c
    (x := sequenceSource) (y := sequenceTarget) (yn := sequenceTargets)
    measurable_sequenceSource measurable_sequenceTarget measurable_sequenceTargets
    (sequenceBase_targets hμ)

theorem sequenceLaw_approach (htarget : S44.Q13_target) (htransport : S44.Q13_transport)
    {μ : Measure LabelData} (hμ : S44.LabelSequence μ) (c : ℝ) :
    ∀ᵐ w ∂S44.sequenceLaw μ c, approachEvent c w := by
  rw [sequenceLaw_eq]
  exact MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff.mpr
    (sequenceBase_approach htarget htransport hμ c)

/-- Q17's target-approach assertion, with exactly its two open inputs. -/
theorem Q17_approach_of (htarget : S44.Q13_target) (htransport : S44.Q13_transport) :
    S44.Q17_approach := by
  intro μ c hμ
  exact sequenceLaw_approach htarget htransport hμ c

#print axioms Q17_approach_of

end CriticalFK.P471
