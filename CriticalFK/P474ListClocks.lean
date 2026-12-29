import CriticalFK.P474RandomTargets
import CriticalFK.P474RandomRegularity
import CriticalFK.P474MarkedPrefixes
import CriticalFK.P474InversePrefixes

/-! The common-prefix clock statement on the random-list sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem ae_marked_disk_good {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ d ∂S05.J 2 z, S04.CircleLength d.1.1.2.2 (z.1 + z.2) ∧
      d.1.2 ∈ S04.boundaryCircle := by
  have hs := add_pos hz.1 hz.2
  have h : ∀ᵐ d ∂S05.K 2 (z.1 + z.2),
      S04.CircleLength d.1.2.2 (z.1 + z.2) ∧ d.2 ∈ S04.boundaryCircle :=
    P91.sampled_good hs (P149.critical_boundary_good hs)
  rw [← marked_fst z] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

def listSource (w : (ℕ → ℝ) × S05.MarkedD) : ℂ := w.2.1.2

def listTargets (w : (ℕ → ℝ) × S05.MarkedD) (n : ℕ) : ℂ :=
  (freshMarked w.2.1 (w.1 n)).2

theorem measurable_listSource : Measurable listSource := measurable_snd.fst.snd

theorem measurable_listTargets : Measurable listTargets :=
  measurable_pi_iff.2 fun n => (measurable_fresh.comp
    (measurable_snd.fst.prodMk ((measurable_pi_apply n).comp measurable_fst))).snd

theorem list_marks_good {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (S05.J 2 z), ∀ n, S44.GoodMarks (listSource w) (listTargets w n) := by
  have := marked_prob hz
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae (ae_marked_disk_good hz)] with w hw hd
  exact fun n => fresh_marks (add_pos hz.1 hz.2) hd.1 hd.2 (hw n)

def ListClockAgreement (c : ℝ) (w : (ℕ → ℝ) × (S05.MarkedD × Fld dWin)) : Prop :=
  ∀ i j, let d := freshMarked w.2.1.1 (w.1 i)
    let e := freshMarked w.2.1.1 (w.1 j)
    let g := S44.geo c d.1.2 d.2 w.2.2
    let h := S44.geo c e.1.2 e.2 w.2.2
    ∀ s, S05.targetCollar (S05.targetComponent d g s) e.2 →
      ∃ t, S44.SameUntil d.1.2 d.2 e.2 g h s t ∧
        ∃ φ, φ s = t ∧ ClockPrefix d e g h s φ

theorem clock_on_random_list (ht : S44.Q13_target) (htr : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ListClockAgreement c w := by
  have := marked_prob hz
  have := field_prob c
  let ν := μ.prod (S05.J 2 z)
  have hg := list_marks_good hz μ hu
  have ht' := target_on_random_list ht ν c (X := listSource) (Y := listTargets)
    measurable_listSource measurable_listTargets hg
  have hr := random_geo_list_regular htr ν c (X := listSource) (Y := listTargets)
    measurable_listSource measurable_listTargets hg
  have H : ∀ᵐ w ∂ν.prod (S44.levelLaw c),
      ListClockAgreement c (w.1.1, w.1.2, w.2) := by
    filter_upwards [ht', hr, Measure.quasiMeasurePreserving_fst.ae hg] with w hw hrw hgw
    intro i j
    dsimp only
    intro s hs
    obtain ⟨t, hst⟩ := hw i j s hs
    refine ⟨t, hst, ?_⟩
    exact clockPrefix_of_sameUntil (hgw i) (hgw j) (hrw i).1.1 (hrw j).1.1
      (hrw i).2 (hrw j).2 hst hs
  exact ((measurePreserving_prodAssoc μ (S05.J 2 z) (S44.levelLaw c)).symm
    MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae H

theorem ListClockAgreement.clocks {c : ℝ}
    {w : (ℕ → ℝ) × (S05.MarkedD × Fld dWin)} (H : ListClockAgreement c w)
    (i j : ℕ) (s : ℝ≥0)
    (hs : S05.targetCollar
      (S05.targetComponent (freshMarked w.2.1.1 (w.1 i))
        (S44.geo c w.2.1.1.2 (listTargets (w.1, w.2.1) i) w.2.2) s)
      (listTargets (w.1, w.2.1) j)) :
    ∃ t, ∀ γ : ℝ,
      S05.quantumClock γ (freshMarked w.2.1.1 (w.1 i))
        (S44.geo c w.2.1.1.2 (listTargets (w.1, w.2.1) i) w.2.2) s =
      S05.quantumClock γ (freshMarked w.2.1.1 (w.1 j))
        (S44.geo c w.2.1.1.2 (listTargets (w.1, w.2.1) j) w.2.2) t := by
  obtain ⟨t, _, φ, hφ, hP⟩ := H i j s hs
  exact ⟨t, fun γ => by rw [← hφ]; exact hP.quantumClock γ⟩

end CriticalFK.P474
