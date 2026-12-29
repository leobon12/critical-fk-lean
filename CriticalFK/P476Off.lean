import CriticalFK.P476Clock
import CriticalFK.P476Transport

/-! Almost surely, the inverse quantum clock is outside the open loop tours. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P476
open S05 S07

theorem ae_complete_off (H : S44.CritMap_exists) (μ : Measure MarkedD)
    [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂μ.prod S44.critLaw, ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < duration 2 p.1 p.2 → ¬ S44.InTour p.2 (completeAt 2 p.1 p.2 t) := by
  have := P155.marked_standard
  have : StandardBorelSpace (Fld hWin) := MoT.S15O3.stdFld hWin
  let Φ : MarkedD × Fld hWin → CutSample := Prod.map id S44.crit
  have hΦ : Measurable Φ := measurable_id.prodMap S44.measurable_crit
  have ht : ∀ᵐ w ∂μ.prod (gffLaw hWin (fun _ => 0)), S44.IsTour w.2 (S44.crit w.2) :=
    Measure.quasiMeasurePreserving_snd.ae (S44.crit_spec H).2.2
  have he : (μ.prod (gffLaw hWin (fun _ => 0))).map Φ = μ.prod S44.critLaw := by
    rw [← Measure.map_prod_map _ _ measurable_id S44.measurable_crit, Measure.map_id]
    rfl
  rw [← he]
  apply P155.push hΦ.aemeasurable (ht.mono fun w hw t h => complete_off hw h)
    (ht.mono fun _ hw => hw.full)
  intro d g g' hf hx hg t ht'
  have hc := P155.g_clock (d := d) hf hx
  have hd : duration 2 d g' = duration 2 d g := by unfold duration; rw [hc]
  have hi : completeAt 2 d g' t = completeAt 2 d g t := by unfold completeAt; rw [hc]
  rw [hd] at ht'
  rw [hi]
  simpa only [S44.InTour, hx] using hg t ht'

theorem marked_complete_off (H : S44.CritMap_exists) (HT : S44.Q13_transport)
    {P : Measure S10.MarkSample} (hP : S10.OrdinaryMarks P) (c : ℝ) (j : ℕ) :
    ∀ᵐ w ∂P.prod (S44.levelLaw c),
      let p := S44.signedSample c (markedPair j w.1, w.2)
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 p.1 p.2 →
        ¬ S44.InTour p.2 (completeAt 2 p.1 p.2 t) := by
  have := hP.1
  have := P166.gff_prob c
  have hμ : IsProbabilityMeasure (P.map (markedPair j)) := P212.prob_map (measurable_markedPair j)
  have he := ae_complete_off H (P.map (markedPair j))
  rw [← signed_law HT c _ (marked_good hP j)] at he
  exact P212.ae_image (measurable_markedPair j)
    (ae_of_ae_map (signed_meas HT c).aemeasurable he)

end CriticalFK.P476
