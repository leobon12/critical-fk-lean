import CriticalFK.P468Plan
import CriticalFK.P463Chord

/-! P727: `P468.Gap1`, the regular geometry on the samples (marked critical disk, independent field). All path assertions are proved
for almost every field of the half-plane and pulled back along `(d, J) ↦ chordField c d J`, which preserves the measures; nothing is
said on the law of the geometry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P727
open S44 P468

/-- Almost sure properties of the zero-boundary field, measurable or not, hold for the field of `crit` in the sample. -/
theorem ae_chord {R : HField → Prop} (h : ∀ᵐ ψ ∂zeroLaw, R ψ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c, GoodMarks w.1.1.2 w.1.2 ∧ R (chordField c w.1.1.2 w.1.2 w.2) := by
  have := P463.J_finite z
  have := P463.levelLaw_prob c
  have := S44.zeroLaw_prob
  have h1 := P463.mark_field (S05.J 2 z) (X := fun d : S05.MarkedD => (d.1.2, d.2)) (by fun_prop) c
  have h2 := (Measure.quasiMeasurePreserving_snd.comp h1.quasiMeasurePreserving).ae h
  have h3 : ∀ᵐ w ∂(S05.J 2 z).prod (levelLaw c), GoodMarks w.1.1.2 w.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (P463.ae_marks hz)
  change ∀ᵐ w ∂(S05.J 2 z).prod (levelLaw c), _
  filter_upwards [h2, h3] with w a b
  refine ⟨b, ?_⟩
  have e := P463.chord_mk (q := (w.1.1.2, w.1.2)) b c w.2
  simp only [Function.comp_apply] at a
  rwa [e] at a

/-- The geometric regularity for EVERY split of the quadrant. -/
theorem geometry_ae (h1 : CritMap_exists) (h2 : Q13_loops) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c, GeometryData w.1 (duoOf c w) (sampleGeometry c w) := by
  filter_upwards [ae_chord ((crit_spec h1).2.2.and h2.2) hz c] with w ⟨hm, ht, hv, hc, hd, _⟩
  have e : sampleGeometry c w = crit (chordField c w.1.1.2 w.1.2 w.2) := geometry_eq c _ _ _ hm
  have hin := fun n hn => (hc n hn).2.2
  rw [e]
  exact ⟨hm, ht.fine.gen, ht, loop_domains hv hin,
    rings_disjoint fun _ _ hn hk hne => loop_closures_disjoint hin hd hn hk hne⟩

/-- **`P468.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_loops) : CriticalFK.P468.Gap1 := by
  intro c s hs
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact geometry_ae h1 h2 ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩ c

end CriticalFK.P727
#print axioms CriticalFK.P727.Gap1_of
