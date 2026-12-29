import CriticalFK.S41StatementsWeld
import MoT.S15O3F
import MoT.S15O1
import IGBlueprint.Lib.N14_1FinTrcTrbMap
import IGBlueprint.Lib.N6_5Word
import IGBlueprint.Lib.N14_2Adjacent

/-! P438, part F: the almost sure facts: the fields are in `H^{-1/8}`, the curves are thin and have null contacts. The line sampled from ∞ has
the same law as the one sampled from 0 (reversal of the adjacent chords, also at κ = 4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P438
open S41

theorem ord4 : ordinary 4 := ⟨by norm_num, le_rfl⟩

/-- **The beads are in `H^{-1/8}`**, also for radial drift 0. -/
theorem ae_sobolev (γ W : ℝ) : ∀ᵐ h ∂beadLaw γ W, NegSobolev (1 / 8) h := by
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  refine S15O3.ae_map_law (aemeasurable_beadOf γ W) ?_
  have h1 : ∀ᵐ ω ∂noise, S06O2.GoodTwo ω.1 := SRO3.ae_good_sample latH
  have h2 : ∀ᵐ ω ∂noise, NegSobolev (1 / 8) ω.2 := Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latH
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_fst.ae h2] with p h3 h4
  exact S15O3.radField_neg γ (SRO3.GoodPath.add_const (SRO3.hat_good (by norm_num) _ h3) _) h4

/-- What is used of the shape of the curve. -/
def Shape (c : Curve) : Prop := S15O1.IsThin hWin c.finiteTrace ∧ volume c.realTrace = 0

theorem ae_shape {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : ∀ᵐ c ∂adjLaw 4 l r, Shape c := by
  filter_upwards [S15O1.ae_thin_chord ord4 hl hr, Lib.N14_2.ordinary_null ord4 (Lib.N7_1.legal_adj hl hr)] with c h1 h2
  exact ⟨h1, h2⟩

/-- Reversal at κ = 4. -/
theorem turn_adj {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (adjLaw 4 l r).map turnCurve = adjLaw 4 r l := by
  have h := Lib.N6_5.reverseLaw_adjLaw (Lib.N14_1FinTrcTrb.adjacent_reversal ord4 hl hr)
  have e : turnCurve = changeEnds := by
    funext c
    exact Lib.N3_2.rev_map isCompact_univ (subset_univ _) Lib.N17_2Rev.continuous_exchange.continuousOn
  rw [e]; exact h

/-- **The line sampled from ∞ is the line sampled from 0.** -/
theorem lineLaw_eq (back : Bool) (t : Side) : lineLaw back t = lineTouching t := by
  cases back
  · rfl
  · cases t
    · exact turn_adj (by norm_num [Side.opp, Side.select]) (by norm_num [Side.opp, Side.select])
    · exact turn_adj (by norm_num [Side.opp, Side.select]) (by norm_num [Side.opp, Side.select])

theorem kind_shape (k : CutKind) : ∀ᵐ c ∂k.curve, Shape c := by
  cases k with
  | trunk => show ∀ᵐ c ∂trunkLaw 2, Shape c; rw [trunkLaw_two]; exact ae_shape (by norm_num) (by norm_num)
  | line back t =>
    show ∀ᵐ c ∂lineLaw back t, Shape c
    rw [lineLaw_eq]
    cases t <;> exact ae_shape (by norm_num [Side.select]) (by norm_num [Side.select])

theorem kind_sobolev (k : CutKind) : ∀ᵐ h ∂k.surface, NegSobolev (1 / 8) h := by
  cases k <;> exact ae_sobolev 2 _

instance kind_sfinite (k : CutKind) : SFinite k.surface := by
  cases k <;> · show SFinite (beadLaw 2 _); infer_instance

instance kind_prob (k : CutKind) : IsProbabilityMeasure k.curve := by
  have h : ∀ {l r : ℝ}, -2 < l → -2 < r → IsProbabilityMeasure (adjLaw 4 l r) := fun hl hr =>
    Lib.StageLaw.isProbabilityMeasure_chordal ord4.1 (Lib.N7_1.legal_adj hl hr).1
  cases k with
  | trunk => show IsProbabilityMeasure (trunkLaw 2); rw [trunkLaw_two]; exact h (by norm_num) (by norm_num)
  | line back t =>
    show IsProbabilityMeasure (lineLaw back t)
    rw [lineLaw_eq]
    cases t <;> exact h (by norm_num [Side.select]) (by norm_num [Side.select])

/-- Both facts under the law of the cut. -/
theorem kind_ae (k : CutKind) : ∀ᵐ p ∂k.law, NegSobolev (1 / 8) p.1 ∧ Shape p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (kind_sobolev k)).and (Measure.quasiMeasurePreserving_snd.ae (kind_shape k))

end CriticalFK.P438
