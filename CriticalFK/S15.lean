import CriticalFK.S15StatementsEL
import CriticalFK.S15StatementsLocal
import CriticalFK.S15StatementsGaussian
import CriticalFK.S15StatementsTrials
import CriticalFK.S15StatementsPrototype
import CriticalFK.S15StatementsGerms
import CriticalFK.S15StatementsBudgets
import CriticalFK.S15StatementsConclusions
import CriticalFK.S15StatementsAdapters
import CriticalFK.S15StatementsGaussianProfiles
import CriticalFK.S15StatementsClocks
import CriticalFK.S15StatementsCones
import CriticalFK.S15StatementsBirth
import CriticalFK.S15StatementsCharts
import CriticalFK.S15DefsChecks
import CriticalFK.S15DefsQuantileChecks

/-! Logic-only assembly of the numbered results of §§8.1–8.5.
No analytic/probabilistic obligation is proved by these glue lemmas. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- The stopped-grid trial packet includes the assembly of its preceding estimates. -/
theorem P8_1_of (h : U8_2_trials) : P8_1 := h.2

/-- Conditional spatial variance, germ triviality and rotation, on the actual
bounded ordinary patch. These setting assumptions are those in L8.2's text. -/
theorem L8_2_of {Ω D E L Vout : Type} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSpace Vout]
    (d : GermData Ω) (b : FreshKernelComparison Ω D E L Vout)
    (V : Set ℂ) (Θ : Set ℝ)
    [IsProbabilityMeasure d.law]
    (hF : d.fieldSigma ≤ ‹MeasurableSpace Ω›)
    (hV : MeasurableSet V) (hbounded : Bornology.IsBounded V) (hΘ : Θ.Countable)
    (hbirth : U8_4_birth d b V) (hvariance : U8_4_variance)
    (htail : U8_4_tail d V) (hrotate : U8_4_rotation d Θ) : L8_2 d V Θ := by
  refine ⟨?_, hrotate hΘ⟩
  intro Y hY
  obtain ⟨hkernel, m, hm, hgerm⟩ := hbirth.2 Y hY
  refine ⟨hkernel, ?_⟩
  have hym := hvariance Ω d.law d.fieldSigma V Y m hF hV hbounded hY.1 hY.2.1 hm
  obtain ⟨y, hy, hmy⟩ := htail.2 m hm.1 hm.2.1 hgerm
  refine ⟨y, hy, ?_⟩
  filter_upwards [hym, hmy] with p hp hq
  exact hp.trans hq

/-- The full birth-law packet supplies the probability and field-measurability
facts needed by the general assembly, so they need not be assumed separately. -/
theorem L8_2_from_birth_law {Ω D E L Vout : Type} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSpace Vout]
    (d : GermData Ω) (b : FreshKernelComparison Ω D E L Vout)
    (V : Set ℂ) (Θ : Set ℝ)
    (hV : MeasurableSet V) (hbounded : Bornology.IsBounded V) (hΘ : Θ.Countable)
    (hcondition : U8_4_birth_conditioning d b)
    (hbirth : U8_4_birth d b V) (hvariance : U8_4_variance)
    (htail : U8_4_tail d V) (hrotate : U8_4_rotation d Θ) : L8_2 d V Θ := by
  letI : IsProbabilityMeasure d.law := hcondition.1
  have hF : d.fieldSigma ≤ ‹MeasurableSpace Ω› := hcondition.2.1.comap_le
  exact L8_2_of d b V Θ hF hV hbounded hΘ hbirth hvariance htail hrotate

/-- Negating the countersequence alternative gives the printed positive scale. -/
theorem P8_3_of {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω)
    (h : U8_5_transverse p) : P8_3 p := by
  classical
  by_contra hn
  apply h
  intro ε₀ hpos hsmall
  by_contra hfail
  have hall : ∀ ε : ℝ, 0 < ε → ε < ε₀ → PositiveLowerScale (p.quantile ε) := by
    intro ε hε hlt
    by_contra hc
    exact hfail ⟨ε, hε, hlt, hc⟩
  exact hn ⟨ε₀, hpos, hsmall, hall⟩

/-- Display (8.1) is the extended-order restatement of Proposition 8.3. -/
theorem E8_1_of {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω)
    (h : P8_3 p) (horder : U8_5_scale_equivalence) : E8_1 p := by
  obtain ⟨ε₀, hpos, hsmall, hscale⟩ := h
  exact ⟨ε₀, hpos, hsmall, fun ε hε hlt =>
    (horder (p.quantile ε)).mp (hscale ε hε hlt)⟩

/-- The corollary is exactly the two raw bounds and their exact-volume transfer. -/
theorem C8_4_of {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (raw exact : RawReadouts Ω X)
    (ha : C8_4a raw) (hb : C8_4b raw) (hv : U8_5_volume exact) : C8_4 raw exact :=
  ⟨ha, hb, hv.1, hv.2⟩

/-- The explicit-chart adapter has exactly the same corollary assembly. -/
theorem C8_4_on_of {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (raw exact : ChartReadouts Ω X)
    (ha : C8_4a raw.toRawReadouts) (hb : C8_4b raw.toRawReadouts)
    (hv : U8_5_volume exact.toRawReadouts) : C8_4_on raw exact :=
  C8_4_of raw.toRawReadouts exact.toRawReadouts ha hb hv

#print axioms P8_1_of
#print axioms L8_2_of
#print axioms L8_2_from_birth_law
#print axioms P8_3_of
#print axioms E8_1_of
#print axioms C8_4_of
#print axioms C8_4_on_of
#print axioms IGBlueprint.Lib.N21_2Fin.shift_zero
#print axioms energy_zero
#print axioms walkLaw_mass
end CriticalFK.S15
