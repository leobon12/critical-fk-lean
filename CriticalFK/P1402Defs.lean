import CriticalFK.P1300Marks
import CriticalFK.P1299Defs
import CriticalFK.P1297Outline

/-! P1402: atoms of the completed reference (with the size-biased first run, K32), the explicit weight of
a raw key, good and bad part of the chart law. Everything here speaks about one sequence of scales only; no
extraction occurs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1402
open I01

theorem block_probability (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    IsProbabilityMeasure (referenceBlockLaw c b P) :=
  (S13.reference_probability _ _ _ (chartReferenceRecipe c b) P).2.2.2.2.2.1

theorem nuisance_markov (c : FiniteChartCode) (P : ℝ) :
    IsMarkovKernel (S13.kernelOrZero (nuisanceLaw c P)) := P562.nuisanceKernel_markov c P

theorem reference_probability (c : FiniteChartCode) (P : ℝ) :
    IsProbabilityMeasure (completedReferenceLaw c P) := by
  have := block_probability c
  have := nuisance_markov c P
  unfold completedReferenceLaw
  infer_instance

theorem reference_atom (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) :
    (completedReferenceLaw c P).real {k} =
      (∏ b, (referenceBlockLaw c b P).real {k.1 b}) * (nuisanceLaw c P k.1).real {k.2} := by
  have := block_probability c
  have := nuisance_markov c P
  have hs : ({k} : Set (RawChartKey c)) = {k.1} ×ˢ {k.2} := by
    ext z; simp [Prod.ext_iff]
  rw [measureReal_def, completedReferenceLaw, hs, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    S13.kernelOrZero_apply _ (measurable_of_countable _), Measure.pi_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_prod, mul_comm]
  rfl

/-- The key factor of the corrected blocks. -/
def keyBias (c : FiniteChartCode) (k : RawChartKey c) : ℝ :=
  ∏ b, (headBias (compiledLayout c b) (k.1 b).1.1).toReal

/-- The common weight of one raw key: words, runs, fillings, the first run, and the Gaussian of the
nuisance discrepancies. -/
def weight (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℝ :=
  keyBias c k * P1300.keyWeight c P k * P1299.std (P1299.keyPair c P k).2

/-- The chart event of bounded marks at scale P. -/
def chartEvent (c : FiniteChartCode) (bound : ℕ) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2}

def balancedEvent (c : FiniteChartCode) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | P1300.Balanced c P z.1 z.2}

/-- Laws of the raw key on the balanced charts and on the others. -/
def goodLaw (c : FiniteChartCode) (bound : ℕ) (P : ℝ) : Measure (RawChartKey c) :=
  (((pairLaw P).prod mosaicMarkLaw).restrict (chartEvent c bound P ∩ balancedEvent c P)).map
    fun z => rawChartKey c z.1 P z.2
def badLaw (c : FiniteChartCode) (bound : ℕ) (P : ℝ) : Measure (RawChartKey c) :=
  (((pairLaw P).prod mosaicMarkLaw).restrict (chartEvent c bound P \ balancedEvent c P)).map
    fun z => rawChartKey c z.1 P z.2

/-- For every sound chart code, mark bound and sequence of scales. -/
def OnScales (S : FiniteChartCode → ℕ → (ℕ → ℝ) → Prop) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (bound : ℕ) (P : ℕ → ℝ), (∀ j, 1 < P j) →
    Tendsto P atTop atTop → S c bound P

/-- An open set of scales which carries every weak limit of the scales under the reference. -/
def Full (c : FiniteChartCode) (P : ℕ → ℝ) (U : Set ChartScales) : Prop :=
  IsOpen U ∧ ∀ R₀ : Measure ChartScales, S03.WeakLimit
    (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ → R₀ Uᶜ = 0

/-- Keys which the reference can produce and whose discrepancies are typical. -/
def KeyFine (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : Prop :=
  completedReferenceLaw c P {k} ≠ 0 ∧ KeyTypical c P k

end CriticalFK.P1402
