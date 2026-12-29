import CriticalFK.P1300Chain
import CriticalFK.P1300Reduce

/-! P1300. The two key statements for arbitrary readers, and the certificate: with the readers
`At.now` every constant of the copied chain IS the constant of `I01` (`rfl`). After the repairs
stand in `I01`, `At.fixed` and `At.now` are the same readers (`gap4_of_fixed`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1300
open I01

section Defs
variable (R : At.Rules) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
  (bound : ℕ)

def keptTapesAt (j : ℕ) (z : Ω × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b =>
  At.actualBlockSeeds R c b (p.finite j z.1) (p.scale j) z.2

def keyLawAt (j : ℕ) : Measure (RawChartKey c) :=
  (At.finiteChartMeasure R p c bound j).map (At.finiteKey R p c j)

end Defs

/-- `KeyLikelihood` for the readers R. -/
def KeyLikelihoodAt (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c bound N => (∀ j, 1 < p.scale j) →
    ∃ (g : ChartScales × (ℕ → ℝ) → ℝ) (U : Set (ChartScales × (ℕ → ℝ))),
      Measurable g ∧ (∀ s, 0 ≤ g s) ∧ IsOpen U ∧ ContinuousOn g U ∧
      N.reference.map Prod.fst Uᶜ = 0 ∧ ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ η : ℕ → ℝ,
        Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c), MeasurableSet B →
          (∀ k ∈ B, keyMacro c (p.scale j) k ∈ V) →
          |(keyLawAt R p c bound j).real B -
            ∫ k in B, g (keyMacro c (p.scale j) k) ∂At.completedReferenceLaw R c (p.scale j)| ≤ η j

/-- `FreshKeys` for the readers R. -/
def FreshKeysAt (R : At.Rules) : Prop :=
  At.OnBlockCharts R fun p _ _ c => ∀ bound, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c × (Fin c.blocks → BlockSeeds)), MeasurableSet B →
      |((At.finiteChartMeasure R p c bound j).map fun z =>
          (At.finiteKey R p c j z, keptTapesAt R p c j z)).real B -
        ((keyLawAt R p c bound j).prod (Measure.pi fun _ => blockSeedsLaw)).real B| ≤ δ j

theorem realized_now : At.Realized At.now = FiniteChartCode.Realized := rfl
theorem separable_now : At.Separable At.now = FiniteChartCode.Separable := rfl
theorem reference_now : At.completedReferenceLaw At.now = completedReferenceLaw := rfl

theorem extraction_now {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) : At.IsBlockExtraction At.now p F L = IsBlockExtraction p F L := rfl

theorem completion_now {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (bound : ℕ) (L : BlockLimits Ω) (N : CompletionLimits c) :
    At.IsCompletionLimit At.now p F c bound L N = IsCompletionLimit p F c bound L N := rfl

theorem likelihood_now : KeyLikelihoodAt At.now = KeyLikelihood := rfl
theorem fresh_now : FreshKeysAt At.now = FreshKeys := rfl

/-- The way back to the target. The two statements in front of it speak about the corrected readers. -/
theorem gap4_of_fixed (hB : I01.BlockReadoutBorel) (h1 : KeyLikelihoodAt At.fixed)
    (h2 : FreshKeysAt At.fixed) (h : At.fixed = At.now) : P563.Gap4 := by
  rw [h] at h1 h2
  exact Gap4_of_keys hB h1 h2

end CriticalFK.P1300
