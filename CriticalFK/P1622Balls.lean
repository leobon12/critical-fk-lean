import CriticalFK.P1622Rel

/-! P1622: the repaired texts of `K13.PairBalls` and `P701.MovedKernels`: twins, standard Borel sample spaces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621

/-- **`K13.PairBalls`, repaired.** The fields of y are those of x seen through w ↦ z + a w, except in balls of radius ρ n → 0 about finitely many points. Besides the two changes of `TwinWeyl`
the family is weaker: the fields of the coupling Λ i have no new null sets against P (k i), but not exactly this law. In the balls the lengths of x and y are mutually singular, so an end (source,
target, root point) in a ball cannot be shared; for one n only the samples whose first ends lie outside the balls can be reached, and only all n together reach almost every input of x.
Lemma 8.2 uses no more than this (`P1998.conversion_of_twins`). -/
def TwinBalls : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N →
    K13.HasExploration (inputLaw x) → K13.HasExploration (inputLaw y) →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
      (∀ n, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ n)) (U : Set ℂ)) →
    ∀ P : ℕ → Measure (Fields × Fields), (∀ n, IsProbabilityMeasure (P n) ∧
      (P n).map Prod.fst ≪ fieldsLaw x ∧ fieldsLaw x ≪ (P n).map Prod.fst ∧ (P n).map Prod.snd ≪ fieldsLaw y ∧
      ∀ᵐ p ∂P n, BallChange S (ρ n) z a t p.1 p.2) →
      ∃ (ι : Type) (_ : Countable ι) (k : ι → ℕ) (Λ : ι → Measure (Pt Ω × Pt Ω')),
        (∀ i, IsProbabilityMeasure (Λ i) ∧ Couples (ptLaw x) (ptLaw y) (Λ i) ∧
          (Λ i).map (fun q => (ptFields x q.1,ptFields y q.2)) ≪ P (k i) ∧
          ∀ᵐ q ∂Λ i, ∃ e e', TwinPieces x y z a K U e e' (ptChart q.1,ptChart q.2) ∧ TwinNames L N e e' (ptChart q.1,ptChart q.2)) ∧
        fieldInputLaw .marks x ≪ Measure.sum fun i => (Λ i).map fun q => ptInput x q.1

/-- **`P701.MovedKernels` for twins.** Proved from the pieces of P887 in `P1998Kernels`. -/
def TwinKernels : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsProfileReading Φ → P1625.IsMovedReading Φ →
    IsSurfaceBlocks κ x T (stageReaders Φ T) L → IsSurfaceBlocks κ' y T (stageReaders Φ T) N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ Λ : Measure ((Ω × MosaicMarks) × (Ω' × MosaicMarks)), IsProbabilityMeasure Λ →
      Λ.map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw → Λ.map Prod.snd ≪ y.primary.law.prod mosaicMarkLaw →
      ∀ᵐ q ∂Λ, (∃ e e', TwinPieces x y z a K U e e' q ∧ TwinValues t L N e e' q) →
        condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y) y.primary.law
            (surfaceInput y q.2.1) =
          condDistrib (fun ω => movedProfiles z a K (surfaceProfiles .marks x T ω)) (surfaceInput x) x.primary.law
            (surfaceInput x q.1.1)

end CriticalFK.P1622
