import CriticalFK.P1622Defs
import CriticalFK.P1624Assembly

/-! P1998: the pieces of P1624 for twins: chart e in x, chart e' in y, of one local type. Entries, sweeps, chunks and rows of the two blocks correspond by their POSITION in the block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1622 P1624

/-- A statement on two surfaces, the ratio t of their scales, two charts with their blocks, and a pair of samples. -/
abbrev TwinStatement := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → ℝ →
  LocalChartType → LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop

/-- `P1624.OnPairs` for twins: the situation of `P1622.TwinEntries`. -/
def OnTwins (S : TwinStatement) : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) (q : A → (Ω × MosaicMarks) × (Ω' × MosaicMarks)),
      IsProbabilityMeasure μ → Measurable q →
      μ.map (fun i => (q i).1) ≪ x.primary.law.prod mosaicMarkLaw →
      μ.map (fun i => (q i).2) ≪ y.primary.law.prod mosaicMarkLaw →
      (∀ᵐ i ∂μ, restrictField U (realMarks y (q i).2.1) = restrictField U
        (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) (realMarks x (q i).1.1)) (2 * Real.log ‖a‖ + -Real.log t))) →
      ∀ᵐ i ∂μ, ∀ e e', TwinPieces x y z a K U e e' (q i) → TwinNames L N e e' (q i) → S x y L N t e e' (q i)

def TwinAreas : TwinStatement := fun _ _ L N t e e' q =>
  ∀ i a, nodeArea (trees N e'.1 e'.2 q.2 i a) = nodeArea (trees L e.1 e.2 q.1 i a) / ENNReal.ofReal (t ^ 2)

def TwinPerimeters : TwinStatement := fun _ _ L N t e e' q =>
  ∀ i a, nodePerimeter (trees N e'.1 e'.2 q.2 i a) = nodePerimeter (trees L e.1 e.2 q.1 i a) / t

def TwinNodeOrder : TwinStatement := fun _ _ L N _ e e' q =>
  ∀ i a C C' ζ ζ' τ τ' σ σ',
    IsRoute C univ (childPositive (trees L e.1 e.2 q.1) i a) (childPerimeter (trees L e.1 e.2 q.1) i a) ζ (nodePath (trees L e.1 e.2 q.1 i a)) τ σ →
    IsRoute C' univ (childPositive (trees N e'.1 e'.2 q.2) i a) (childPerimeter (trees N e'.1 e'.2 q.2) i a) ζ' (nodePath (trees N e'.1 e'.2 q.2 i a)) τ' σ' →
      SameOrder univ τ σ τ' σ'

/-- Sweep number k of the block of x and sweep number k of the block of y. -/
def TwinSweepOrder : TwinStatement := fun x y L N _ e e' q =>
  ∀ (k : ℕ) i i', (compiledLayout e.1 e.2).sweeps[k]? = some i → (compiledLayout e'.1 e'.2).sweeps[k]? = some i' →
    sweepOwn y e'.1 e'.2 q.2 k = sweepOwn x e.1 e.2 q.1 k ∧ ∀ C C' ζ ζ' τ τ' σ σ',
      IsRoute C (sweepOwn x e.1 e.2 q.1 k) (rootPositive (trees L e.1 e.2 q.1)) (rootPerimeter (trees L e.1 e.2 q.1)) ζ ((L.cut e.1 q.1).1.2.2 i) τ σ →
      IsRoute C' (sweepOwn y e'.1 e'.2 q.2 k) (rootPositive (trees N e'.1 e'.2 q.2)) (rootPerimeter (trees N e'.1 e'.2 q.2)) ζ' ((N.cut e'.1 q.2).1.2.2 i') τ' σ' →
        SameOrder (sweepOwn x e.1 e.2 q.1 k) τ σ τ' σ'

def TwinTrees : TwinStatement := fun _ _ L N t e e' q => ∀ i, trees N e'.1 e'.2 q.2 i = convertTree t (trees L e.1 e.2 q.1 i)

def TwinSweeps : TwinStatement := fun _ _ L N t e e' q =>
  ∀ (k : ℕ) i i', (compiledLayout e.1 e.2).sweeps[k]? = some i → (compiledLayout e'.1 e'.2).sweeps[k]? = some i' →
    (N.cut e'.1 q.2).1.2.1 i' = (L.cut e.1 q.1).1.2.1 i / t ∧ (N.cut e'.1 q.2).1.2.2 i' = convertPath t ((L.cut e.1 q.1).1.2.2 i)

/-- The retained parts of rings, as rows of the block (row number k), and as chunks (chunk number k). -/
def TwinChunks : TwinStatement := fun _ _ L N t e e' q =>
  (∀ (k : ℕ) j j', e.1.rows[e.2][k]? = some (SlotRowQuery.outer j) → e'.1.rows[e'.2][k]? = some (SlotRowQuery.outer j') →
    rowValue e'.1 (N.cut e'.1 q.2).1 (.outer j') = rowValue e.1 (L.cut e.1 q.1).1 (.outer j) / t) ∧
  ∀ (k : ℕ) j j', (compiledLayout e.1 e.2).chunks[k]? = some j → (compiledLayout e'.1 e'.2).chunks[k]? = some j' →
    rowValue e'.1 (N.cut e'.1 q.2).1 (.outer j') = rowValue e.1 (L.cut e.1 q.1).1 (.outer j) / t

/-- The other rows, row number k in both blocks. -/
def TwinRows : TwinStatement := fun x y L N t e e' q =>
  TwinTrees x y L N t e e' q → TwinSweeps x y L N t e e' q → TwinChunks x y L N t e e' q →
    ∀ (k : ℕ) r r', e.1.rows[e.2][k]? = some r → e'.1.rows[e'.2][k]? = some r' → (∀ j, r ≠ SlotRowQuery.outer j) →
      rowValue e'.1 (N.cut e'.1 q.2).1 r' = rowValue e.1 (L.cut e.1 q.1).1 r / t

end CriticalFK.P1998
