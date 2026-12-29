import CriticalFK.P701Gaps
import CriticalFK.P597Units

/-! P1624: the notions for the plan of `P701.Gap5` (`EntriesFromPlaces`). A route (the path of a caller, or of a sweep
of the block) is rebuilt from the perimeters of the disks which it cuts off, their signs, their order in time and their
sides; so only perimeters, areas and orders have to be compared on two surfaces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1624
open I01 P701

/-! Readings of one node; an absent node has the zero path. -/

def nodePath : Unit ⊕ S12.PrimaryNode → S12.SidePath
  | .inl _ => stepWordPath 0 []
  | .inr v => v.2.2.2.2.2.2.1

def nodeArea : Unit ⊕ S12.PrimaryNode → ℝ≥0∞
  | .inl _ => 0
  | .inr v => v.2.2.2.2.2.1

def nodePositive : Unit ⊕ S12.PrimaryNode → Prop
  | .inl _ => False
  | .inr v => v.2.1 = true

/-- Left length plus right length at the start. -/
def nodePerimeter (n : Unit ⊕ S12.PrimaryNode) : ℝ := nodePath n 0 0 + nodePath n 0 1

/-- A disk inside a loop adds its perimeter, every other disk takes it away. -/
def signed (positive : Prop) (p : ℝ) : ℝ := if positive then p else -p

/-- The route γ with lifetime ζ cuts off the disks k in `own`, with sign `pos k` and perimeter `p k`, at the time τ k on
the side σ k (0 left, 1 right). The jumps are dense in time; the time is the normalized number of small positive jumps;
the path is the compensated sum of its jumps (symmetric Cauchy, so no drift). -/
structure IsRoute (C : ℝ) (own : Set ℕ) (pos : ℕ → Prop) (p : ℕ → ℝ) (ζ : ℝ≥0) (γ : S12.SidePath)
    (τ : ℕ → ℝ≥0) (σ : ℕ → Fin 2) : Prop where
  size : ∀ k ∈ own, 0 < p k
  distinct : InjOn p own
  inside : ∀ k ∈ own, 0 < τ k ∧ τ k < ζ
  dense : ∀ s < ζ, ∀ e > s, ∃ k ∈ own, s < τ k ∧ τ k < e
  jump : ∀ k ∈ own, Tendsto (fun s => γ s) (𝓝[<] τ k)
    (𝓝 (γ (τ k) - EuclideanSpace.single (σ k) (signed (pos k) (p k))))
  clock : ∀ k ∈ own, Tendsto
    (fun ε : ℝ => C * (ε * ({l | l ∈ own ∧ pos l ∧ τ l ≤ τ k ∧ ε < p l}.ncard : ℝ))) (𝓝[>] 0) (𝓝 (τ k : ℝ))
  sum : ∀ k ∈ own, Tendsto
    (fun ε : ℝ => ∑ᶠ l ∈ {l | l ∈ own ∧ τ l ≤ τ k ∧ ε < p l},
      EuclideanSpace.single (σ l) (signed (pos l) (p l))) (𝓝[>] 0) (𝓝 (γ (τ k) - γ 0))
  stops : ∀ s, ζ ≤ s → γ s = γ ζ
  closes : 0 < ζ → Tendsto (fun s => γ s) (𝓝[<] ζ) (𝓝 (γ ζ))

/-- The same order in time, and the same sides. By `jump` and `distinct` a route fixes τ and σ on `own`. -/
def SameOrder (own : Set ℕ) (τ : ℕ → ℝ≥0) (σ : ℕ → Fin 2) (τ' : ℕ → ℝ≥0) (σ' : ℕ → Fin 2) : Prop :=
  ∀ k ∈ own, σ' k = σ k ∧ ∀ l ∈ own, (τ' l ≤ τ' k ↔ τ l ≤ τ k)

section One
variable {Ω : Type} [MeasurableSpace Ω]

/-- The continuation trees of the entries of block b, labels numbered inside the entries. -/
def trees (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) : TreeArray :=
  (entryData c b (L.cut c s)).2.2

/-- The entries of block b which its sweep number k cuts off (their ranks do not change from some size on). -/
def sweepOwn (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) (k : ℕ) :
    Set ℕ :=
  {i | ∀ᶠ j in atTop,
    let d := blockDiskAt (actualBlockAtom c b (x.primary.finite j s.1) (x.primary.scale j) s.2) i
    d.2.1 = true ∧ d.2.2.1 = k}

/-- Children of the node a of entry i. -/
def childPositive (T : TreeArray) (i : ℕ) (a : S12.Address) (k : ℕ) : Prop := nodePositive (T i (a ++ [k]))
def childPerimeter (T : TreeArray) (i : ℕ) (a : S12.Address) (k : ℕ) : ℝ := nodePerimeter (T i (a ++ [k]))
/-- The entries themselves. -/
def rootPositive (T : TreeArray) (i : ℕ) : Prop := nodePositive (T i [])
def rootPerimeter (T : TreeArray) (i : ℕ) : ℝ := nodePerimeter (T i [])

/-- Limit of one row of the block, in units of P. -/
def rowValue (c : FiniteChartCode) (s : ChartScales) (q : SlotRowQuery) : ℝ :=
  (compiledRow c q).compile.macroscopic (fun i => s.1 i)

end One

/-- A statement on one surface, one chart, one block and one sample. -/
abbrev SurfaceStatement := ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → BlockLimits Ω →
  (c : FiniteChartCode) → Fin c.blocks → Ω × MosaicMarks → Prop

/-- It holds for almost every stable chart on every surface. -/
def OnSurfaces (S : SurfaceStatement) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L → ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
      ∀ᵐ s ∂allChartMeasure x.primary c, ∀ b, S x L c b s

/-- A statement on two surfaces, the ratio t of their scales, one chart, one block and a pair of samples. -/
abbrev PairStatement := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω →
  RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → ℝ → (c : FiniteChartCode) → Fin c.blocks →
    (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop

/-- It holds in the situation of `P701.EntriesFromPlaces`: same places and names, matching fields on U. -/
def OnPairs (S : PairStatement) : Prop :=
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
      ∀ᵐ i ∂μ, ∀ c b, SamePieces x y z a K U c b (q i) → SameNames L N c b (q i) → S x y L N t c b (q i)

/-! The statements of the pieces. -/

def SameAreas : PairStatement := fun _ _ L N t c b q =>
  ∀ i a, nodeArea (trees N c b q.2 i a) = nodeArea (trees L c b q.1 i a) / ENNReal.ofReal (t ^ 2)

def SamePerimeters : PairStatement := fun _ _ L N t c b q =>
  ∀ i a, nodePerimeter (trees N c b q.2 i a) = nodePerimeter (trees L c b q.1 i a) / t

/-- Every node is a route with its children; its first two lengths are read from its perimeter and its names. -/
def NodesAreRoutes (C : ℝ) (G : S12.PrimaryNode → EuclideanSpace ℝ (Fin 2)) : SurfaceStatement :=
  fun _ L c b s => ∀ i a v, trees L c b s i a = .inr v → ∃ ζ τ σ, v.2.2.2.2.1 = (ζ : ℝ≥0) ∧
    IsRoute C univ (childPositive (trees L c b s) i a) (childPerimeter (trees L c b s) i a) ζ
      (nodePath (.inr v)) τ σ ∧
    nodePath (.inr v) 0 = nodePerimeter (.inr v) • G (nodeNames v)

/-- Every sweep of the block is a route with the entries which it cuts off. -/
def SweepsAreRoutes (C : ℝ) : SurfaceStatement := fun x L c b s =>
  ∀ k i, (compiledLayout c b).sweeps[k]? = some i → ∃ ζ τ σ, (L.cut c s).1.2.1 i = ((ζ : ℝ≥0) : ℝ) ∧
    IsRoute C (sweepOwn x c b s k) (rootPositive (trees L c b s)) (rootPerimeter (trees L c b s)) ζ
      ((L.cut c s).1.2.2 i) τ σ ∧ (L.cut c s).1.2.2 i 0 = 0

def SameNodeOrder : PairStatement := fun _ _ L N _ c b q =>
  ∀ i a C C' ζ ζ' τ τ' σ σ',
    IsRoute C univ (childPositive (trees L c b q.1) i a) (childPerimeter (trees L c b q.1) i a) ζ
      (nodePath (trees L c b q.1 i a)) τ σ →
    IsRoute C' univ (childPositive (trees N c b q.2) i a) (childPerimeter (trees N c b q.2) i a) ζ'
      (nodePath (trees N c b q.2 i a)) τ' σ' → SameOrder univ τ σ τ' σ'

def SameSweepOrder : PairStatement := fun x y L N _ c b q =>
  ∀ k i, (compiledLayout c b).sweeps[k]? = some i →
    sweepOwn y c b q.2 k = sweepOwn x c b q.1 k ∧ ∀ C C' ζ ζ' τ τ' σ σ',
      IsRoute C (sweepOwn x c b q.1 k) (rootPositive (trees L c b q.1)) (rootPerimeter (trees L c b q.1)) ζ
        ((L.cut c q.1).1.2.2 i) τ σ →
      IsRoute C' (sweepOwn y c b q.2 k) (rootPositive (trees N c b q.2)) (rootPerimeter (trees N c b q.2)) ζ'
        ((N.cut c q.2).1.2.2 i) τ' σ' → SameOrder (sweepOwn x c b q.1 k) τ σ τ' σ'

def SameTrees : PairStatement := fun _ _ L N t c b q =>
  ∀ i, trees N c b q.2 i = convertTree t (trees L c b q.1 i)

def SameSweeps : PairStatement := fun _ _ L N t c b q => ∀ i ∈ (compiledLayout c b).sweeps,
  (N.cut c q.2).1.2.1 i = (L.cut c q.1).1.2.1 i / t ∧
    (N.cut c q.2).1.2.2 i = convertPath t ((L.cut c q.1).1.2.2 i)

/-- The retained parts of rings. -/
def SameChunks : PairStatement := fun _ _ L N t c b q => ∀ j, SlotRowQuery.outer j ∈ c.rows[b] →
  rowValue c (N.cut c q.2).1 (.outer j) = rowValue c (L.cut c q.1).1 (.outer j) / t

/-- The other rows: ends of sweeps, perimeters of terminals, shifts between two pieces of the block. -/
def SameRows : PairStatement := fun x y L N t c b q =>
  SameTrees x y L N t c b q → SameSweeps x y L N t c b q → SameChunks x y L N t c b q →
    ∀ i : Fin (c.dim b), (∀ j, c.rows[b][i] ≠ .outer j) →
      rowValue c (N.cut c q.2).1 c.rows[b][i] = rowValue c (L.cut c q.1).1 c.rows[b][i] / t

end CriticalFK.P1624
