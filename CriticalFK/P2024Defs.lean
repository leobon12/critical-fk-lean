import CriticalFK.P2024Thread
import CriticalFK.P1998Defs
import CriticalFK.P1996Defs
import CriticalFK.P1294Defs
import CriticalFK.S44StatementsContacts

/-! P2024: the notions of the plan for `P1998.Gap2`. One branch (`Contacts`, `Neighbour`), one input (`Walk`: the curve of a caller, read in the tree), one block (`NodePlace`, `LabelOrder`, `SweepPlace`, `SweepShare`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2024
open I01 P701 P1622 P1624 P598
open P1996 (limitOf kindAt)

/-! ### One branch -/

/-- The closed disk which is cut off. -/
def shut (d : S05.PinchDisk S05.D) : Set ℂ := closure (d.chart '' Metric.ball 0 1)

/-- Where the trunk (with its end) meets the disks which it cuts off, and where disks on different sides meet. The last clause: on the way from s to the time of d the side of d is above its value after d; then the trunk
does not meet a later negative disk d' of this side between s and the time of d. (At the time s itself it may: s may be a jump.) -/
structure Contacts (β : S07.CriticalBranch) : Prop where
  before : ∀ n d, β.exploration.offspring n = some d → d.positive = true → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ β.exploration.lifetime → S07.completedTrunk β t ∈ shut d → d.time ≤ t
  after : ∀ n d, β.exploration.offspring n = some d → d.positive = false → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ β.exploration.lifetime → S07.completedTrunk β t ∈ shut d → t ≤ d.time
  apart : ∀ n d n' d', β.exploration.offspring n = some d → β.exploration.offspring n' = some d' → d.side ≠ d'.side →
    shut d ∩ shut d' ⊆ {S07.completedTrunk β d.time, S07.completedTrunk β d'.time}
  late : ∀ n d n' d' a, β.exploration.offspring n = some d → β.exploration.offspring n' = some d' → d.positive = false → d'.positive = false → d.side = S07.toBool a → d'.side = S07.toBool a →
    d.time < d'.time → ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ β.exploration.lifetime →
      (∀ r, s < r → r < d.time → S07.sidePath (S07.branchPath β) a d.time < S07.sidePath (S07.branchPath β) a r) → S07.completedTrunk β t ∈ shut d' → d.time ≤ t

/-- Shortly before a negative disk d the trunk goes around a positive disk d' on the same side, and d and d' have a common point which is not on the trunk. -/
def Neighbour (β : S07.CriticalBranch) : Prop :=
  ∀ n d, β.exploration.offspring n = some d → d.positive = false → ∀ s < d.time, ∃ n' d', β.exploration.offspring n' = some d' ∧ d'.positive = true ∧ d'.side = d.side ∧ s < d'.time ∧ d'.time < d.time ∧
    ¬ (shut d ∩ shut d' ⊆ S07.completedTrunk β '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ β.exploration.lifetime})

/-! ### One input -/

/-- The curve c of the caller a with the lifetime Z, and the limit cells of its children. -/
structure Walk (v : SurfaceInput) (a : S12.Address) (Z : ℝ≥0) (c : ℝ≥0 → ST1.Sphere) : Prop where
  cont : ContinuousOn c (Icc 0 Z)
  inj : InjOn c (Icc 0 Z)
  curve : ∀ s t, s < t → t ≤ Z → trunk .marks v a s t = c '' Icc s t
  few : ∀ ε : ℝ, 0 < ε → {i | ∃ p, nodeAt v (kid a i) = some p ∧ ε ≤ perimOf p}.Finite
  once : ∀ i k τ k' τ', BornAt v a i k τ → BornAt v a i k' τ' → k = k' ∧ τ = τ'
  touch : ∀ i k τ, BornAt v a i k τ → c τ ∈ core .marks v (kid a i)
  before : ∀ i k τ p, BornAt v a i k τ → nodeAt v (kid a i) = some p → p.2.1 = true → ∀ u ≤ Z, c u ∈ core .marks v (kid a i) → τ ≤ u
  after : ∀ i k τ p, BornAt v a i k τ → nodeAt v (kid a i) = some p → p.2.1 = false → ∀ u ≤ Z, c u ∈ core .marks v (kid a i) → u ≤ τ
  turn : ∀ i k τ p, BornAt v a i k τ → nodeAt v (kid a i) = some p → p.2.1 = true → (k = 1 ↔ p.2.2.1 = true)
  apart : ∀ i k τ i' k' τ', BornAt v a i k τ → BornAt v a i' k' τ' → k ≠ k' → core .marks v (kid a i) ∩ core .marks v (kid a i') ⊆ {c τ, c τ'}
  near : ∀ i k τ p, BornAt v a i k τ → nodeAt v (kid a i) = some p → p.2.1 = false → ∀ s < τ, ∃ i' τ' p', BornAt v a i' k τ' ∧ nodeAt v (kid a i') = some p' ∧ p'.2.1 = true ∧ s < τ' ∧ τ' < τ ∧
    ¬ (core .marks v (kid a i) ∩ core .marks v (kid a i') ⊆ c '' Icc 0 Z)
  late : ∀ i i' k τ τ' p p' q, BornAt v a i k τ → BornAt v a i' k τ' → nodeAt v (kid a i) = some p → nodeAt v (kid a i') = some p' → p.2.1 = false → p'.2.1 = false → nodeAt v a = some q →
    τ < τ' → ∀ s u, s < u → u ≤ Z → (∀ r, s < r → r < τ → sideOf q k τ < sideOf q k r) → c u ∈ core .marks v (kid a i') → τ ≤ u

/-- Every caller has its curve. -/
def Walked (v : SurfaceInput) : Prop := ∀ a p, nodeAt v a = some p → ∃ (Z : ℝ≥0) (c : ℝ≥0 → ST1.Sphere), lifeOf p = Z ∧ Walk v a Z c

/-! ### One block -/
section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The node e of the tree T shows the child i of the caller l: sign and direction agree. -/
def Shown (v : SurfaceInput) (n : Unit ⊕ S12.PrimaryNode) (d : S12.Address) : Prop := ∃ w p, n = .inr w ∧ nodeAt v d = some p ∧ signOf w = signOf p

/-- **Nodes of entries.** The caller at the node a of entry i is a caller l of the surface from a time s₀ on, up to its end; its child number k is the child m k of l; time, side, sign, path and place agree. -/
def NodePlace : SurfaceStatement := fun x L c b s => ∀ i a C ζ τ σ,
  IsRoute C univ (childPositive (trees L c b s) i a) (childPerimeter (trees L c b s) i a) ζ (nodePath (trees L c b s i a)) τ σ →
    ∃ (l : S12.Address) (s₀ : ℝ≥0) (p : S12.PrimaryNode) (m : ℕ → ℕ), nodeAt (surfaceInput x s.1) l = some p ∧ 0 < ζ ∧ lifeOf p = ((s₀ + ζ : ℝ≥0) : ℝ≥0∞) ∧ Function.Injective m ∧
      (∀ k u, nodePath (trees L c b s i a) u k = sideOf p k (s₀ + u)) ∧
      (∀ k, BornAt (surfaceInput x s.1) l (m k) (σ k) (s₀ + τ k)) ∧ (∀ j k' u, BornAt (surfaceInput x s.1) l j k' u → s₀ < u → ∃ k, m k = j) ∧
      ∀ k, limitOf MosaicPiece.part x c b s (.inl (i,a ++ [k])) = core .marks (surfaceInput x s.1) (kid l (m k)) ∧ Shown (surfaceInput x s.1) (trees L c b s i (a ++ [k])) (kid l (m k))

/-- The labels in the list of a node, and the label r as a fraction of the rim after the source. -/
def labels (w : S12.PrimaryNode) : ℕ → Unit ⊕ ℝ := w.2.2.2.2.2.2.2.1
def past (w : S12.PrimaryNode) (r : ℝ) : ℝ := Int.fract (r - w.2.2.2.1)

/-- The child n goes on with the list of its caller, and label j is on its rim. -/
def Kept (n : Unit ⊕ S12.PrimaryNode) (j : ℕ) : Prop := ∃ w r, n = .inr w ∧ w.2.2.2.1 = 0 ∧ labels w j = .inr r ∧ 0 < r ∧ r < 1

/-- The child k of the node a of T keeps the label j, which lies at the fraction g on the left side of the rim (before the first target, at the fraction g₀). -/
def KeptLeft (T : S12.PrimaryInput) (a : S12.Address) (w : S12.PrimaryNode) (g₀ : ℝ) (k : ℕ) (g : ℝ) : Prop :=
  ∃ j r, Kept (T (a ++ [k])) j ∧ labels w j = .inr r ∧ g = past w r ∧ g < g₀

/-- **Labels tell the order.** There are two children which keep labels of the left side; and the one whose label is nearer to the source is cut off first, both on the left side, both negative, the first one at a record of the left side. -/
def LabelOrder : SurfaceStatement := fun _ L c b s => ∀ i a w C ζ τ σ, trees L c b s i a = .inr w →
  IsRoute C univ (childPositive (trees L c b s) i a) (childPerimeter (trees L c b s) i a) ζ (nodePath (trees L c b s i a)) τ σ →
    (∃ j₀ r₀, P1294.FirstLabel (labels w) j₀ r₀) ∧ ∀ j₀ r₀, P1294.FirstLabel (labels w) j₀ r₀ →
      (∃ k l g h, k ≠ l ∧ KeptLeft (trees L c b s i) a w (past w r₀) k g ∧ KeptLeft (trees L c b s i) a w (past w r₀) l h ∧ g < h) ∧
      ∀ k l g h, k ≠ l → KeptLeft (trees L c b s i) a w (past w r₀) k g → KeptLeft (trees L c b s i) a w (past w r₀) l h → g < h →
        ¬ childPositive (trees L c b s) i a k ∧ ¬ childPositive (trees L c b s) i a l ∧ σ k = 0 ∧ σ l = 0 ∧ τ k < τ l ∧
          ∀ r < τ k, nodePath (trees L c b s i a) (τ k) 0 < nodePath (trees L c b s i a) r 0

/-- Sweep number k of the layout is the piece number p of the block. -/
def SweepAt (c : FiniteChartCode) (b : Fin c.blocks) (k p : ℕ) : Prop := ∃ i n t u, (c.groups.getD b.val [])[p]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some (.sweep n t u) ∧
  (compiledLayout c b).sweeps[k]? = some (sweepRank (mosaicRequests c.key.requests) i)

/-- **Sweeps.** Sweep number k is the caller l between s₀ and s₀ + ζ; its entries are the children born between; and the entry i lies in the part up to the fraction u of the duration exactly if it is cut off before. -/
def SweepPlace : SurfaceStatement := fun x L c b s => ∀ (k r : ℕ), (compiledLayout c b).sweeps[k]? = some r → ∀ C ζ τ σ,
  IsRoute C (sweepOwn x c b s k) (rootPositive (trees L c b s)) (rootPerimeter (trees L c b s)) ζ ((L.cut c s).1.2.2 r) τ σ →
    (∃ (l : S12.Address) (s₀ : ℝ≥0) (q : S12.PrimaryNode) (m : ℕ → ℕ), nodeAt (surfaceInput x s.1) l = some q ∧ 0 < ζ ∧ ((s₀ + ζ : ℝ≥0) : ℝ≥0∞) ≤ lifeOf q ∧ InjOn m (sweepOwn x c b s k) ∧
      (∀ i ∈ sweepOwn x c b s k, BornAt (surfaceInput x s.1) l (m i) (σ i) (s₀ + τ i)) ∧ (∀ j k' u, BornAt (surfaceInput x s.1) l j k' u → s₀ < u → u < s₀ + ζ → ∃ i ∈ sweepOwn x c b s k, m i = j) ∧
      ∀ i ∈ sweepOwn x c b s k, limitOf MosaicPiece.part x c b s (.inl (i,[])) = core .marks (surfaceInput x s.1) (kid l (m i)) ∧ Shown (surfaceInput x s.1) (trees L c b s i []) (kid l (m i))) ∧
    ∀ p, SweepAt c b k p → ∀ u : ℚ, 0 < u → u < 1 → ∀ i ∈ sweepOwn x c b s k,
      (limitOf MosaicPiece.part x c b s (.inl (i,[])) ⊆ limitOf MosaicPiece.part x c b s (.inr (p,0,u)) ↔ (τ i : ℝ) < u * ζ)

/-- **Who owns an entry**: it is no terminal, and it lies in the whole piece of the sweep. Different sweeps have different places. -/
def SweepShare : SurfaceStatement := fun x _ c b s =>
  (∀ k p, SweepAt c b k p → ∀ i, i ∈ sweepOwn x c b s k ↔
    (compiledLayout c b).terminals.length ≤ i ∧ limitOf MosaicPiece.part x c b s (.inl (i,[])) ⊆ limitOf MosaicPiece.part x c b s (.inr (p,0,1))) ∧
  ∀ k p k' p', SweepAt c b k p → SweepAt c b k' p' → limitOf MosaicPiece.part x c b s (.inr (p,0,1)) = limitOf MosaicPiece.part x c b s (.inr (p',0,1)) → k = k'

end
end CriticalFK.P2024
