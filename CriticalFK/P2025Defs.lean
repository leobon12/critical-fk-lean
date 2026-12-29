import CriticalFK.P2025Easy

/-! P2025: the notions of the plan. An interface of a piece (a port) is a list of labels with positions. `rim` is the place, in the limit, of the labels with positions between two lengths;
`Arc` says that two interfaces have the same LABELS along an interval of positions, `Overlap` that they have the same PLACES there. A row `.transport` belongs to one branch: the labels which
two interfaces have in common with one shift. `last` is the last position of a branch in the source; `transportValues` orders the branches by it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701 P1622 P1624 P1998

def sgn (rev : Bool) : ℤ := if rev then -1 else 1

/-! ### One surface -/
section One
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks)

/-- The interface p at size number j: labels with positions. -/
def face (p : BoundaryPort) (j : ℕ) : List (ℕ × ℕ) := chartInterface (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 p

/-- The edges with the label ℓ. -/
def edges (ω : Ω) (j ℓ : ℕ) : Set (ST1.FlagSphere (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val) :=
  ⋃ a : S03.TutteSide (ST1.representative (x.primary.finite j ω).2.1.1.1), ⋃ _ : sideNumber a = ℓ, tutteSideTrace _ a

/-- Limit place (chart `marks`) of the labels of the lists F j with positions between the lengths α and β; the window is closed, neighbours of its ends count. -/
def trace (ω : Ω) (F : ℕ → List (ℕ × ℕ)) (α β : ℝ) : Set ST1.Sphere :=
  ⋂ n : ℕ, spatialUpperLimit fun j => gaugePlacement .marks x ω j ''
    ⋃ a ∈ {a : ℕ × ℕ | a ∈ F j ∧ (α - 1 / (n + 1)) * x.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (β + 1 / (n + 1)) * x.primary.scale j}, edges x ω j a.1

def rim (p : BoundaryPort) (α β : ℝ) : Set ST1.Sphere := trace x s.1 (face x c s p) α β

/-- Every position strictly between α and ω is taken. -/
def Covers (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) (α ω : ℝ) : Prop :=
  ∀ α' β', α < α' → α' ≤ β' → β' < ω → ∀ᶠ j in atTop, ∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j → ∃ a ∈ F j, a.2 = n

/-- The point α moved by v (`rev`: the interval up to ω reflected at v). -/
def lower (rev : Bool) (v α ω : ℝ) : ℝ := if rev then v - ω else α + v

/-- **Same places**: along (α,ω) the interface p stands where q stands, moved by v (`rev`: reflected at v). -/
def Overlap (p q : BoundaryPort) (rev : Bool) (v α ω : ℝ) : Prop :=
  0 ≤ α ∧ α < ω ∧ 0 ≤ lower rev v α ω ∧ Covers x.primary.scale (face x c s p) α ω ∧ Covers x.primary.scale (face x c s q) (lower rev v α ω) (lower rev v ω α) ∧
    ∀ α' β', α < α' → α' ≤ β' → β' < ω → rim x c s p α' β' = rim x c s q (lower rev v α' β') (lower rev v β' α')

/-- **Same labels**: along (α,ω) the labels of p are labels of q, with the shift w j. -/
def Arc (p q : BoundaryPort) (rev : Bool) (w : ℕ → ℤ) (α ω : ℝ) : Prop :=
  0 ≤ α ∧ α < ω ∧ ∀ α' β', α < α' → α' ≤ β' → β' < ω → ∀ᶠ j in atTop,
    (∀ n : ℕ, α' * x.primary.scale j ≤ n → (n : ℝ) ≤ β' * x.primary.scale j →
      (∃ a ∈ face x c s p j, a.2 = n) ∧ ∀ a ∈ face x c s p j, a.2 = n → ∃ b ∈ face x c s q j, b.1 = a.1 ∧ (b.2 : ℤ) - sgn rev * n = w j) ∧
    ∀ b ∈ face x c s q j, ∀ n : ℕ, α' * x.primary.scale j ≤ n → (n : ℝ) ≤ β' * x.primary.scale j → (b.2 : ℤ) - sgn rev * n = w j →
      ∃ a ∈ face x c s p j, a.2 = n ∧ b.1 = a.1

/-- The integer of the branch number k. -/
def val (p q : BoundaryPort) (rev : Bool) (k j : ℕ) : ℤ :=
  (chartTransport (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 p q rev k).getD 0

/-- The last position in the source of a label of the branch number k. -/
def last (p q : BoundaryPort) (rev : Bool) (k j : ℕ) : ℕ :=
  (((face x c s p j).filter fun a => ∃ b ∈ face x c s q j, b.1 = a.1 ∧ (b.2 : ℤ) - sgn rev * a.2 = val x c s p q rev k j).map Prod.snd).foldr max 0

def LastAt (p q : BoundaryPort) (rev : Bool) (k : ℕ) (ω : ℝ) : Prop := Tendsto (fun j => (last x c s p q rev k j : ℝ) / x.primary.scale j) atTop (𝓝 ω)
def ValAt (w : ℕ → ℤ) (v : ℝ) : Prop := Tendsto (fun j => (w j : ℝ) / x.primary.scale j) atTop (𝓝 v)

/-- The branch number k ends at ω with an arc of positive length. -/
def LongAt (p q : BoundaryPort) (rev : Bool) (k : ℕ) (ω : ℝ) : Prop :=
  LastAt x c s p q rev k ω ∧ ∃ α, Arc x c s p q rev (val x c s p q rev k) α ω

end One

/-- The request number i exists and has one of the kinds K. -/
def HasKind (c : FiniteChartCode) (K : MosaicRequest → Prop) (i : ℕ) : Prop := ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ K r

def IsSweep (r : MosaicRequest) : Prop := r.isSweep = true
/-- A ring, a slice of a ring, or a slice of the central ring. -/
def IsRing (r : MosaicRequest) : Prop := r.isChunk = true
def IsTerminal (r : MosaicRequest) : Prop := ∃ a u, r = .terminal a u

/-! ### Statements on one surface -/

/-- Same places, and at least one common label at all: then the same labels. -/
def PlacesGiveLabels : SurfaceStatement := fun x _ c b s => ∀ p q rev, (∃ k, SlotRowQuery.transport p q rev k ∈ c.rows[b]) →
  ∀ v α ω, Overlap x c s p q rev v α ω → ∃ w, ValAt x w v ∧ Arc x c s p q rev w α ω

/-- The branches between two interfaces p, q of the block. (1) Each has a last place. (2) They are ordered by it; at a common last place a long branch comes before a single label. (3) An arc of common labels belongs to one branch, which is a long one and
has the labels from the arc up to its last place; the source is then a passage or a ring, the consumer a passage or a terminal. (4) Different long branches have different shifts in the limit. -/
def BranchShape : SurfaceStatement := fun x _ c b s => ∀ p q rev, (∃ k, SlotRowQuery.transport p q rev k ∈ c.rows[b]) →
  (∀ k, SlotRowQuery.transport p q rev k ∈ c.rows[b] → ∃ ω, LastAt x c s p q rev k ω) ∧
  (∀ k k', k < k' → SlotRowQuery.transport p q rev k ∈ c.rows[b] → SlotRowQuery.transport p q rev k' ∈ c.rows[b] → ∀ ω ω', LastAt x c s p q rev k ω → LastAt x c s p q rev k' ω' →
    ω < ω' ∨ ω = ω' ∧ LongAt x c s p q rev k ω ∧ ¬ LongAt x c s p q rev k' ω') ∧
  (∀ w α ω, Arc x c s p q rev w α ω → (HasKind c IsSweep p.1 ∨ HasKind c IsRing p.1) ∧ (HasKind c IsSweep q.1 ∨ HasKind c IsTerminal q.1) ∧
    ∃ k, SlotRowQuery.transport p q rev k ∈ c.rows[b] ∧ (∀ᶠ j in atTop, val x c s p q rev k j = w j) ∧ ∃ ω', ω ≤ ω' ∧ LastAt x c s p q rev k ω' ∧ Arc x c s p q rev w α ω') ∧
  ∀ k k' ω ω' v, SlotRowQuery.transport p q rev k ∈ c.rows[b] → SlotRowQuery.transport p q rev k' ∈ c.rows[b] → LongAt x c s p q rev k ω → LongAt x c s p q rev k' ω' →
    ValAt x (val x c s p q rev k) v → ValAt x (val x c s p q rev k') v → k = k'

/-! ### Statements on twins -/

/-- `P1998.TwinStatement` which knows the similarity w ↦ z + a w. -/
abbrev MovedStatement := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → ℝ → ℂ → ℂ →
  LocalChartType → LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop

/-- `P1998.OnTwins`, with the similarity, for twins whose trees, passages and slices are already converted. -/
def OnMoved (S : MovedStatement) : Prop :=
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
      ∀ᵐ i ∂μ, ∀ e e', TwinPieces x y z a K U e e' (q i) → TwinNames L N e e' (q i) → TwinTrees x y L N t e e' (q i) → TwinSweeps x y L N t e e' (q i) →
        TwinChunks x y L N t e e' (q i) → S x y L N t z a e e' (q i)

/-- The rim of entry number ι of the block: the slots of its disk, counted from slot 0. -/
def entryFace {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : LocalChartType) (s : Ω × MosaicMarks) (ι j : ℕ) : List (ℕ × ℕ) :=
  ((blockEntry e.1 e.2 (x.primary.finite j s.1) (x.primary.scale j) s.2 ι).map fun d => d.disk.boundary.zipIdx).getD []

/-- Two families of lists, on x and on y, take the same intervals of positions, in the unit t, and have the same places there. Only the inner part of an interval counts: at its ends single labels decide. -/
def Converts {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (t : ℝ) (z a : ℂ) (ω : Ω) (ω' : Ω') (F F' : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ α β, 0 ≤ α → α < β → (Covers x.primary.scale F α β ↔ Covers y.primary.scale F' (α / t) (β / t)) ∧
    (Covers x.primary.scale F α β → ∀ α' β', α < α' → α' ≤ β' → β' < β → trace y ω' F' (α' / t) (β' / t) = affineSphere z a ⁻¹' trace x ω F α' β')

def EntryRims : MovedStatement := fun x y _ _ t z a e e' q => ∀ ι, Converts x y t z a q.1.1 q.2.1 (entryFace x e q.1 ι) (entryFace y e' q.2 ι)

/-- The interfaces of kind o (`true`: created) of the pieces of kind K convert. -/
def PortRims (K : MosaicRequest → Prop) (o : Bool) : MovedStatement := fun x y _ _ t z a e e' q => ∀ (n : ℕ) i i', (groupOf e)[n]? = some i → (groupOf e')[n]? = some i' →
  HasKind e.1 K i → ∀ l < 2, Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (i,o,l)) (face y e'.1 q.2 (i',o,l))

def SweepRims : MovedStatement := fun x y L N t z a e e' q => PortRims IsSweep true x y L N t z a e e' q ∧ PortRims IsSweep false x y L N t z a e e' q
def RingRims : MovedStatement := PortRims IsRing true
def TerminalRims : MovedStatement := PortRims IsTerminal false

/-- A branch without an arc at its last place (a single label) has a partner in the twin, with the same place and the same shift in the unit t. -/
def ShortBranches : MovedStatement := fun x y _ _ t _ _ e e' q => ∀ (n m : ℕ) i i' l l', (groupOf e)[n]? = some i → (groupOf e')[n]? = some i' → (groupOf e)[m]? = some l → (groupOf e')[m]? = some l' →
  ∀ u v rev k ω δ, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] → LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω → ValAt x (val x e.1 q.1 (i,true,u) (l,false,v) rev k) δ →
    ¬ LongAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω →
    ∃ k', SlotRowQuery.transport (i',true,u) (l',false,v) rev k' ∈ e'.1.rows[e'.2] ∧ LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) ∧
      ValAt y (val y e'.1 q.2 (i',true,u) (l',false,v) rev k') (δ / t) ∧ ¬ LongAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t)

end CriticalFK.P2025
