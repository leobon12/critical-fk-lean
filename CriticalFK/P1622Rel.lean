import CriticalFK.P1622Defs
import CriticalFK.P1622Lift
import CriticalFK.K13P598
import CriticalFK.P598Tree
import CriticalFK.K13Borel

/-! P1622: the notions for the plan of `TwinWeyl`. x and y are two surfaces, the lengths of y are those of x divided by t on U.
* `SharedEnds V O n D D'`: two explorations with one signed field J' and one root point; the same ends for all callers inside O; for callers which cross from V to
  the outside of O the same ends in V in their order; and for the first n callers the same first n ends, wherever they are.
* `Skeleton m v v'`: the first m addresses of the tree v are addresses of v' with the same route on the sphere. The numbers of children may differ (children are numbered by size, and
  sizes outside of U change), and time runs differently: θ is the change of time.
* `InWindow t W v v'`: in W the two trees agree completely, up to the unit t (relations of P598). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621 P598

/-- The fields of a pair of inputs: one added field J, and the real field of the second is that of the first plus a smooth function which is - log t on U. -/
def FieldsLinked (t : ℝ) (U : Window) (p : Fields × Fields) : Prop :=
  p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧ p.2.1 = p.1.1 + regular ⊤ f

/-- The callers which a tree can visit are `K13.Met`; the charts of the others are arbitrary. The number of a caller depends on J' and the root only. -/
structure SharedEnds (V O : Window) (n : ℕ) (D D' : K13.Data) : Prop where
  field : D'.1.1.1 = D.1.1.1
  root : D'.1.1.2.2.1 = D.1.1.2.2.1
  spot : D'.2 = D.2
  first : ∀ k < n, K13.Met D.1 k → S11.sourcePoint (alone D'.1) 0 k = S11.sourcePoint (alone D.1) 0 k ∧
    ∀ i < n, S11.targetPoint (alone D'.1) 0 k i = S11.targetPoint (alone D.1) 0 k i
  inner : ∀ k, K13.Met D.1 k → S11.InternalCaller (caller D.1 k) (points O) →
    S11.sourcePoint (alone D'.1) 0 k = S11.sourcePoint (alone D.1) 0 k ∧ ∀ i, S11.targetPoint (alone D'.1) 0 k i = S11.targetPoint (alone D.1) 0 k i
  crossing : ∀ k, K13.Met D.1 k → S11.CrossingCaller (caller D.1 k) (points V) (points O) →
    (S11.sourcePoint (alone D.1) 0 k ∈ onSphere V ∨ S11.sourcePoint (alone D'.1) 0 k ∈ onSphere V →
      S11.sourcePoint (alone D'.1) 0 k = S11.sourcePoint (alone D.1) 0 k) ∧
    ∀ i, localTarget D'.1 k V i = localTarget D.1 k V i

/-- The caller a' of v' runs along the route of a in v, with the change of time θ: same cell, signs, trunk and remaining cells, the same children up to their numbers, and the
labels below m are cut off at corresponding times and have the same order on the rim, from the first target and from the touching point. -/
structure SameRoute (m : ℕ) (v : SurfaceInput) (a : S12.Address) (v' : SurfaceInput) (a' : S12.Address) (θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  cell : core .marks v' a' = core .marks v a
  nodes : ∃ p p', nodeAt v a = some p ∧ nodeAt v' a' = some p' ∧ signOf p' = signOf p ∧ (sourceOf p' = 0 ↔ sourceOf p = 0) ∧
    (∀ s : ℝ≥0, ((θ s : ℝ≥0) : ℝ≥0∞) < lifeOf p' ↔ (s : ℝ≥0∞) < lifeOf p) ∧
    (∀ i < m, ∀ s : ℝ≥0, (s : ℝ≥0∞) < lifeOf p → ((remains p' (θ s) i).isSome = (remains p s i).isSome)) ∧
    (∀ i < m, ∀ j < m, ∀ z w z' w', offset p i = some z → offset p j = some w → offset p' i = some z' → offset p' j = some w' →
      ((0 < z' ↔ 0 < z) ∧ (z' < w' ↔ z < w))) ∧
    ∀ i < m, ∀ j < m, ∀ y w y' w', p.2.2.2.2.2.2.2.1 i = .inr y → p.2.2.2.2.2.2.2.1 j = .inr w → p'.2.2.2.2.2.2.2.1 i = .inr y' →
      p'.2.2.2.2.2.2.2.1 j = .inr w' → ((y' < sourceOf p' ↔ y < sourceOf p) ∧ (y' < w' ↔ y < w))
  kids : ∀ i k τ, BornAt v a i k τ → ∃ i', BornAt v' a' i' k (θ τ) ∧ core .marks v' (kid a' i') = core .marks v (kid a i) ∧
    (nodeAt v' (kid a' i')).map signOf = (nodeAt v (kid a i)).map signOf
  kids' : ∀ i' k τ, BornAt v' a' i' k (θ τ) → ∃ i, BornAt v a i k τ ∧ core .marks v' (kid a' i') = core .marks v (kid a i)
  trunk : ∀ s u : ℝ≥0, s < u → (∀ p, nodeAt v a = some p → (u : ℝ≥0∞) < lifeOf p) → trunk .marks v' a' (θ s) (θ u) = trunk .marks v a s u
  rest : ∀ s : ℝ≥0, (∀ p, nodeAt v a = some p → (s : ℝ≥0∞) < lifeOf p) → rest .marks v' a' (θ s) = rest .marks v a s

/-- The addresses with numbers below m, their partners φ in v', and the changes of time. -/
def Skeleton (m : ℕ) (v v' : SurfaceInput) : Prop :=
  ∃ (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0), φ [] = [] ∧ φ [0] = [0] ∧
    (∀ a, Encodable.encode a < m → SameRoute m v a v' (φ a) (θ a)) ∧
    ∀ a i, Encodable.encode a < m → Encodable.encode (kid a i) < m → ∃ i', φ (kid a i) = kid (φ a) i' ∧
      ∀ k τ, BornAt v a i k τ → BornAt v' (φ a) i' k (θ a τ)

/-- The input v read in the unit t P. -/
def inUnit (t : ℝ) (v : SurfaceInput) : SurfaceInput := (convertTree t v.1,v.2)

/-- The central ring begins at the same place: if the central loop lies in W, the sources and the labels of the two roots are equal. -/
def SameStart (W : Set ℂ) (v v' : SurfaceInput) : Prop :=
  (gaugeLoop .marks v.2.1.1).trace ⊆ pt '' W → ∀ a : S12.Address, a = [] ∨ a = [0] →
    (nodeAt v' a).map (fun p => (p.2.2.2.1,p.2.2.2.2.2.2.2.1)) = (nodeAt v a).map fun p => (p.2.2.2.1,p.2.2.2.2.2.2.2.1)

/-- Rings and passages of v in W are rings and passages of v', in the unit t; the central ring begins at the same place. -/
def RoutesAgree (t : ℝ) (W : Set ℂ) (v v' : SurfaceInput) : Prop :=
  (inUnit t v,v') ∈ Rings .marks W ∧ (inUnit t v,v') ∈ Passages .marks W ∧ SameStart W v v'
/-- Remaining cells of v inside W are remaining cells of v', with the same trees, in the unit t. -/
def EndsAgree (t : ℝ) (W : Set ℂ) (v v' : SurfaceInput) : Prop := (inUnit t v,v') ∈ Ends .marks W

/-- All that the charts read. -/
structure Linked (t : ℝ) (U W : Window) (m : ℕ) (v v' : FieldInput) : Prop where
  fields : FieldsLinked t U (inputFields .marks v,inputFields .marks v')
  skeleton : Skeleton m v.1 v'.1
  routes : RoutesAgree t (points W) v.1 v'.1
  ends : EndsAgree t (points W) v.1 v'.1

/-! Two surfaces, and two explorations. -/

abbrev PairTopic := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → ℝ → Prop

/-- Φ holds for any two surfaces as in `TwinWeyl`. -/
def ForPairs (Φ : PairTopic) : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    K13.HasExploration (inputLaw x) → K13.HasExploration (inputLaw y) → (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) → Φ x y L N t

/-- Input and exploration. -/
abbrev Explored := FieldInput × K13.Data
def fieldsAt (r : Explored) : Fields := inputFields .marks r.1

/-- For almost every explored input r of x there is an n such that `SharedEnds n` with r forces R, for almost every partner. The number n depends on r alone, and the sets are Borel. -/
def FromShared (R : ℝ → Window → SurfaceInput → SurfaceInput → Prop) : Prop :=
  ForPairs fun x y _ _ t => ∀ q q', K13.IsExploration q (inputLaw x) → K13.IsExploration q' (inputLaw y) →
    ∀ U O V W : Window, Inside O U → Inside V O → Inside W V →
    ∃ (B : ℕ → Set Explored) (S : Set Explored), (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ B n) ∧
      (∀ᵐ r ∂K13.jointInput y q', r ∈ S) ∧
      ∀ n, ∀ r ∈ B n, ∀ r' ∈ S, FieldsLinked t U (fieldsAt r,fieldsAt r') → SharedEnds V O n r.2 r'.2 → R t W r.1.1 r'.1.1

theorem SharedEnds.mono {V O : Window} {n n' : ℕ} {D D' : K13.Data} (h : SharedEnds V O n D D') (hn : n' ≤ n) : SharedEnds V O n' D D' :=
  ⟨h.field,h.root,h.spot,fun k hk hm => ⟨(h.first k (hk.trans_le hn) hm).1,fun i hi => (h.first k (hk.trans_le hn) hm).2 i (hi.trans_le hn)⟩,h.inner,h.crossing⟩

/-! Charts. -/

section Charts
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Two good charts with block in W, of one local type, whose whole pieces are the same sets. -/
def TwinCharts (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (K : Set ℂ) (W : Window) (e e' : LocalChartType)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  Good .marks x K (points W) e q.1 ∧ Good .marks y K (points W) e' q.2 ∧ SameLocal e e' ∧
    ∀ k, wholePiece y e'.1 e'.2 q.2 k = wholePiece x e.1 e.2 q.1 k

/-- A coupling of points of x and y: finite, no new null sets. -/
structure Couples {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (Γ : Measure (X × Y)) : Prop where
  finite : IsFiniteMeasure Γ
  left : Γ.map Prod.fst ≪ μ
  right : Γ.map Prod.snd ≪ ν

/-- The two samples under a pair of points. -/
def samples (q : Pt Ω × Pt Ω') : (Ω × S10.WallSample) × (Ω' × S10.WallSample) := (q.1.1,q.2.1)

/-- Twins have property S, for almost every pair of points over linked inputs. -/
def TwinsHave (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → Window →
    LocalChartType → LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop) : Prop :=
  ForPairs fun x y L N t => ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
    ∀ (m : ℕ) Λ, Couples (ptLaw x) (ptLaw y) Λ → (∀ᵐ q ∂Λ, Linked t U W m (ptInput x q.1) (ptInput y q.2)) →
      ∀ᵐ q ∂Λ, ∀ e e', TwinCharts x y K W e e' (ptChart q.1,ptChart q.2) → S x y L N W e e' (ptChart q.1,ptChart q.2)

end Charts
end CriticalFK.P1622
