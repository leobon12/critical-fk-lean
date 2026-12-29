import CriticalFK.P1899Defs
import CriticalFK.P1868Use
import CriticalFK.P1622Rel

/-! P1899: the notions for the plan of `StandardSlices`. x₀ is a surface, q a tidy exploration of it, c a free shell with label i, z + a w its similarity (prototype → shell), t = 2^(-i).
Two explored inputs r (shell) and r' (prototype) are compared; r' is r seen from the shell except in small balls about finitely many points S.
* `BaseAlike`: fields, loops, central loop with its blue side, third mark; nothing about sources, targets, root point.
* `ExploredAlike`: also the ends. Those of a caller whose rim misses the balls are ALL the same; of the others those in the prototype ring.
* `FirstAlike m`: the first m addresses show the same node up to its area; all their children (also those which contain a ball) have the same cell, rim and labels.
* `InnerAlike`: below an address whose cell lies in the disk of radius 3 about 10 the trees are the same.
Points of S lie on no loop. So for almost every r and all small balls each ball lies inside one child of each of the first m addresses, and the numbers of children
agree: no renumbering as in `P1622Rel`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1899
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells
open K13 (Data IsExploration)
open P1868 (Full IsTidy)
open P598 (Good nodeAt core kid below' signOf sourceOf sideOf)

/-- Both fields of an explored input. -/
def fieldsAt (r : Full) : Fields := inputFields .marks r.1

/-- The open disk of radius R about the centre 10 of the prototype ring. -/
def disk (R : ℝ) : Window := ⟨Metric.ball 10 R,Metric.isOpen_ball⟩

/-- The closed balls of radius ρ about the points of S, on the sphere. -/
def balls (S : Finset ℂ) (ρ : ℝ) : Set ST1.Sphere := pt '' ⋃ s ∈ S, Metric.closedBall s ρ

abbrev ratio (i : ℕ) : ℝ := ((2:ℝ) ^ i)⁻¹
abbrev size (c : GridCode) : ℂ := ((ringAt c).radius : ℂ)

/-! ### Explored inputs -/

/-- r' is r seen from the shell c, off the balls: fields, loops of J', central loop with its blue side; the third mark stays red. -/
structure BaseAlike (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (r r' : Full) : Prop where
  fields : BallChange S ρ (shellShift c) (size c) (ratio i) (fieldsAt r) (fieldsAt r')
  root : RootAlike c i (rootView r.1) (rootView r'.1)
  walls : SameWalls c (comparisonWalls r.2.1.1.1) (comparisonWalls r'.2.1.1.1)
  blue : MovedCaller c (P598.caller r.2.1 (K13.rootCaller r.2.1 true)) (P598.caller r'.2.1 (K13.rootCaller r'.2.1 true))
  red : onRed r.1 → onRed r'.1

/-- Also the ends. `far`: a caller which a tree can visit and whose rim misses the balls has all its ends at the same points. `spot`: so has the root point. -/
structure ExploredAlike (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (r r' : Full) : Prop where
  base : BaseAlike c i S ρ r r'
  slices : P1868.SliceAlike c i r r'
  far : ∀ n m, K13.Met r.2.1 n → K13.Met r'.2.1 m → MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 m) →
    Disjoint (frontier (callerRegion (P598.alone r'.2.1) 0 m)) (balls S ρ) →
      shellSphere c (sourcePoint (P598.alone r'.2.1) 0 m) = sourcePoint (P598.alone r.2.1) 0 n ∧
      ∀ k, shellSphere c (targetPoint (P598.alone r'.2.1) 0 m k) = targetPoint (P598.alone r.2.1) 0 n k
  spot : Disjoint (rootView r'.1).2.trace (balls S ρ) → shellSphere c r'.2.2 = r.2.2

/-- A coupling of the law of explored inputs with itself: no new null sets, it reaches almost every first member, and R holds. -/
structure Pairs (Λ : Measure Full) (R : Full → Full → Prop) (Γ : Measure (Full × Full)) : Prop where
  finite : IsFiniteMeasure Γ
  left : Γ.map Prod.fst ≪ Λ
  right : Γ.map Prod.snd ≪ Λ
  reach : Λ ≪ Γ.map Prod.fst
  alike : ∀ᵐ r ∂Γ, R r.1 r.2

/-- For almost every r all balls with large number n are so small that `ExploredAlike` with r forces A. The Borel sets B n depend on r alone. -/
def Forces (Λ : Measure Full) (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℕ → ℝ) (A : SurfaceInput → SurfaceInput → Prop) : Prop :=
  ∃ (B : ℕ → Set Full) (G : Set Full), (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ r ∂Λ, ∀ᶠ n in atTop, r ∈ B n) ∧ (∀ᵐ r ∂Λ, r ∈ G) ∧
    ∀ n, ∀ r ∈ B n, ∀ r' ∈ G, ExploredAlike c i S (ρ n) r r' → A r.1.1 r'.1.1

/-! ### Trees -/

/-- A node without its area. -/
def noArea (p : S12.PrimaryNode) : S12.PrimaryNode := (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,0,p.2.2.2.2.2.2)

/-- What a node shows of its rim: number, signs, source, both sides at time 0, labels and their order; lengths in the unit t. -/
def RimAlike (t : ℝ) (p p' : S12.PrimaryNode) : Prop :=
  p'.1 = p.1 ∧ signOf p' = signOf p ∧ sourceOf p' = sourceOf p ∧ (∀ k, sideOf p' k 0 = sideOf p k 0 / t) ∧ p'.2.2.2.2.2.2.2 = p.2.2.2.2.2.2.2

/-- The closed cell of d in v is the image of the closed cell of d in v'. -/
def SameCell (c : GridCode) (v v' : SurfaceInput) (d : S12.Address) : Prop := core .marks v d = shellSphere c '' core .marks v' d

def FirstAlike (c : GridCode) (i m : ℕ) (v v' : SurfaceInput) : Prop :=
  ∀ d, Encodable.encode d < m → SameCell c v v' d ∧
    (nodeAt v' d).map noArea = (nodeAt v d).map (fun p => noArea (convertNode (ratio i) p)) ∧
    ∀ j, SameCell c v v' (kid d j) ∧ ∀ p p', nodeAt v (kid d j) = some p → nodeAt v' (kid d j) = some p' → RimAlike (ratio i) p p'

def InnerAlike (c : GridCode) (i : ℕ) (v v' : SurfaceInput) : Prop :=
  ∀ d, core .marks v d ⊆ shellSphere c '' (pt '' points (disk 3)) →
    ∀ b, SameCell c v v' (below' d b) ∧ nodeAt v' (below' d b) = (nodeAt v (below' d b)).map (convertNode (ratio i))

/-- All that the charts read. -/
structure Linked (c : GridCode) (i m : ℕ) (v v' : FieldInput) : Prop where
  real : restrictField (disk 4) (inputFields .marks v').1 =
    restrictField (disk 4) (zoomFields (shellShift c) (size c) (i * Real.log 2) (inputFields .marks v)).1
  added : (inputFields .marks v').2 = (zoomFields (shellShift c) (size c) (i * Real.log 2) (inputFields .marks v)).2
  first : FirstAlike c i m v.1 v'.1
  inner : InnerAlike c i v.1 v'.1

/-! ### Charts -/

/-- A window around the prototype band whose closure lies in the prototype ring. -/
def innerWindow : Window :=
  ⟨{w : ℂ | 9/16 < ‖w - 10‖ ∧ ‖w - 10‖ < 23/8},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

/-- Images in the shell c. -/
def shellBandOf (c : GridCode) : Set ℂ := (fun w => shellShift c + size c * w) '' protoBand
def shellInner (c : GridCode) : Window :=
  ⟨{w : ℂ | 9/16 * (ringAt c).radius < ‖w - (ringAt c).center‖ ∧ ‖w - (ringAt c).center‖ < 23/8 * (ringAt c).radius},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

/-- Two block extractions of random size with the same input law up to the unit. -/
abbrev PairTopic := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → Prop

def ForShells (Φ : GridCode → ℕ → PairTopic) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
    (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x y → K13.HasExploration (I01.inputLaw x) →
    (∃ V : P1621.ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i → (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) → Φ c i x y L N

section Charts
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- One code is a good chart of both samples, its block b stays inside the rings, and all whole pieces are the same after the similarity. -/
def OneChart (c : GridCode) (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (e : LocalChartType) (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  Good .marks x (shellBandOf c) (points (shellInner c)) e q.1 ∧ Good .marks y protoBand (points innerWindow) e q.2 ∧
    ∀ (b' : Fin e.1.blocks) (k : ℕ), wholePiece y e.1 b' q.2 k = affineSphere (shellShift c) (size c) ⁻¹' wholePiece x e.1 b' q.1 k

/-- S holds for every common chart, for almost every pair of points over linked inputs. -/
def ChartsHave (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], GridCode → RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' →
    LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop) : Prop :=
  ForShells fun c i _ _ _ _ x y L N => ∀ (m : ℕ) Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ → (∀ᵐ q ∂Λ, Linked c i m (ptInput x q.1) (ptInput y q.2)) →
    ∀ᵐ q ∂Λ, ∀ e, OneChart c x y e (ptChart q.1,ptChart q.2) → S c x y L N e (ptChart q.1,ptChart q.2)

end Charts
end CriticalFK.P1899
