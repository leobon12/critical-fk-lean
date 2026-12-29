import CriticalFK.P1998Rel
import CriticalFK.P1553Labels
import CriticalFK.P1860Nice

/-! P1991, the words for `P1998.Gap5` (`P1622.Gap2`): the first addresses of two trees over one signed field. Everything is said about the branch from a caller n to its target j on the
sphere: `track`, `side`, `jump`, `piece`, `life` of P1552 and `aim`, `height`, `rimSpot`, `Finish` of P1553.
* one exploration: `Contacts`, and `Marks`, `Finish` of P1552, P1553, now for surfaces of every kind (`Everywhere`);
* two explorations: one branch seen twice (`Follows`), two charts of one caller (`TwinCallers`), the two sides of the central loop (`TwinRoots`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Visit IsExploration)
open P1552 (Full Visits Tour Visited life track side jump piece)
open P1553 (aim height rimSpot)
open P701 (affineSphere)

/-- P holds for the visits of almost every exploration, for surfaces of every kind (`P1552.Typical` speaks of random size only). -/
def Everywhere (P : Full → Visits → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks κ x T F L → ∀ q, IsExploration q (inputLaw x) → ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P w V

/-- The target i lies on the piece which the branch (n,j) cuts off on the side σ at the time t (`K13.Visit.Stays`). -/
def Passes (D : Data) (n j : ℕ) (σ : S07.Side) (t : ℝ≥0) (i : ℕ) : Prop :=
  side D n j σ t < height D n j σ i ∧ height D n j σ i < sInf (side D n j σ '' Iio t)

/-- A negative jump of the branch (n,j). -/
def Down (D : Data) (n j : ℕ) (σ : S07.Side) (t : ℝ≥0) : Prop := 0 < t ∧ (t : ℝ≥0∞) < life D n j ∧ jump D n j σ t < 0

/-- The rim of the caller n on the sphere. -/
def rimSet (D : Data) (n : ℕ) : Set Sph := (K13.quantum D.1 n).embed '' S04.boundaryCircle

/-- The closed set A contains an arc of the rim R. -/
def HasArc (R A : Set Sph) : Prop := ∃ O : Set Sph, IsOpen O ∧ (O ∩ R).Nonempty ∧ O ∩ R ⊆ A

/-- **Contacts**: which targets lie on a piece, in words of the sphere; a target which stays on a piece has the same trunk up to there; trunks are simple curves. -/
structure Contacts (w : Full) (V : Visits) : Prop where
  stays : ∀ n, Visited V n → ∀ j σ t, Down w.2 n j σ t → ∀ i, Passes w.2 n j σ t i ↔ aim w.2 n i ∈ closure (piece w.2 n j σ t)
  some : ∀ n, Visited V n → ∀ j σ t, Down w.2 n j σ t → ((∃ i, Passes w.2 n j σ t i) ↔ HasArc (rimSet w.2 n) (closure (piece w.2 n j σ t)))
  gone : ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → ∀ i,
    (rimSpot w.2 n j u i = none ↔ ∃ t ≤ u, ∃ σ, Down w.2 n j σ t ∧ Passes w.2 n j σ t i)
  keep : ∀ n, Visited V n → ∀ j σ t, Down w.2 n j σ t → ∀ i, Passes w.2 n j σ t i → (t : ℝ≥0∞) < life w.2 n i ∧ track w.2 n i t = track w.2 n j t
  simple : ∀ n, Visited V n → ∀ j, InjOn (track w.2 n j) {u | (u : ℝ≥0∞) < life w.2 n j}

/-! ### Two explorations -/

/-- The branch (n',j') of D', seen through h, is the branch (n,j) of D with the change of time Θ. -/
structure Follows (h : Sph → Sph) (D : Data) (n j : ℕ) (D' : Data) (n' j' : ℕ) (Θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  life : ∀ u : ℝ≥0, ((Θ u : ℝ≥0) : ℝ≥0∞) < life D' n' j' ↔ (u : ℝ≥0∞) < life D n j
  track : ∀ u : ℝ≥0, (u : ℝ≥0∞) < P1552.life D n j → h (track D' n' j' (Θ u)) = track D n j u
  jump : ∀ (u : ℝ≥0) σ, 0 < u → (u : ℝ≥0∞) < P1552.life D n j →
    (0 < jump D' n' j' σ (Θ u) ↔ 0 < jump D n j σ u) ∧ (jump D' n' j' σ (Θ u) < 0 ↔ jump D n j σ u < 0)
  piece : ∀ (u : ℝ≥0) σ, 0 < u → (u : ℝ≥0∞) < P1552.life D n j → P1552.jump D n j σ u ≠ 0 → piece D' n' j' σ (Θ u) = h ⁻¹' piece D n j σ u

/-- The signed field and the central wall of D' are those of D, seen through w ↦ z + a w. -/
structure MovedBase (z a : ℂ) (D D' : Data) : Prop where
  field : D'.1.1.1 = (zoomFields z a 0 (D.1.1.2.1,D.1.1.1)).2
  root : S11.wallTrace (S11.comparisonWalls D'.1.1.1) D'.1.1.2.2.1 = affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls D.1.1.1) D.1.1.2.2.1

/-- Φ holds for almost every exploration of one surface and almost every one of another, as soon as the second signed field is the first one seen through a similarity. The two sets are
chosen before the pair; the real fields of the two are not compared at all. -/
def ForTwo (Φ : ℂ → ℂ → Full → Visits → Full → Visits → Prop) : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N → ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) → ∀ z a : ℂ, a ≠ 0 →
      ∃ G G' : Set Full, (∀ᵐ w ∂K13.jointInput x q, w ∈ G) ∧ (∀ᵐ w ∂K13.jointInput y q', w ∈ G') ∧
        ∀ w ∈ G, ∀ w' ∈ G', MovedBase z a w.2 w'.2 → ∀ V V', Tour w V → Tour w' V' → Φ z a w V w' V'

/-- **Two charts of one caller**: they differ by an automorphism of the disk; and if source and goal are the same points, the branches are the same up to the clock. -/
def TwinCallers (z a : ℂ) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n n', Visited V n → Visited V' n' → ((K13.caller w'.2.1 n').kind = 0 ↔ (K13.caller w.2.1 n).kind = 0) →
    S11.callerRegion (K13.alone w'.2.1) 0 n' = affineSphere z a ⁻¹' S11.callerRegion (K13.alone w.2.1) 0 n →
    (∃ A : S04.DiskAut, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, affineSphere z a ((K13.quantum w'.2.1 n').embed v) = (K13.quantum w.2.1 n).embed (S04.autMap A v)) ∧
    (affineSphere z a (S11.sourcePoint (K13.alone w'.2.1) 0 n') = S11.sourcePoint (K13.alone w.2.1) 0 n →
      ∀ j j', affineSphere z a (aim w'.2 n' j') = aim w.2 n j → ∃ Θ, Follows (affineSphere z a) w.2 n j w'.2 n' j' Θ)

def TwinRoots (z a : ℂ) (w : Full) (_ : Visits) (w' : Full) (_ : Visits) : Prop :=
  (K13.caller w'.2.1 (K13.rootCaller w'.2.1 true)).interiorSide = (K13.caller w.2.1 (K13.rootCaller w.2.1 true)).interiorSide ∧
  ∀ b, S11.callerRegion (K13.alone w'.2.1) 0 (K13.rootCaller w'.2.1 b) = affineSphere z a ⁻¹' S11.callerRegion (K13.alone w.2.1) 0 (K13.rootCaller w.2.1 b) ∧
    K13.Names w.2.1 (S11.callerRegion (K13.alone w.2.1) 0 (K13.rootCaller w.2.1 b)) true (K13.rootCaller w.2.1 b) ∧
    K13.Names w'.2.1 (S11.callerRegion (K13.alone w'.2.1) 0 (K13.rootCaller w'.2.1 b)) true (K13.rootCaller w'.2.1 b)

end CriticalFK.P1991
