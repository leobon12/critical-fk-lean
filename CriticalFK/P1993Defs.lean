import CriticalFK.P1998Rel
import CriticalFK.P1553End
import CriticalFK.P1853Pair

/-! P1993, plan for `P1998.Gap7` (remaining cells inside W): the words. The exploration of x is moved into the frame and the unit of y (`Moved`: chart w ↦ z + a w, lengths divided by t, callers
renumbered). Then both explorations have one signed field, one real field on U, and the ends which matter near W are the same (`Alike`; no number n and no ball occurs any more), and
`P1553.all_ends` (deterministic) compares the ends of the cells. What it asks for is cut into statements about one exploration and about pairs (`Twins`).
Different real fields outside of U change the clock of a route, not the route: `Ways` says this with a change of time θ. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1993
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553
open P1622 (Explored ForPairs inUnit)
open P1998 (reframe Partner)
open P701 P1621
open P598 (Inside)

/-! ### One exploration -/

/-- What `P1853` and `P1864` use of the charts of one exploration (`P1853.Fit` without the input). -/
structure Sharp (D : Data) : Prop where
  nice : P209.Nice D.1.1.1
  charts : ∀ n, K13.Met D.1 n → S11.ValidQuantumChart K13.depth (K13.alone D.1).1 0 n
  disks : ∀ n, K13.Met D.1 n → P1863.GoodDisk (K13.quantum D.1 n).disk
  rims : ∀ n, K13.Met D.1 n → P1853.GoodRim (K13.rim D.1 n)
  reads : ∀ n, K13.Met D.1 n → (K13.quantum D.1 n).Pulls 0 (K13.caller D.1 n).node.field (S11.unitScalar K13.depth (P1853.baseOf D) 0 n)
  nodes : ∀ n k, K13.Met D.1 n → K13.target D.1 n k ∈ S04.boundaryCircle →
    P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap) (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (P1853.baseOf D) 0 n)
  /-- The targets lie on the circle. -/
  ends : ∀ n, K13.Met D.1 n → ∀ k, K13.target D.1 n k ∈ S04.boundaryCircle

/-- **w is the exploration r seen through w ↦ z + a w in the unit t.** The callers have the numbers which the moved signed field gives them; for z = 0, a = 1 the old ones. -/
structure Moved (t : ℝ) (z a : ℂ) (r w : Explored) : Prop where
  input : w.1.1 = inUnit t (reframe z a r.1.1)
  signed : w.2.1.1.1 = (zoomFields z a 0 (r.2.1.1.2.1,r.2.1.1.1)).2
  real : w.2.1.1.2.1 = shift (zoomFields z a 0 (r.2.1.1.2.1,r.2.1.1.1)).1 (-Real.log t)
  root : if z = 0 ∧ a = 1 then w.2.1.1.2.2.1 = r.2.1.1.2.2.1 else
    S11.wallTrace (S11.comparisonWalls w.2.1.1.1) w.2.1.1.2.2.1 = affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls r.2.1.1.1) r.2.1.1.2.2.1
  spot : affineSphere z a w.2.2 = r.2.2
  ends : ∀ k k', K13.Met r.2.1 k → Partner z a r.2 w.2 k k' →
    affineSphere z a (S11.sourcePoint (K13.alone w.2.1) 0 k') = S11.sourcePoint (K13.alone r.2.1) 0 k ∧
      ∀ i, affineSphere z a (aim w.2 k' i) = aim r.2 k i
  sharp : Sharp w.2

/-- Φ holds for almost every explored input of every surface of every kind (`P1552.Typical` speaks of random sizes only). -/
def EveryKind (Φ : Explored → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks κ x T F L → ∀ q, IsExploration q (inputLaw x) → ∀ᵐ r ∂K13.jointInput x q, Φ r

/-! ### Two explorations in one frame -/

/-- The closed cell of the address a, and the closed region of the caller n. -/
def cell (D : Data) (A : Visits) (a : S12.Address) : Set Sph := closure ((K13.quantum D.1 (A a).caller).embed '' (A a).part)
def region (D : Data) (n : ℕ) : Set Sph := closure (S11.callerRegion (K13.alone D.1) 0 n)

/-- **Alike**: one signed field, central wall and root point; one real field on U; a visited caller near W has one source and one ordered list of targets in V, and all targets are the same if it lies
in V; if a cell meets W and does not lie in V, the targets of its caller up to its goal are the same. -/
structure Alike (U V W : Window) (w : Explored) (A : Visits) (w' : Explored) : Prop where
  signed : w'.2.1.1.1 = w.2.1.1.1
  root : w'.2.1.1.2.2.1 = w.2.1.1.2.2.1
  spot : w'.2.2 = w.2.2
  real : restrictField U w'.2.1.1.2.1 = restrictField U w.2.1.1.2.1
  source : ∀ n, Visited A n → (region w.2 n ∩ onSphere W).Nonempty → S11.sourcePoint (K13.alone w'.2.1) 0 n = S11.sourcePoint (K13.alone w.2.1) 0 n
  list : ∀ n, Visited A n → (region w.2 n ∩ onSphere W).Nonempty → ∀ i, P598.localTarget w'.2.1 n V i = P598.localTarget w.2.1 n V i
  all : ∀ n, Visited A n → region w.2 n ⊆ onSphere V → ∀ i, aim w'.2 n i = aim w.2 n i
  goals : ∀ a, (cell w.2 A a ∩ onSphere W).Nonempty → ¬cell w.2 A a ⊆ onSphere V → ∀ i ≤ (A a).goal, aim w'.2 (A a).caller i = aim w.2 (A a).caller i

/-- **Ways**: a caller of both trees whose closed region meets P has the same routes to one target in both, up to a change of time θ. -/
def Ways (P : Window) (w : Full) (A : Visits) (w' : Full) (A' : Visits) : Prop :=
  ∀ n, Visited A n → Visited A' n → (region w.2 n ∩ onSphere P).Nonempty → ∀ j k, aim w.2 n j = aim w'.2 n k → ∃ θ : ℝ≥0 ≃o ℝ≥0, ∀ u : ℝ≥0,
    ((u : ℝ≥0∞) < life w.2 n j ↔ ((θ u : ℝ≥0) : ℝ≥0∞) < life w'.2 n k) ∧ ((u : ℝ≥0∞) < life w.2 n j →
      track w.2 n j u = track w'.2 n k (θ u) ∧ ∀ σ, (0 < jump w.2 n j σ u ↔ 0 < jump w'.2 n k σ (θ u)) ∧
        (jump w.2 n j σ u < 0 ↔ jump w'.2 n k σ (θ u) < 0) ∧ piece w.2 n j σ u = piece w'.2 n k σ (θ u))

/-- Statements about two explorations, in the windows W, P, Q of `P1553.all_ends`. -/
abbrev PairWord := Window → Window → Window → Full → Visits → Full → Visits → Prop

/-- For r and r' in two full sets (chosen before the pair): if w is r in the frame of y, w and r' are alike, both are good, and H holds, then R holds.
W lies in V, V in U; P in W and in a CONNECTED window Q inside V. -/
def Twins (H R : PairWord) : Prop :=
  ForPairs fun x y _ _ t => ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) → ∀ z a : ℂ, a ≠ 0 →
    ∀ U V W P Q : Window, Inside V U → Inside W V → points P ⊆ points W → Inside P Q → Inside Q V → IsPreconnected (Q : Set ℂ) →
      ∃ S S' : Set Explored, (∀ᵐ r ∂K13.jointInput x q, r ∈ S) ∧ (∀ᵐ r ∂K13.jointInput y q', r ∈ S') ∧
        ∀ r ∈ S, ∀ r' ∈ S', ∀ w, Moved t z a r w → ∀ A A', Good w A → Finish w A → Good r' A' → Finish r' A' → Alike U V W w A r' →
          H W P Q w A r' A' → R W P Q w A r' A'

end CriticalFK.P1993
