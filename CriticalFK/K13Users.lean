import CriticalFK.K13P598
import CriticalFK.P1621Pairs
import CriticalFK.P701Conv
import CriticalFK.P1586Defs
import CriticalFK.P1759Defs
import CriticalFK.P1761Explored

/-! K13, test (C), second part: **the users of the clause**, their texts with `HasExploration` as additional hypothesis. When the clause stands in `IsSurface`, each is the
old text word for word. For P1586 the theorems `*_weaker` check this: the old text implies the new one. `PairWeyl` and `PairBalls` are
copied from `P1621Use.lean`, which is not imported because it does not compile at present. In all of them the clause is used in one way: the tree
is a Borel function of the exploration D (`determines_countable`), and the law of D given the marked sphere is explicit (`field`, `fresh`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13
open I01 P701 P1621

/-- **`P1761.Explored` from the clause.** Why it is enough: take a positive address a with visit V, which is fresh. Everything below a is a
function of the restrictions of J' and h to the caller of V, its source, targets, and the sources and targets of the callers strictly inside it. Given the marked
sphere, J (added field) and the outside, these are: fair directions of the loops inside (`field`; J' and J are independent colourings of the same loops),
and fresh ends (`fresh`). `inside` does not contain the node a, so the touching point does not occur in it. The kernel reads the fields in U and the place
of a, and the same recipe serves for all addresses, because the number of a caller does not enter its law. For the blue root the text needs nothing more:
`outer z U []` hides the whole tree. Steps: (1) `determines_countable`; (2) the visit of a child strictly inside a depends on data inside only
(induction over addresses, `child_unique`); (3) independence of the data inside and outside given the base (product measure in `freshLaw`, fair directions
as `P1759.Gap1`); (4) the number of the caller of a is random: sum over n (P227PairAe). Doubtful: (3) for the directions. -/
def Explored_of : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → HasExploration (inputLaw x) → P1761.Explored (inputLaw x)

/-- **`P1586.InteriorContents` with the clause.** Why it is enough: the idea of `P1586.Gap1` uses that the tree is an exploration with fresh ends and fair directions given
both fields, which are `shown`, `fresh` and `field`; `turned` counts labels from the source, so the touching point drops out
(`Visit.sourceNumber` cancels in `Visit.label`). The central loop has a positive chance to lie outside of a given wall by `OnSphere`. -/
def InteriorContents : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → HasExploration (inputLaw x) → ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∃ ι : Kernel (S15.LocalPair U) P1586.Content, IsFiniteKernel ι ∧
      (∀ᵐ F ∂fieldsLaw x, P1586.HasWall K U F → ι (S16.localFields U F) ≠ 0) ∧
      fieldsLaw x ⊗ₘ ι.comap (S16.localFields U) (P589.localFields_measurable U) ≪
        (P1586.contentLaw x K U).map fun r => (r.1,P1586.turned r.2)

/-- **`P1586.LocalTouch` with the clause.** Why it is enough: the clause says where the touching point is, `embed (trunk j.1)` for the branch of the parent in J' (`Child`,
`Enters.touch`), and ρ if the disk is a root. So the content is a function of the turned content and this point (`sourceNumber`, `label`), and the point is read
from J' in U, source and targets of the parent, if the parent finds the disk before it leaves U. That this has positive chance given the outside is a statement
about the branch in a free field and not about the clause; it stays the doubtful part of P1586. -/
def LocalTouch : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → HasExploration (inputLaw x) → ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∃ β : Kernel (S15.LocalPair U × P1586.Content) P1586.Content, IsFiniteKernel β ∧
      (∀ᵐ r ∂(P1586.contentLaw x K U).map fun r => (r.1,P1586.turned r.2), β (P1586.nearRead U r) ≠ 0) ∧
      ((P1586.contentLaw x K U).map fun r => (r.1,P1586.turned r.2)) ⊗ₘ β.comap (P1586.nearRead U) (P1586.nearRead_measurable U) ≪
        (P1586.contentLaw x K U).map fun r => ((r.1,P1586.turned r.2),r.2)

/-- **`P1586.ColourRead` with the clause**. The fields in U show the
colour of a positive disk around K in U, given its place. Why it is enough: a is a positive address, so its closed cell is the closed cell of a visit, bounded by a wall in U
(`Realizes`, `Visit.Shows`); the bit of the visit is the sign of the node, the clause `field` ties the directions of the walls to the signs, and `S07.LabelRule` gives
the opposite bit to the other side, so the parity `P598.blueAt` is the colour of the side of this wall (induction over the address). The added field J is painted with
the same colours (`P705.paintedKernel`, `I01.wallBlue`): on a blue side its mean is 0 modulo 4 in height-gap units, on a red side 2 modulo 4 (p. 142); the mean on the closed
disk is a Borel function of J on U and the place. See `P1586.Gap3`. -/
def ColourRead : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → HasExploration (inputLaw x) → P1586.ColourOf (fieldInputLaw .marks x)

/-- **`P1621.PairWeyl` with the clause for both surfaces.** Why it is enough: the explorations of x and y can be put on one space so that J' has the same directions in U,
and sources and targets in U are the same: the lengths in U differ by the constant factor t (`IsWeylChange`), so their laws in U are equal up to a factor, and `freshLaw`
is a product over disjoint parts of the rims. `OneTreeLaw` gives one reading for x and y, also if one has random and one has exact size. The pieces in K are then the same
up to units; this is `Gap6` to `Gap8` of the new texts (`K13P598.lean`) for two inputs in place of copies. Size as in the plan of P701. -/
def PairWeyl : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    HasExploration (inputLaw x) → HasExploration (inputLaw y) →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Λ : Measure (Pt Ω × Pt Ω'), IsLift x y P Λ ∧
        (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Λ.map fun q => ptInput x q.1) ∧
        (fieldsLaw y ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Λ.map fun q => ptInput y q.2) ∧
        ∀ᵐ q ∂Λ, ∃ c b, SamePieces x y 0 1 K U c b (ptChart q.1,ptChart q.2) ∧
          SameNames L N c b (ptChart q.1,ptChart q.2)

/-- **`P1621.PairBalls` with the clause for both surfaces.** Why it is enough: as for `PairWeyl`, along the sequence n; the clause is a property of the two input laws
and does not see n. Only finitely many balls around S are changed, and data in disjoint windows are independent given the base (`freshLaw`). -/
def PairBalls : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N →
    HasExploration (inputLaw x) → HasExploration (inputLaw y) →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
      (∀ n, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ n)) (U : Set ℂ)) →
    ∀ P : ℕ → Measure (Fields × Fields), (∀ n, IsProbabilityMeasure (P n) ∧
      (P n).map Prod.fst ≪ fieldsLaw x ∧ fieldsLaw x ≪ (P n).map Prod.fst ∧ (P n).map Prod.snd ≪ fieldsLaw y ∧
      ∀ᵐ p ∂P n, BallChange S (ρ n) z a t p.1 p.2) →
      ∃ Λ : ℕ → Measure (Pt Ω × Pt Ω'), (∀ n, IsLift x y (P n) (Λ n) ∧
          ∀ᵐ q ∂Λ n, ∃ c b, SamePieces x y z a K U c b (ptChart q.1,ptChart q.2) ∧
            SameNames L N c b (ptChart q.1,ptChart q.2)) ∧
        fieldInputLaw .marks x ≪ Measure.sum fun n => (Λ n).map fun q => ptInput x q.1

/-! P1759 over the new explorations. `Frame`, `FairDirections`, `IsNaming` do not see sources, targets and ρ, and stay. -/

/-- `P1759.frameOf`: fields, central loop and base. -/
def frameOf (w : FieldInput × Data) : P1759.Frame := (P1602.rootView w.1,w.2.1.1)

theorem frameOf_measurable : Measurable frameOf :=
  (((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).prodMk
    ((P589.Colours.gaugeLoop_measurable .marks).comp (by fun_prop : Measurable fun v : FieldInput => v.1.2.1.1))).comp measurable_fst).prodMk
    measurable_snd.fst.fst

/-- `P1759.ForLaws` over `IsExploration`. -/
def ForLaws (Φ : Measure (FieldInput × Data) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ q, IsExploration q (inputLaw x) → Φ (jointInput x q)

def FairCoins : Prop := ForLaws fun Λ => P1759.FairDirections (Λ.map frameOf)

/-- `P1602.SliceAlike` with the root point. -/
def SliceAlike (c : S15.GridCode) (i : ℕ) (w w' : FieldInput × Data) : Prop :=
  P1602.SliceAlike c i (w.1,w.2.1) (w'.1,w'.2.1) ∧
  (w'.2.2 ∈ onSphere P1602.protoWindow ∨ w.2.2 ∈ onSphere (P1602.shellWindow c) → P1602.shellSphere c w'.2.2 = w.2.2)

/-- `P1759.KnowsIn` with the root point. -/
def KnowsIn (Λ : Measure (FieldInput × Data)) (U : Window) {P : Type} [MeasurableSpace P] (κ : Kernel (FieldInput × Data) P) : Prop :=
  ∀ [IsFiniteMeasure (Λ ⊗ₘ κ)],
  let a : (FieldInput × Data) × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(Λ ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (Λ ⊗ₘ κ) a l),
    ∀ V O : Window, P598.Inside V O → P598.Inside O U → P1759.Classes (fun w w' => SameLocal V O w.2 w'.2) ω

theorem KnowsIn.knows {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel Input Data} {U : Window}
    {κ : Kernel (FieldInput × Data) Seeds} (h : KnowsIn (jointInput x q) U κ) : Knows x q U κ := by
  intro i a
  filter_upwards [@h i] with l hl
  filter_upwards [hl] with ω hω using fun V O hV hO _ => hω V O hV hO

/-- `P1759.IsEndpointPool`: sources, targets and root point in one spot. -/
structure IsEndpointPool (Λ : Measure (FieldInput × Data)) (E : P1759.Spot → Kernel (FieldInput × Data) Seeds)
    [∀ a, IsMarkovKernel (E a)] : Prop where
  fresh : ∀ (I : Type) [Fintype I] (p : I → P1759.Spot), P1759.Apart p →
    (Λ ⊗ₘ P1759.piKernel fun i => E (p i)).map (fun r => (frameOf r.1,r.2)) = (Λ.map frameOf).prod (Measure.pi fun _ => seedsLaw)
  moved : ∃ G : Set (FieldInput × Data), (∀ᵐ w ∂Λ, w ∈ G) ∧ ∀ (c : S15.GridCode) (i : ℕ), P557.Free c → (P557.ringAt c).label = i →
    ∀ w ∈ G, ∀ w' ∈ G, SliceAlike c i w w' → E (.shell c) w ≪ E .proto w'
  shows : ∀ a : P1759.Spot, LeavesRoom a.win → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P)
    [IsMarkovKernel κ], P1759.FrameKnown (Λ.map frameOf) a.win κ → KnowsIn Λ a.win ((κ.comap frameOf frameOf_measurable) ×ₖ E a)

/-- **`P1759.Gap7`, new text.** Why the clause is enough: `fresh` is the old third clause, now also given the marked sphere, and with ρ: one more independent point, uniform on
the central loop. The seeds get one more process, for ρ, on the part of the central loop in each level; the central loop is in the `Frame`. The rest of the idea stays. -/
def EndpointPools : Prop := ForLaws fun Λ => ∀ N, P1759.IsNaming (Λ.map frameOf) N →
  ∃ (E : P1759.Spot → Kernel (FieldInput × Data) Seeds) (_ : ∀ a, IsMarkovKernel (E a)), IsEndpointPool Λ E

/-! The old texts imply the new ones. -/

theorem interiorContents_weaker (h : P1586.InteriorContents) : InteriorContents := fun Ω m x hx _ => @h Ω m x hx
theorem localTouch_weaker (h : P1586.LocalTouch) : LocalTouch := fun Ω m x hx _ => @h Ω m x hx

/-- `Explored_of` and `ColourRead` give the clause `FromExplored` of P1761, which `GermZeroOne_repaired` and L8.2 use. -/
theorem fromExplored_of (h : Explored_of) (hc : ColourRead) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    (hE : HasExploration (inputLaw x)) : P1761.FromExplored (inputLaw x) := ⟨Ω,_,x,hx,h Ω x hx hE,hc Ω x hx hE,Measure.AbsolutelyContinuous.rfl⟩

end CriticalFK.K13
#print axioms CriticalFK.K13.fromExplored_of
#print axioms CriticalFK.K13.localTouch_weaker
