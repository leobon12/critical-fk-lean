import CriticalFK.P579Repair
import CriticalFK.P506PlanDefs
import CriticalFK.I01DefsPrototype
import CriticalFK.I01DefsFan
import CriticalFK.I01DefsPrimaryExtraction

/-! P579, objects of the plan for Lemma 10.16, first part (pp. 192--193): the paired sphere of the
ordinary law with its uniformized chart, primal edges in it, the discrete drawing of an exploration,
and the two halves (main exploration, inner exploration) of the statement that near and far set
keep a distance. All statements about the chart concern ONE sample; no coupling, no limit object. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P579
open I01

section Edges
variable {n : ℕ+} (M : ST1.Decorated n)

/-- From the origin of the dart to the middle of its primal edge. -/
def edgeHalf (d : ST1.Dart n) : Set (ST1.FlagSphere M.1.val) :=
  ST1.flagInclusion M.1.val (d,false) '' {p : ST1.Triangle | ST1.barycentric p 2 = 0}

/-- The whole primal edge (open or closed). -/
def edgeSet (d : ST1.Dart n) : Set (ST1.FlagSphere M.1.val) :=
  edgeHalf M d ∪ edgeHalf M (ST1.edgeFlip n d)

/-- The union of finitely many primal edges. -/
def edges (w : Finset (ST1.Dart n)) : Set (ST1.FlagSphere M.1.val) := ⋃ d ∈ w, edgeSet M d

/-- What a separator in a disk uses of a primal edge: the whole edge if the boundary is blue; for a
red boundary the half at the origin, since a primal edge crosses a red rim in its middle. -/
def part (red : Bool) (d : ST1.Dart n) : Set (ST1.FlagSphere M.1.val) :=
  bif red then edgeHalf M d else edgeSet M d

/-- The middle of a base of the triangulation. -/
def sideMiddle : S03.TutteSide M → ST1.FlagSphere M.1.val
  | .inl t => ST1.flagInclusion M.1.val t (ST1.triangleCorner 1)
  | .inr q => ST1.flagInclusion M.1.val (S03.triangleFlag M q) (ST1.triangleCorner 1)

variable {M}

/-- The points of the rim of an embedded disk where a primal edge from outside can touch it: the
vertices of a blue rim, the middles of the sides of a red rim. -/
def rimVertices (red : Bool) (D : EmbeddedDisk M) : Set (ST1.FlagSphere M.1.val) :=
  {q | q ∈ D.cell ∧ ∃ i < D.filling.1, ∃ a, S03.boundaryDart D.filling.2 i = some a ∧
    q = bif red then sideMiddle M (D.dart a) else sideOrigin M (D.dart a)}

/-- The part of the edges in the disk. -/
def edgesIn (D : EmbeddedDisk M) (w : Finset (ST1.Dart n)) : Set (ST1.FlagSphere M.1.val) :=
  edges M w ∩ D.cell

end Edges

/-! ### The paired sphere of the ordinary law in its uniformized chart -/

abbrev zMap (z : PalmSample) : ST1.Decorated (ST4.size z.1) := ST1.representative z.2.1.1.1

/-- The uniformization with the three area marks at 0, 1, ∞, as in `I01.walkPoint`. -/
def zPlace (z : PalmSample) : ST1.FlagSphere (zMap z).1.val → ST1.Sphere :=
  ST4.uniformization (zMap z).1 z.2.1.1.2

/-- The disk of the marked loop with a rim of the given colour. -/
def cutSide {X : Type*} (red : Bool) (q : X × X) : X := bif red then q.2 else q.1

def zDisk (red : Bool) (z : PalmSample) : S08.Filling :=
  ((embeddedCut (markedLoop z)).map fun q => (cutSide red q).filling).getD pointFilling

/-- All flags and all sides are smaller than `ε` in the chart. -/
def Mesh (z : PalmSample) (ε : ℝ) : Prop :=
  (∀ t, Small ε (zPlace z '' range (ST1.flagInclusion (zMap z).1.val t))) ∧
    ∀ a, Small ε (zPlace z '' tutteSideTrace (zMap z) a)

/-- A region with two ports. -/
abbrev PortRegion := Set ST1.Sphere × Set ST1.Sphere × Set ST1.Sphere

/-- Nonempty ports in a connected open region which avoids the three marks. -/
def PortRegion.Valid (u : PortRegion) : Prop :=
  IsOpen u.1 ∧ IsConnected u.1 ∧ (∀ i, ST1.targetMark i ∉ u.1) ∧
  IsOpen u.2.1 ∧ u.2.1.Nonempty ∧ u.2.1 ⊆ u.1 ∧ IsOpen u.2.2 ∧ u.2.2.Nonempty ∧ u.2.2 ⊆ u.1

/-- At most `b` primal edges, all in the region, carry a curve from one port to the other. -/
def Port (z : PalmSample) (u : PortRegion) (b : ℝ) : Prop :=
  ∃ (c : C(unitInterval, ST1.Sphere)) (w : Finset (ST1.Dart (ST4.size z.1))),
    c 0 ∈ u.2.1 ∧ c 1 ∈ u.2.2 ∧ range c ⊆ u.1 ∧ (w.card : ℝ) ≤ b ∧
    range c ⊆ zPlace z '' edges (zMap z) w ∧ zPlace z '' edges (zMap z) w ⊆ u.1

/-- `h` is the chart of the main disk `y.main` which one gets by identifying it with the disk
of `z` of the same colour: dart by dart, linear on each flag. The last clauses are consequences; an
edge of the sphere of `z` has the same part in the disk as an edge of the disk, or it meets the disk
at the points `rimVertices` only. -/
structure ChartFor (red : Bool) (z : PalmSample) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)
    (h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere) : Prop where
  cont : ContinuousOn h (Coloured.interiorAt red J).cell
  inj : InjOn h (Coloured.interiorAt red J).cell
  disk : ∃ q, embeddedCut (markedLoop z) = some q ∧
    ∃ e : S03.DiskDart y.main.2 ≃ S03.DiskDart (cutSide red q).filling.2,
      (∀ a, e (S03.diskFlip y.main.2 a) = S03.diskFlip (cutSide red q).filling.2 (e a)) ∧
      (∀ a, e (S03.diskNext y.main.2 a) = S03.diskNext (cutSide red q).filling.2 (e a)) ∧
      (S03.boundaryDart y.main.2 0).map e = S03.boundaryDart (cutSide red q).filling.2 0 ∧
      h '' (Coloured.interiorAt red J).cell = zPlace z '' (cutSide red q).cell ∧
      (∀ a t t', (Coloured.interiorAt red J).dart a = .inl t → (cutSide red q).dart (e a) = .inl t' → ∀ p,
        h (ST1.flagInclusion _ t p) = zPlace z (ST1.flagInclusion _ t' p)) ∧
      ∀ a, h '' tutteSideTrace _ ((Coloured.interiorAt red J).dart a) = zPlace z '' tutteSideTrace _ ((cutSide red q).dart (e a))
  flags : ∀ t ∈ (Coloured.interiorAt red J).flags, ∃ t',
    h '' range (ST1.flagInclusion _ t) = zPlace z '' range (ST1.flagInclusion (zMap z).1.val t')
  sides : ∀ a, ∃ a', h '' tutteSideTrace _ ((Coloured.interiorAt red J).dart a) =
    zPlace z '' tutteSideTrace (zMap z) a'
  edge : ∀ d', (∃ d, part (ST1.representative J.sample.1) red d ⊆ (Coloured.interiorAt red J).cell ∧
      h '' (edgeSet _ d ∩ (Coloured.interiorAt red J).cell) =
        zPlace z '' edgeSet (zMap z) d' ∩ h '' (Coloured.interiorAt red J).cell) ∨
    zPlace z '' edgeSet (zMap z) d' ∩ h '' (Coloured.interiorAt red J).cell ⊆
      h '' rimVertices red (Coloured.interiorAt red J)

/-! ### The joint law -/

/-- Directions and target for the main disk `T`; the part of `I01.targetedMain` behind the disk. -/
def exploreMain (δ : TargetedDesign) (r : ℝ) (T : S08.Filling) : Measure TargetedSample :=
  ((Measure.pi fun _ : Fin (S03.diskLoops T.2) => coinLaw).prod (uniformBelow (T.1-1))).map
    fun w => ⟨T, List.ofFn w.1, w.2+1, ⌊(δ.time : ℝ)*r⌋₊, 0, 0, [], []⟩

/-- An ordinary paired sphere at the dyadic perimeter below `P`, and the targeted exploration of
its disk with the given colour with all further choices of `I01.targetedInner`. -/
def pairedLaw (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) :
    Measure (PalmSample × TargetedSample) :=
  (ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P))).bind fun z =>
    ((exploreMain δ r (zDisk red z)).bind (targetedInner e r)).map (Prod.mk z)

/-! ### The discrete drawing -/

/-- One step cuts `T` into the detached disk `C` and the next polygon `E`, without a target. -/
def Splits (T : S08.Filling) (g : F14.Step) (C E : S08.Filling) : Prop :=
  match g with
  | .bridge .left j => j = C.1 ∧ ∃ h : T.1 = C.1+E.1+2, BridgeAssembly C.2 E.2 (h ▸ T.2)
  | .bridge .right j => j = C.1 ∧ ∃ (D : S03.Disk E.1) (h : T.1 = E.1+C.1+2),
      BridgeAssembly D C.2 (h ▸ T.2) ∧ IsReroot D E.2 (E.1-1)
  | .face side runs => ∃ E' : S03.Disk E.1, FaceAssembly side runs C.2 E' T.2 ∧
      IsReroot E' E.2 (ringRoot side runs.length E.1)

/-- The list of steps cuts `T` down to `S`. -/
inductive Runs : S08.Filling → List (F14.Step × S08.Filling) → S08.Filling → Prop
  | nil (T S : S08.Filling) (h : T.1 = S.1) (hr : IsReroot (h ▸ T.2) S.2 0) : Runs T [] S
  | cons (T C E S : S08.Filling) (g : F14.Step) (w : List (F14.Step × S08.Filling))
      (h : Splits T g C E) (hr : Runs E w S) : Runs T ((g,C) :: w) S

/-- The whole rim of a polygon of a drawn trace. -/
def DrawnTrace.rim {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) (u : ℕ) :
    Set (ST1.FlagSphere M.1.val) := ⋃ i, (G.state u).slotTrace i

/-- Every executed step is drawn; the polygons shrink; a slot keeps its label until it is
consumed; what was cut off touches the later polygons at their rims only. -/
def Drawn {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) : Prop :=
  let W := G.trace.steps.length
  G.states.length = W ∧
  (∀ u ≤ W, P506.DiskGeometry (G.state u) ∧
    ((G.state u).filling.1 : ℤ) = G.trace.height u - G.trace.floor u + 1) ∧
  (∀ u x, G.trace.steps[u]? = some x → (G.child u).filling = x.2 ∧
    EmbeddedStep (G.state u) x.1 (G.child u) (G.state (u+1))) ∧
  (∀ u < W, (G.state u).cell = G.exposed u ∪ (G.child u).cell ∪ (G.state (u+1)).cell) ∧
  (∀ u v : ℕ, u ≤ v → v ≤ W → ∀ L : ℤ,
    (∀ w : ℕ, u ≤ w → w ≤ v → G.trace.floor w ≤ L ∧ L < G.trace.height w) →
    (G.state u).slotTrace (G.trace.height u - L).toNat =
      (G.state v).slotTrace (G.trace.height v - L).toNat) ∧
  ∀ u v : ℕ, u < v → v ≤ W →
    (G.exposed u ∪ (G.child u).cell) ∩ (G.state v).cell ⊆ DrawnTrace.rim G v

/-- Explorations are drawn, and the balanced traces are lists of such steps. -/
def Drawing : Prop :=
  (∀ (n : ℕ+) (M : ST1.Decorated n) (T : EmbeddedDisk M) (l : List (F14.Step × S08.Filling))
      (S : S08.Filling), P506.DiskGeometry T → Runs T.filling l S →
      Drawn (drawTrace ⟨T.filling.1,l,S⟩ T)) ∧
  ∀ (c : F14.DiskCode) (T : S08.Filling), c.WellFormed → Represents c T →
    Runs T (balancedTrace c).steps (balancedTrace c).survivor

/-! ### Near and far set, cut along the rim of the offspring disk in use -/

/-- For a red rim: no rim point separates `N` from `F` in the disk. A red bridge is crossed by no
primal edge of the disk, so a cut at a bridge is no separator. (A blue one is cut by a rim edge.) -/
def Unpinched {n : ℕ+} {M : ST1.Decorated n} (red : Bool) (D : EmbeddedDisk M)
    (N F : Set (ST1.FlagSphere M.1.val)) : Prop :=
  red = true → ∀ v ∈ rimVertices red D, ∃ S, IsPreconnected S ∧ S ⊆ D.cell \ {v} ∧
    (S ∩ N).Nonempty ∧ (S ∩ F).Nonempty

theorem Unpinched.mono {n : ℕ+} {M : ST1.Decorated n} {red : Bool} {D : EmbeddedDisk M}
    {N F N' F' : Set (ST1.FlagSphere M.1.val)} (h : Unpinched red D N F) (hN : N ⊆ N')
    (hF : F ⊆ F') : Unpinched red D N' F' := fun hr v hv => by
  obtain ⟨S, h1, h2, h3, h4⟩ := h hr v hv
  exact ⟨S, h1, h2, h3.mono (inter_subset_inter_right _ hN), h4.mono (inter_subset_inter_right _ hF)⟩

section Halves
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

/-- The offspring disk in use. -/
def usedDisk : EmbeddedDisk (ST1.representative J.sample.1) :=
  (drawnMain red y J).child (y.aperture e r).step

/-- The rim of the offspring disk in use, at the distances `S` from the slot of the label. -/
def usedArc (S : Set ℕ) : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  (usedDisk red e r y J).arc ((y.trace.apertureSlot (y.aperture e r).step
    (y.trace.label y.base e.half.coordinate)).getD 0) S

/-- The arc within `k v P` of the label. -/
def nearArc (k : ℝ) : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  usedArc red e r y J {i | (i : ℝ) ≤ k * (e.regime.v : ℝ) * P}

def nearMain : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.mainGap ∪ Z.gapOffspring ∪ Z.innerFrontierBands ∪ Z.seamNearBand

def nearHelper : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.helperGap ∪ Z.helperInnerBands

def farMain : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.mainOuter ∪ Z.outerOffspringExceptJ ∪ Z.retainedPinch ∪ Z.seamOutsideOpenBand ∪
    Z.exteriorWithRetainedRim

def farHelper : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.helperTail ∪ Z.helperTailOffspring

variable (h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere)

/-- The main half. `N` is a connected set around the near pieces of the main exploration, `F` a
connected set in the disk around its far pieces, at distance `ε₁`. (The pieces alone need not
be connected: a ring child is joined to its pinch by triangles of the ring only.) `N` comes close
to the offspring disk in use only at the arc within `6 v P` of the label, and this arc keeps the
distance `ε₁` from `F`, too. -/
def MainGood (ε₁ ε' ε₂ : ℝ) : Prop :=
  (e.kind = .initialWall → closure (farMain red e r P y J) ⊆ (Coloured.interiorAt red J).cell) ∧
  ∃ N F, IsConnected N ∧ closure (nearMain red e r P y J) ⊆ N ∧ N ⊆ (Coloured.interiorAt red J).cell ∧
    IsConnected F ∧ closure (farMain red e r P y J) ∩ (Coloured.interiorAt red J).cell ⊆ F ∧ F ⊆ (Coloured.interiorAt red J).cell ∧
    Unpinched red (Coloured.interiorAt red J) N F ∧
    (∀ x ∈ N, ∀ x' ∈ F, ε₁ ≤ dist (h x) (h x')) ∧
    (e.hasHelper = true →
      nearArc red e r P y J 4 ⊆ N ∧
      (∀ x ∈ nearArc red e r P y J 6, ∀ x' ∈ F, ε₁ ≤ dist (h x) (h x')) ∧
      F ∩ (usedDisk red e r y J).cell ⊆ usedArc red e r y J {i | 8 * (e.regime.v : ℝ) * P < i} ∧
      ∀ x ∈ N, ∀ x' ∈ (usedDisk red e r y J).cell, dist (h x) (h x') < ε₂ →
        ∃ s ∈ nearArc red e r P y J 6, dist (h x') (h s) < ε')

/-- The inner half: the same for the exploration inside the offspring disk in use. -/
def HelperGood (ε₁ ε' ε₂ : ℝ) : Prop :=
  let K := usedDisk red e r y J
  K.cell ⊆ (Coloured.interiorAt red J).cell ∧ (nearArc red e r P y J 4).Nonempty ∧
  ∃ N F, IsConnected N ∧ closure (nearHelper red e r P y J) ⊆ N ∧ nearArc red e r P y J 4 ⊆ N ∧
    N ⊆ K.cell ∧ IsConnected F ∧ closure (farHelper red e r P y J) ⊆ F ∧ F ⊆ K.cell ∧
    (F ∩ usedArc red e r y J {i | (e.regime.D : ℝ) * P ≤ i}).Nonempty ∧
    (∀ x ∈ nearArc red e r P y J 6, ∀ x' ∈ F, ε₁ ≤ dist (h x) (h x')) ∧
    (∀ x ∈ N, ∀ x' ∈ F, ε₁ ≤ dist (h x) (h x')) ∧
    (∀ x ∈ N, ∀ x' ∈ usedArc red e r y J {i | 8 * (e.regime.v : ℝ) * P < i}, ε₁ ≤ dist (h x) (h x')) ∧
    ∀ x ∈ N, ∀ x' ∈ (Coloured.interiorAt red J).cell, x' ∉ K.cell → dist (h x) (h x') < ε₂ →
      ∃ s ∈ nearArc red e r P y J 6, dist (h x') (h s) < ε'

/-- What is used: connected sets in the disk around the near and around the far set, at a
distance in the chart; the far set contains the whole exterior or lies in the disk. -/
def Apart (ε : ℝ) : Prop :=
  let S := S20.farSet (passagePieces red e r P y J)
  (S ⊆ (Coloured.interiorAt red J).cell ∨ closure (Coloured.interiorAt red J).cellᶜ ⊆ S) ∧
  ∃ N F, IsConnected N ∧ S20.nearSet (passagePieces red e r P y J) ⊆ N ∧ N ⊆ (Coloured.interiorAt red J).cell ∧
    IsConnected F ∧ S ∩ (Coloured.interiorAt red J).cell ⊆ F ∧ F ⊆ (Coloured.interiorAt red J).cell ∧
    Unpinched red (Coloured.interiorAt red J) N F ∧
    ∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist (h x) (h x')

end Halves

/-- Buffered and regular: the samples of Lemma 10.16. -/
def Tested (e : PassageCase) (r P : ℝ) (y : TargetedSample) : Prop :=
  y ∈ targetedBuffered e r P ∧
    RegularRecord e r P (passageRecord e r P (targetedView e r y))

/-- In probability: a property with constants `ε₁`, then `ε₂` depending on any tolerance `ε'`. -/
def TightGood (red : Bool) (e : PassageCase) (δ : TargetedDesign)
    (Q : ℝ → ℝ → ∀ (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2),
      (ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere) → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ η : ℝ≥0, 0 < η → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε' : ℝ, 0 < ε' → ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ᶠ r : ℝ in atTop,
    let P := unitPerimeter r
    pairedLaw red e δ r P {w | Tested e r P w.2 ∧ ¬ ∀ J h, Coloured.joinedAt red w.2.main.2 = some J →
      ChartFor red w.1 w.2 J h → Q r P w.2 J h ε₁ ε' ε₂} ≤ η

end CriticalFK.P579
