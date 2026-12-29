import CriticalFK.P2153Join
import CriticalFK.P1311Main
import CriticalFK.P1341Base

/-! PLAN of P2153 for `P1548.Gap19` (equal data): two good charts whose blocks ask for partner families of parts have the same block data. Words: `P2153Defs`. Proved: everything finite (rows by positions, local numbers, limits of
the rows: `P2153List`, `P2153Chart`, `P2153Join`) and the assembly at the end of this file. Open: eight statements about limits; two pieces i, j of the block at a time, never the rest of the lists. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2153
open I01 P1548
open K13 (Data IsExploration)
open P598 (Good Inside)

/-- Colours and sides. The callers of partners have the same colour, and if a rim of P lies on a rim of Q, then Q works on the open side of P for both inputs or for none.
Idea (colour): `K13.ColourRead` = `P1950.ColourRead_of` reads the colour of a positive disk from its core and the field near it, and `Twins` has equal fields on U. Take K = ∅ and a small positive child in W, which is born in the passage or
is the arc's own neighbour: `KidMatch`, `SameChild` give the same disk, its mother has the other colour; for an arc of the ring b use an outermost ring in b near the arc (`Rings` in both directions). From tree colours to `addressBlue`: `P1587.blue_follow`, names by `ReadsAll`.
Idea (sides): W need not be connected, so callers with one roof in r can have two roofs in r' (a ring outside of W between them); hence the premise `Overlap`. On the common piece of rim there is an arc of a ring; which side of it P leaves open and on which side Q works is
seen in W near the arc (`Mate`, `under_near`, `under_ring` of `P2148Mate`, `P2148Under`). -/
def Gap1 : Prop := OnPairs fun y b b' =>
  (∀ p i i' P P', b.Spot p i P → b'.Spot p i' P' → b.blue i = b'.blue i') ∧
  ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → ∀ k < 2, ∀ l < 2, ∀ σ o φ, b.Overlap y (i,true,k) (j,false,l) σ o φ →
    (Facing b.r.1.1 P k Q ↔ Facing b'.r.1.1 P' k Q')

/-- Sizes of one piece: outer length of a slice, both sides, duration and side path of a passage, perimeter of a terminal have equal limits.
Idea: one piece at a time. Slice: outer bases over the scale tend to the fraction (f - e) times the length of the ring (`P1996`, `P2137.part_ae`, `P2068`), and `arc_same` (`P2148Edge`, `P2148Rings`) says that partners have the same length. Passage: number of steps over
`peelingTime` tends to t - s, the side path of the events tends to the increments of `sideOf` from s on (`P1772.late_run`, `P1819.axes_limit`, `P1819.Fit`, `P2135.sweep_shape`); `SamePassage` has the same t - s and the same increments, because all children lie in W
(`Within`; `P2071.pieces_inside`). Terminal: the sum of both sides at the stop, `SameEnd` (`P2135.terminal_shape`). Pieces and ranks: `P1159.sweep_piece`, `P1345Rings`. -/
def Gap2 : Prop := OnPairs fun y b b' => ∀ p i i' P P', b.Spot p i P → b'.Spot p i' P' → Sized y b b' i i'

/-- Rims of one piece. Every interface of a piece has a limiting length, the same for partners, and equal parts of it have the same limit set.
Idea: name the limit of the interface by the input. Slices: `RingPanel.interface` counts bases in the order of the ring word, on both sides of the ring; the limit is an arc of `ringPath` (`P2068`, `P2104.shows`, `P2137.ring_set`), and `SameArc` with `not_reversed`,
`arc_same` (`P2148`) gives the same arcs with the same lengths. Passages: the created and the consumed slots are a segment behind the tip (`freshSides`), of the length side minus running minimum; the rim is a continuous curve of the length, through arcs of children of the caller
and older rims; it is read from the children, their births and the sides, so `SamePassage` with `Within` determines it (`P2070Chain`, `P2070Ends`, `P2070Atoms`, `P2078.limits_of`). Terminals: rim of the remaining cell from the tip, `SameEnd`; whole rims: `P2082.path_match`; a fresh one starts
at its root, `sourceOf` is equal. Bridges and the root slice consume one slot: length 0. Ends ψ = L are left out. -/
def Gap3 : Prop := OnPairs fun y b b' => ∀ p i i' P P', b.Spot p i P → b'.Spot p i' P' → ∀ (o : Bool), ∀ k < 2,
  ∃ L, b.Reach y (i,o,k) L ∧ b'.Reach y (i',o,k) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,o,k) φ ψ = b'.rim y (i',o,k) φ ψ

/-- Same slots = same place on the same side; ONE surface, one chart. Near an inner place φ of the interface which P creates, its slots are slots of the interface which Q consumes, moved by a constant or reflected, if and only if Q works on the open side of P and the two rims are the same sets near φ.
Idea: a rim is a simple curve up to touching, and every piece of it contains arcs of rings; on one side of a ring an edge has one label (`S08` incidence, `P1984Names`, `P1689Slot`). Forward: equal labels have equal edges, so `rim` agrees (continuity of the rim in the length), and a label stays on the rim of
callers with one roof: only a slice changes the side. Backward: on an arc of a ring both interfaces have the labels of one side of the ring at the same sets, so labels agree at a dense set of places; interfaces are segments of the rims, and rims are cut and passed to children in segments
(`P1997Kids`, `P1649`, `P1981`, `P1989`: transports of one surface), so all slots between two common ones are common, with one constant. Lengths over the scale give o. -/
def Gap4 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → ∀ k < 2, ∀ l < 2, ∀ σ o φ,
  (b.Common y (i,true,k) (j,false,l) σ o φ ↔ Facing b.r.1.1 P k Q ∧ b.Overlap y (i,true,k) (j,false,l) σ o φ)

/-- Branches out of passages and other pieces which are no slices. If common places agree (`SameCommon`), then orientation, number and limits of the branches agree.
Idea: only a sweep creates slots (`P965.quiet_port`). A branch with many slots is an interval of places φ with one (σ,o): `SameCommon` gives their number, order and limits; two neighbours have different (σ,o). The orientation is the one of the long branches, since the other one has as many values as slots
(`P965`, `P2070Atoms`). Contacts by single slots: the active slot after the sweep, which stands in both side lists and is consumed by the bridge or by the root slice at the stop of the sweep, or by the next piece of the same caller; and the root or the target of a child, when it lies on the created side.
In each case it is seen from the two parts (same caller, stop of P = start of Q, or place of the end of a long branch), and `SamePart`, `Near.only`, `Near.born` (`P2148Clock`, `P2148Mate`) carry it over. For single slots all values are O(1), so the limit is 0 or the o of the end. No statement about whole lists. -/
def Gap5 : Prop := OnPairs fun y b b' => SameCommon y b b' → ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → b.isChunk i = false → SameBranches y b b' i j i' j'

/-- Branches out of slices of rings, the central ring included. Same claim as `Gap5` for the other sources.
Idea: `RingPanel.interface` numbers the bases of the slice from its begin. Outer side (blue side of the central ring): the consumers work on the mother after the jump; inner side (red side): on the child, whose rim is the ring, cut at source and target. Long branches as in `Gap5`.
Single slots: the outer base next to the root of the ring, only for slices with an end at start or stop, and then `SamePart` has `SameBirth`, so the ring was found on the same side at the same point; and the source of the child in both side lists, but there long branches begin.
Values: `P1981`, `P1989`, `P1647` (one surface), `P965.jumpAt`, `P965.innerBefore`; lengths of inner sides: `SliceBalance` (`P872.mesh_of_marked`). -/
def Gap6 : Prop := OnPairs fun y b b' => SameCommon y b b' → ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → b.isChunk i = true → SameBranches y b b' i j i' j'

/-- Entries. Modes and trees of the disks which the block enters have the same limits.
Idea: `P1996.EntriesAt` (`P1996.Gap2`, `P1997`, `P2079`): the entries of the block are its terminals, in the order of the rows, and the children cut off in its passages, ranked by perimeter; limits of perimeters are different, so the ranking is read from the limit. Partners have the same children with the same
perimeters (`SamePassage`, `KidMatch`; `Within` makes all of them `SameChild`), and terminals correspond by position (`SameEnd`). Child: `SameChild` has equal `normalMode` and `normalTree`. Terminal: sign from `cutSign`, `sourceOf` and `kept` give the mode, sides, births and `SameChild` the tree
(`treeBelow` after the stop; `P2079Rank`, `P2079Table`). Limits of `callerTree`: `P2078.limits_of`, `P1772.cut_limit`. -/
def Gap7 : Prop := OnPairs fun y b b' => ∀ (C : ChartCut b.e.1) (C' : ChartCut b'.e.1),
  Tendsto (fun j => finiteChartCut b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u) atTop (𝓝 C) →
  Tendsto (fun j => finiteChartCut b'.e.1 (y.primary.finite j b'.ω) (y.primary.scale j) b'.u) atTop (𝓝 C') → (entryData b.e.1 b.e.2 C).2 = (entryData b'.e.1 b'.e.2 C').2

/-- Places. Refined parts of partners at equal rational fractions, and callers below corresponding entries, have the same limit sets, so `blockPlaces` is equal.
Idea: code `.inr (k,s,t)`: piece at the position k; for a passage the events between two fractions of the duration, limit `span` at `cutTime` (`P1996.located_of`, `P2080`), equal by `SamePassage` cut at two inner times; for an arc `P2137.part_ae` and `SameArc`; for bridges and terminals the whole cell
(`P2136.at_sample`, `P1996.IsRest`, `SameEnd`); `min t 1` keeps the part inside, and s ≥ t gives the empty set on both sides. Code `.inl (i,a)`: entry i and the caller a below it, limit `core` (`P2078.caller_limit`), equal by the last clause of `SameChild`; the entries correspond by perimeter as in `Gap7`
(`P1996.EntriesAt`, `P2081`, `P2082`). `Mate.bulk_eq` (`P2148Mate`) for whole pieces. -/
def Gap8 : Prop := OnPairs fun y b b' => blockPlaces .marks y b.e.1 b.e.2 (b.ω,b.u) = blockPlaces .marks y b'.e.1 b'.e.2 (b'.ω,b'.u)

/-! ### Assembly -/

section Quantifiers
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {q : Kernel I01.SurfaceInput Data} {U W : Window}

theorem both_and {Φ Ψ : Ω → Full → MosaicMarks → Ω → Full → MosaicMarks → Prop} (h : Both y q U W Φ) (h' : Both y q U W Ψ) :
    Both y q U W fun ω r u ω' r' u' => Φ ω r u ω' r' u' ∧ Ψ ω r u ω' r' u' := by
  obtain ⟨A,B,a,b,h⟩ := h
  obtain ⟨A',B',a',b',h'⟩ := h'
  refine ⟨A ∩ A',B ∩ B',a.and a',b.and b',fun ω hω r hr ω' hω' r' hr' e e' t => ?_⟩
  obtain ⟨N,N',n,n',k⟩ := h ω hω.1 r hr.1 ω' hω'.1 r' hr'.1 e e' t
  obtain ⟨M,M',m,m',l⟩ := h' ω hω.2 r hr.2 ω' hω'.2 r' hr'.2 e e' t
  refine ⟨N ∪ M,N' ∪ M',measure_union_null n m,measure_union_null n' m',fun u hu u' hu' => ?_⟩
  exact ⟨k u (fun h => hu (.inl h)) u' fun h => hu' (.inl h),l u (fun h => hu (.inr h)) u' fun h => hu' (.inr h)⟩

theorem both_mono {Φ Ψ : Ω → Full → MosaicMarks → Ω → Full → MosaicMarks → Prop} (h : Both y q U W Φ) (H : ∀ ω r u ω' r' u', Φ ω r u ω' r' u' → Ψ ω r u ω' r' u') : Both y q U W Ψ := by
  obtain ⟨A,B,a,b,h⟩ := h
  refine ⟨A,B,a,b,fun ω hω r hr ω' hω' r' hr' e e' t => ?_⟩
  obtain ⟨N,N',n,n',k⟩ := h ω hω r hr ω' hω' r' hr' e e' t
  exact ⟨N,N',n,n',fun u hu u' hu' => H _ _ _ _ _ _ (k u hu u' hu')⟩

theorem both_of_pairs {Ψ : Ω → Full → MosaicMarks → Prop} (h : Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, Ψ ω r u) : Both y q U W fun ω r u ω' r' u' => Ψ ω r u ∧ Ψ ω' r' u' := by
  obtain ⟨A,B,a,b,h⟩ := h
  refine ⟨A,B,a,b,fun ω hω r hr ω' hω' r' hr' e e' _ => ⟨{u | ¬ Ψ ω r u},{u | ¬ Ψ ω' r' u},ae_iff.1 (h ω hω r hr e),ae_iff.1 (h ω' hω' r' hr' e'),fun u hu u' hu' => ?_⟩⟩
  exact ⟨not_not.1 hu,not_not.1 hu'⟩

theorem both_of_ae {G : Ω → Prop} (h : ∀ᵐ ω ∂y.primary.law, G ω) : Both y q U W fun ω _ _ ω' _ _ => G ω ∧ G ω' :=
  ⟨{ω | G ω},univ,h,.of_forall fun _ => trivial,fun _ hω _ _ _ hω' _ _ _ _ _ => ⟨∅,∅,measure_empty,measure_empty,fun _ _ _ _ => ⟨hω,hω'⟩⟩⟩

end Quantifiers

section Blocks
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {K : Set ℂ} {W : Window} {b b' : Block Ω}

theorem Ok.calm (H : b.Ok y K W) (g : P1311.Good y.primary b.ω) {C : ChartCut b.e.1} (hC : Tendsto (fun j => finiteChartCut b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u) atTop (𝓝 C)) : Calm y b C := by
  obtain ⟨bound,hb⟩ := H.1.1.2.1
  have hr : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u := hb.mono fun j hj => hj.2
  exact ⟨g.scale,hC,hr,P1311.discrepancy_limit g hr,H.1.1.1.1,H.2.1⟩

/-- Rims, sides and places give equal common places. -/
theorem same_common
    (h1 : ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → ∀ k < 2, ∀ l < 2, ∀ σ o φ, b.Overlap y (i,true,k) (j,false,l) σ o φ → (Facing b.r.1.1 P k Q ↔ Facing b'.r.1.1 P' k Q'))
    (h3 : ∀ p i i' P P', b.Spot p i P → b'.Spot p i' P' → ∀ (o : Bool), ∀ k < 2, ∃ L, b.Reach y (i,o,k) L ∧ b'.Reach y (i',o,k) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,o,k) φ ψ = b'.rim y (i',o,k) φ ψ)
    (h4 : ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → ∀ k < 2, ∀ l < 2, ∀ σ o φ, (b.Common y (i,true,k) (j,false,l) σ o φ ↔ Facing b.r.1.1 P k Q ∧ b.Overlap y (i,true,k) (j,false,l) σ o φ))
    (h4' : ∀ p i P s j Q, b'.Spot p i P → b'.Spot s j Q → ∀ k < 2, ∀ l < 2, ∀ σ o φ, (b'.Common y (i,true,k) (j,false,l) σ o φ ↔ Facing b'.r.1.1 P k Q ∧ b'.Overlap y (i,true,k) (j,false,l) σ o φ)) :
    SameCommon y b b' := by
  intro p i i' P P' s j j' Q Q' a a' c c' k hk l hl σ o φ
  obtain ⟨L,r1,r2,r3⟩ := h3 p i i' P P' a a' true k hk
  obtain ⟨M,t1,t2,t3⟩ := h3 s j j' Q Q' c c' false l hl
  have key : b.Overlap y (i,true,k) (j,false,l) σ o φ ↔ b'.Overlap y (i',true,k) (j',false,l) σ o φ := by
    have low : ∀ (d d' : Block Ω) (x x' z z' : BoundaryPort), d.Reach y x L → d'.Reach y x' L → d.Reach y z M → d'.Reach y z' M → (∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → d.rim y x φ ψ = d'.rim y x' φ ψ) →
        (∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < M → d.rim y z φ ψ = d'.rim y z' φ ψ) → d.Overlap y x z σ o φ → d'.Overlap y x' z' σ o φ := by
      rintro d d' x x' z z' e1 e2 e3 e4 e5 e6 ⟨L',M',f1,f2,α,β,g1,g2,g3,g4,g5⟩
      obtain rfl := tendsto_nhds_unique f1 e1
      obtain rfl := tendsto_nhds_unique f2 e3
      refine ⟨_,_,e2,e4,α,β,g1,g2,g3,g4,?_⟩
      cases σ
      · simp only [Bool.false_eq_true, ite_false] at g5 ⊢
        obtain ⟨u1,u2,u3⟩ := g5
        refine ⟨u1,u2,fun α' β' v1 v2 v3 => ?_⟩
        rw [← e5 α' β' (g1.trans v1) v2 (v3.trans_lt g4), ← e6 (α'+o) (β'+o) (by linarith) (by linarith) (by linarith)]
        exact u3 α' β' v1 v2 v3
      · simp only [ite_true] at g5 ⊢
        obtain ⟨u1,u2,u3⟩ := g5
        refine ⟨u1,u2,fun α' β' v1 v2 v3 => ?_⟩
        rw [← e5 α' β' (g1.trans v1) v2 (v3.trans_lt g4), ← e6 (o-β') (o-α') (by linarith) (by linarith) (by linarith)]
        exact u3 α' β' v1 v2 v3
    exact ⟨low b b' _ _ _ _ r1 r2 t1 t2 r3 t3,low b' b _ _ _ _ r2 r1 t2 t1 (fun φ ψ x1 x2 x3 => (r3 φ ψ x1 x2 x3).symm) fun φ ψ x1 x2 x3 => (t3 φ ψ x1 x2 x3).symm⟩
  rw [h4 p i P s j Q a c k hk l hl σ o φ, h4' p i' P' s j' Q' a' c' k hk l hl σ o φ, ← key]
  exact and_congr_left fun h => h1 p i i' P P' s j j' Q Q' a a' c c' k hk l hl σ o φ h

theorem spots (H : b.Ok y K W) {p : ℕ} (hp : p < b.J.length) : ∃ P, b.Spot p (num b.J p) P ∧ Reads b.r.1.1 (mosaicRequests b.h) b.u (num b.J p) P := by
  have h := H.2.2.1
  have hq : p < b.π.length := h.length_eq ▸ hp
  refine ⟨b.π[p],⟨num_get hp,List.getElem?_eq_getElem hq⟩,?_⟩
  have := List.Forall₂.get h hp hq
  rw [num, List.getD_eq_getElem _ _ hp]
  exact this

end Blocks

/-- **`P1548.Gap19` from the eight pieces.** -/
theorem Gap19_plan (h1 : CriticalFK.P2153.Gap1) (h2 : CriticalFK.P2153.Gap2) (h3 : CriticalFK.P2153.Gap3) (h4 : CriticalFK.P2153.Gap4) (h5 : CriticalFK.P2153.Gap5) (h6 : CriticalFK.P2153.Gap6)
    (h7 : CriticalFK.P2153.Gap7) (h8 : CriticalFK.P2153.Gap8) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1548.Gap19 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hg : ∀ᵐ ω ∂y.primary.law, P1311.Good y.primary ω :=
    P1311.good_ae hp ((P872.mesh_of_marked hp).mono fun ω h => h.2.2.2.2) ((P1341.tame_ae hT hF hp).mono fun ω h => h.base.free)
  have H := both_and (both_and (both_and (h1 Ω y hy q hq K U W hK hKW hWU) (h2 Ω y hy q hq K U W hK hKW hWU)) (both_and (h3 Ω y hy q hq K U W hK hKW hWU) (both_of_pairs (h4 Ω y hy q hq K W hK hKW))))
    (both_and (both_and (h5 Ω y hy q hq K U W hK hKW hWU) (h6 Ω y hy q hq K U W hK hKW hWU)) (both_and (both_and (h7 Ω y hy q hq K U W hK hKW hWU) (h8 Ω y hy q hq K U W hK hKW hWU)) (both_of_ae hg)))
  refine both_mono H ?_
  rintro ω r u ω' r' u' ⟨⟨⟨k1,k2⟩,k3,k4,k4'⟩,⟨k5,k6⟩,⟨k7,k8⟩,g,g'⟩ e e' J J' π π' ⟨d1,d2,d3⟩ ⟨d1',d2',d3'⟩ a1 a2 a3 a4 a5 ⟨a6,⟨C,hC,a7⟩,a8⟩ b1 b2 b3 b4 ⟨b6,⟨C',hC',b7⟩,b8⟩ hS
  dsimp only at a6 a7 a8 b6 b7 b8
  have ok : Block.Ok y K W ⟨ω,r,u,e,J,π⟩ := ⟨a1,a2,a3,a4,C,hC⟩
  have ok' : Block.Ok y K W ⟨ω',r',u',e',J',π'⟩ := ⟨b1,b2,b3,b4,C',hC'⟩
  have k1 := k1 e e' J J' π π' ok a5 ok' hS
  have hc := same_common k1.2 (k3 e e' J J' π π' ok a5 ok' hS) (k4 e J π ok) (k4' e' J' π' ok')
  have k5 := k5 e e' J J' π π' ok a5 ok' hS hc
  have k6 := k6 e e' J J' π π' ok a5 ok' hS hc
  have len : J.length = J'.length := a3.length_eq.trans (hS.length_eq.trans b3.length_eq.symm)
  have E : Pals y ⟨ω,r,u,e,J,π⟩ ⟨ω',r',u',e',J',π'⟩ := by
    refine ⟨len,fun p hp => ?_,fun p hp => ?_,fun p hp => ?_,fun p hp s hs => ?_⟩
    · obtain ⟨P,s1,s2⟩ := spots ok hp
      obtain ⟨P',s1',s2'⟩ := spots ok' (len ▸ hp : p < J'.length)
      refine kind_of (W := points W) s2 s2' ?_
      obtain ⟨l1,e1⟩ := List.getElem?_eq_some_iff.1 s1.2
      obtain ⟨l2,e2⟩ := List.getElem?_eq_some_iff.1 s1'.2
      have := List.Forall₂.get hS l1 l2
      dsimp only at e1 e2
      rw [← e1, ← e2]; exact this
    · obtain ⟨P,s1,-⟩ := spots ok hp
      obtain ⟨P',s1',-⟩ := spots ok' (len ▸ hp : p < J'.length)
      exact k1.1 _ _ _ _ _ s1 s1'
    · obtain ⟨P,s1,-⟩ := spots ok hp
      obtain ⟨P',s1',-⟩ := spots ok' (len ▸ hp : p < J'.length)
      exact k2 e e' J J' π π' ok a5 ok' hS _ _ _ _ _ s1 s1'
    · obtain ⟨P,s1,-⟩ := spots ok hp
      obtain ⟨P',s1',-⟩ := spots ok' (len ▸ hp : p < J'.length)
      obtain ⟨Q,t1,-⟩ := spots ok hs
      obtain ⟨Q',t1',-⟩ := spots ok' (len ▸ hs : s < J'.length)
      cases hi : (Block.isChunk ⟨ω,r,u,e,J,π⟩ (num J p)) with
      | false => exact k5 _ _ _ _ _ _ _ _ _ _ s1 s1' t1 t1' hi
      | true => exact k6 _ _ _ _ _ _ _ _ _ _ s1 s1' t1 t1' hi
  have c := Ok.calm ok g hC
  have c' := Ok.calm ok' g' hC'
  refine Prod.ext (a6.trans ((code_eq E c c').trans b6.symm)) (Prod.ext (a7.trans (Eq.trans ?_ b7.symm)) (a8.trans ((k8 e e' J J' π π' ok a5 ok' hS).trans b8.symm)))
  exact Prod.ext (parameter_eq E c c') (k7 e e' J J' π π' ok a5 ok' hS C C' hC hC')

end CriticalFK.P2153
