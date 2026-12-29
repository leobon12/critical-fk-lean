import CriticalFK.P2069Assembly

/-! PLAN for `P1995.Gap4` (the chart of y settles): eight pieces which do not use each other, and the assembly. Words: `P2069Defs`.
Order of the argument: the cuts of y have the order of those of x (1), so have mothers and sides (2), hence the chart of y is admissible (3); arcs between marked places have rigid lengths (4) and marked places have the
same order (5); so the ports agree (6), and the transports out of sweeps (7) and out of slices of rings (8). Assembly (`settled_of`): the code of y is stable by `P964.Gap3_of`, `P965.Gap4_of`, and is compared with the one of x at a late stage.
NOTE: Gap5, and only this one, needs the repaired `SameRoot` of P2067, if the central ring is ONE slice; Gap6 to Gap8 have `Order` as a premise. All are typed over `P1995.OnLinks`, so Gap5 gets the new text
when `P1995Rel` is repaired in place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2069
open I01 P1995

/-- ORDER OF THE CUTS (limit). All named callers and jumps of y exist, and the cuts of every clock and ring and the births of the callers have the order of x. Idea: at the exact cut the pieces, the disks of the jumps and the callers are the
same sets (`Exact`). In x a sweep and a slice are not empty, so two different cuts of one clock have different limit times, and the pieces between them have inner points; `SameRoute` (`trunk`, `rest`, `kids`) gives the times of y
through the increasing map θ, so their order. Cuts which are equal in x are the same mark or the two steps at one jump (`SameTime`), and stay equal. A cutoff ≤ 0 in h' would give an empty or one-point set. The other cuts are strict in the limit, so they stay
under small moves of the seeds (V); typical times are no jumps (N). Rings: the first and last slices are named by `start` and `stop`; for the others the cyclic order of sets; a mark time is not 0 or 1. Files: P1514Defs (`Lab`, `Sit`), P1514Limit, P1800Order,
P1866Read, P1866Ends, P1991Order, P1995Read, P1160Quiet. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap1 : Prop := Near Any Clock

/-- MOTHERS, SIDES, FRESHNESS (limit). `TwinWalk` for the late stages. Order of operations and slices are clauses of `SameClock`. New: the side of a jump is the side k of `BornAt`, which `SameRoute.kids` keeps; the disk of a jump is
the disk of a named caller in x iff it is in y: `Exact.jumps` and `Exact.callers` give equal sets, and two late disks with the same limit with inner points are the same disk; a caller is fresh iff its source is not 0, which `SameRoute.nodes` keeps. Files: P866Defs, P1800Births, P1800Side,
P1311Birth, P1866Read, P1995Read (`near_pos`). Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap2 : Prop := Near Clock Walk

/-- THE CHART OF y IS ADMISSIBLE. Idea: a finite lemma for two lists of the same form: `P1514.admissible_of` is its text for one list and one m. Every clause of `finiteMosaicAdmissible` reads equality and order of cuts, births and mothers only, which are in `SameClock`
and `TwinWalk`; marks have shape and lie in their bands by `Exact` (bands are open: V). Covering: every step before a terminal lies in a sweep or is a designated jump, every ring is covered since its slices are linked, as in `P1514Cover`, `P1983Cover`. Different names give
different disks by `SameForm.names`. The late stages satisfy `P1514.Sit`: for x by `P1514.sit_ev` and `P1800.typ_ae`; for y prove the clauses `flag`, `ring`, `blue` from the limits, since `typ_ae` asks for the conclusion; `P1514.typical_ae`, `P1160.quiet_ae` do not.
Files: P1514*, P1983Lay, P1983Cover, P1311*. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap3 : Prop := Near (Clock ⊗ Walk) Adm

/-- LENGTHS OF ARCS ARE RIGID. If the lengths of two arcs between marked places differ by a bounded number in x or in y, they differ by the same constant in both. Idea: for each surface alone the class of marked readings is closed under differences and passes through bridges,
and each reading is eventually constant or of the order of the scale (`P1645Final`, `P1645Tame`, `P965.LevelsSharp`). A constant one comes from an identity: the two arcs are the same up to finitely many slots. Then they are the same sets in the limit, in x and in y (`Exact`,
`SameRoute`), so the reading of y is of smaller order than the scale, hence constant; the constants are found by the same induction over `Reads` (attained at the same jump: 0; the shifts by 1 at a fall, a birth and an active slot are in the formulas). `Bridged` is needed: outer and inner numbers of one
ring have no sharp difference. A loose target alone: `P1647`, `P1800Side`. Files: P1645*, P965Defs, P1646, P1893Model. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap4 : Prop := Near (Clock ⊗ Walk ⊗ Adm) Rigid

/-- MARKED PLACES HAVE THE SAME ORDER. At one caller and at one cut two marked places lie in the same order in x and y. Idea: a place is a point of the loop of the caller, or of the part of it which is left at this cut; the loop, its direction and the point from which one counts (root or target) are the same in both
(`SameRoute.nodes`: offsets; `trunk`: source and target are its ends; the central ring: `SameRoot`, for nice explorations). Points which differ have the same order in the limit, so at late stages; points which agree have a constant difference, which is the same by `Rigid` (take q₃ = q₄). Induct over `Reads`.
Trap: heights read at different cuts may not be compared. Start only when the repair of `SameRoot` is installed. Files: P1888Rim (`rim_path`), P1887, P1311Coords (`ring_limit`, `chunk_limit`), P1860, P1645Places. Named steps: those of `P1860.CutInputs`. -/
def Gap5 : Prop := Near (Clock ⊗ Walk ⊗ Adm ⊗ Rigid) Order

/-- THE PORTS AGREE. Idea: a signature depends only on the place of each end in each interface (`P965.signature_congr`). Every interface is an interval of one side at a cut, or an arc of a rim, between two marked places (`P1649`, `P1989Shapes`, `P1989Rings`, `P1989Whole`); a label passes from caller to
caller as in `P1649Own`, `P1989Up`; by `Order` it lies in the interface of x iff in that of y, in the same order with the other ends; ends beside a marked place by `Rigid`. The proofs of P1649, P1989 give each fact for one sequence; run them for x and for y with their own lists and compare the
answers. Disks which are kept whole: `P1989Whole`. Files: P965Signature, P965Moves, P1646, P1649*, P1989*. No limit theorem is needed beyond those files. -/
def Gap6 : Prop := Near (Clock ⊗ Walk ⊗ Adm ⊗ Rigid ⊗ Order) Ports

/-- TRANSPORTS OUT OF SWEEPS. Same orientation and number of branches. Idea: the labels which a sweep creates and a consumer still has are finitely many arcs between marked places (`P1647Arcs`, `P1647Chain`), the same arcs in x and y by `Order`. On an arc the difference (natural direction) or the sum of the two indices is
constant, so a branch is a value of this constant; two arcs give the same branch iff their offsets are equal, which `Rigid` decides alike in x and y; an arc is empty, of the same bounded length, or long, and a long arc fixes the orientation. Signs and order of the values are not asked.
A consumer which is kept whole: `P1981Cut`, `P1981Whole`. Files: P1647*, P1981*, P965Moves, P799. -/
def Gap7 : Prop := Near (Clock ⊗ Walk ⊗ Adm ⊗ Rigid ⊗ Order) (Carry MosaicRequest.isSweep)

/-- TRANSPORTS OUT OF SLICES. The same for slices of the central ring and of designated rings. Idea: by `P965.CentralPlaces`, `FacePlaces` (proved: `P1646.Gap5_of`) the created labels are arcs of the rims of the two roots, of the disk inside, or new slots of the side just after the jump, with ends at the places `blue`, `red`,
`inside`, `slice`; then as for sweeps. New cases: the arc through the root of a rim, rims which are read backwards, a birth which is kept whole and read from its own root (`P1648`, `P1981Source`, `P1981Outer`). Files: P1646, P1648*, P1981*. -/
def Gap8 : Prop := Near (Clock ⊗ Walk ⊗ Adm ⊗ Rigid ⊗ Order) (Carry MosaicRequest.isChunk)

/-- **THE PLAN.** -/
theorem Gap4_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P2069.Gap1) (h2 : CriticalFK.P2069.Gap2) (h3 : CriticalFK.P2069.Gap3) (h4 : CriticalFK.P2069.Gap4)
    (h5 : CriticalFK.P2069.Gap5) (h6 : CriticalFK.P2069.Gap6) (h7 : CriticalFK.P2069.Gap7) (h8 : CriticalFK.P2069.Gap8) : CriticalFK.P1995.Gap4 := by
  have a2 : Near Any (Clock ⊗ Walk) := Near.and h1 h2 fun _ _ _ h => h
  have a3 := Near.and a2 h3 fun _ _ _ h => h
  have a4 := Near.and a3 h4 fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩
  have a5 := Near.and a4 h5 fun _ _ _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  have key : ∀ X Y, Any X Y → ((((Clock ⊗ Walk) ⊗ Adm) ⊗ Rigid) ⊗ Order) X Y → (Clock ⊗ Walk ⊗ Adm ⊗ Rigid ⊗ Order) X Y := fun _ _ _ h => ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
  have a6 := Near.and a5 h6 key
  have a7 := Near.and a6 h7 fun X Y u h => key X Y u h.1
  have a8 := Near.and a7 h8 fun X Y u h => key X Y u h.1.1
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N,m1,n1,b1⟩ := a8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N',s2,m2,n2⟩ := exists_measurable_superset_of_null (ae_iff.1 (typical_ae hT hF hy.1))
  refine ⟨N ∪ N',m1.union m2,measure_union_null n1 n2,?_⟩
  filter_upwards [b1] with r c1
  filter_upwards [c1] with u d1 hu hB h' l' w₀ hE
  obtain ⟨V,hV,d⟩ := d1 hu hB h' l' w₀ hE
  refine ⟨V,hV,fun w hw hN => ?_⟩
  obtain ⟨bound,hb⟩ := (hg _ hu).1.2.1
  have ty : Typical y (mixed e r.2.1 l' w₀ w) := by
    by_contra h
    exact hN (.inr (s2 h))
  obtain ⟨⟨⟨⟨⟨⟨⟨-,q2⟩,q3⟩,-⟩,-⟩,q6⟩,q7⟩,q8⟩ := d w hw (fun h => hN (.inl h)) trivial
  exact settled_of hb ty hE.form q2 q3 q6 q7 q8

/-- The same for the repaired text. -/
theorem new_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P2069.Gap1) (h2 : CriticalFK.P2069.Gap2) (h3 : CriticalFK.P2069.Gap3) (h4 : CriticalFK.P2069.Gap4)
    (h5 : CriticalFK.P2069.Gap5) (h6 : CriticalFK.P2069.Gap6) (h7 : CriticalFK.P2069.Gap7) (h8 : CriticalFK.P2069.Gap8) : CriticalFK.P2069.Gap4New :=
  new_of_old (Gap4_plan hT hF h1 h2 h3 h4 h5 h6 h7 h8)

#print axioms Gap4_plan
end CriticalFK.P2069
