import CriticalFK.P2178Ports

/-! PLAN of P2178 for `P2153.Gap3` (rims of one piece). **Idea**: the place of a slot of a rim is named by the callers which swallow it, one inside the other (`P2178Defs`: `Eaten`, `Falls`, `Deep`, `Loc`); a new slot lies on the ring of a positive child and is named
from the inner side of this ring (`Rises`, `Fresh`). The names read sides, births, signs, sources and cells of the input only, so partners have the same names.
Proved: everything about two inputs (`P2178Twin`, `P2178Ports`), lengths of arcs (`P2177.slice_same`, `central_same`), and that a side is the closure of its named places (`P2178Window`, `P2178Sample`). Open: seven statements about ONE surface. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid Inside)
open P2148 (Link tt Fine)

/-- Slots go into children. The slot at depth c on a side of the caller a at the time s is, from some size on, a slot of the negative child which swallows it in the input, at the depth which the input says; its edge lies in the closed disk of the child. And the slots of the whole
rim, counted from the root, are those of the two sides at time 0 (clause `turn`). g is the direction of counting: expected g 0 _ = true (left bridge: the slots just after the active one are the first slots of the child), g 1 _ = false for negative children.
Idea: one deterministic step. `IsPeelEvent`, `EmbeddedBridge`, `S08.applySlot`: a left bridge with j slots takes the depths 1 to j of the left side, the child begins at the pinch (`detachedCaller`: `sourceIndex` 0, or a fresh source); `frameAt` cuts the rim of the child at its
source and target. Slots which stay keep their distance to the far end of the side, so the depth just before the jump is c plus the change of the side, as long as the side does not go below; tools `P1649`, `P1997Lists`, `P2070Atoms`, `P965`. Limits: the steps of a birth
(`P2078.kid_of`, `P2137.jump_of_born`), sides before and after a jump and the minimum over the steps between (`P1772`, `P1374.At`, `P966`). Edge in the cell: `P1848.edge_stays` (`P1848Lists`), `P1374.kid_cell`. Depth c is strictly inside of the jump, so errors of O(1) slots do no harm. -/
def Gap1 : Prop := ∃ g : Rule, OnSamples fun y ω => Steps g y ω

/-- Close slots have close edges. For every caller a and every sequence of steps with a limit time before the end of its life: if the numbers of two slots of one side differ by at most δ times the scale, their edges have distance less than ε, for all large sizes. The same on the whole rim.
Idea: by compactness take two sequences of slots whose depths over the scale have the same limit c. Slots between them are swallowed (old ones) or were created (new ones) at steps whose times have, as the depths tend to c, at most two limits: the passage times of the level c from both
sides; between them the route makes an excursion and comes back to the same slot. (Do NOT add up over a fine grid of times: the number of its windows grows.) Near each of the two times the small children lie near the trunk (`P1847.window_near`, `survivor_near`, `P2078.upper`; `P1860.trunk_end` near
the target); slots which are neighbours in the rim share a vertex and flags are small (`SpatialComparison`), and this joins the two groups. A slot of a large child: the same statement for this child; only finitely many callers have a cell of size ε (`P1824.Mesh`), so the induction over the finite tree
of large callers ends. Outer sides of large rings: `P1867.RingRun.mesh`. No depth is generic here, so depths at which a chain of names ends are covered too. This is the hardest gap. -/
def Gap2 : Prop := OnSamples fun y ω => Smooth y ω

/-- Names are dense. For almost every input and every rule of counting: in every interval of depths, on every side at every time before the end of life, there is a depth with an endless chain; the same for new slots of every window [s,t), and for the whole rim. It speaks of the input only.
Idea: almost every level is passed by a jump, strictly on both sides. For one path and a start at a rational time: a stable process of index 1 does not creep, so almost every level is crossed at its first passage by a jump which goes strictly over it (`S48.TreeExists`, `P661`, `P1772.CleanCorner`,
`FullRecovery`: the path is the limit of the sums of its jumps, so the levels which are not strictly inside of a jump have measure 0). Arbitrary s: right continuity, take a rational time just after s. New slots: the same from t backwards (last passage). Jumps are births (`P2066.Facts.jump_of`,
`born_of`), upwards for positive, downwards for negative children, and both sides end at 0. Chains: the map from the depth of a to the depth of the child is affine on each of countably many intervals, so null sets go back to null sets; intersect over all lengths. -/
def Gap3 : Prop := ∀ g g' : Rule, OnSamples fun y ω => Plenty g g' (surfaceInput y ω)

/-- Two sides of a ring. A new slot of a at the end of [s,t) at depth c is an outer base of the ring of the positive child i which was born last below this level; it lies near the slot of the inner side of the same ring at the same fraction of its length. g' is the direction: expected g' 0 _ = false, g' 1 _ = true.
Idea: finite step: `EmbeddedFace`, the outer bases in the order of `runWord` are the new slots next to the tip (`P1981`, `P1989`, `P1647Jump`, `P965.jumpAt`), they keep their distance to the far end of the side; the inner bases are the rim of the child from its root on (`P1867.Seen.face_run`,
`RingPanel.baseIndex`). Number of inner bases below an outer base: `SliceBalance` (`P872.mesh_of_marked`, `P1867.Seen.slice`), so equal fractions in the limit. Bases with near numbers lie in a short slice, which is small: `P1867.RingRun.mesh`. Then `frameAt` of the child as in Gap1, clause `turn`
(prove this again here for fresh callers; it is short). Sides between birth and t as in Gap1. -/
def Gap4 : Prop := ∃ g' : Rule, OnSamples fun y ω => Opposite g' y ω

/-- Interfaces of a passage. The consumed interface number k is the upper part of the side k at the begin, down to the depth side minus running minimum; the created one is the same at the end. The begin is just after a jump, the end just before one.
Idea: `freshSides`, `MosaicPiece.inputs`, `outputs` for a sweep: numbers are distances from the tip in the whole side list, the filter keeps the slots which do not occur in the other rim. A side is a stack (`P1649`, `P1997Lists`), so exactly the slots above the minimum are new or lost; only the active slot may be
an exception, hence number 0 is left out. Names, steps and stops: `P2177Cuts.sweep_out`, `P2177.start_at`, `P2177.stop_from`, `stop_to`, `P2135.sweep_shape`, `P2137.follows_name` (mosaic address to tree address). Minimum over the steps of the window: convergence of the path without a jump at the ends
(`P1819.axes_limit`, `P966`, `P1772`). `L ≤ sideOf nd k s` because sides are not negative. -/
def Gap5 : Prop := OnBlocks fun y b => Sweeps y b

/-- Interfaces of terminals, and pieces without interfaces. A terminal reads both sides at its stop, from the tip; for a fresh disk of which nothing was explored it reads the whole rim from the root. A terminal and a jump create nothing; a jump and a slice consume at most a bounded number of slots; the central ring consumes nothing.
Idea: `MosaicPiece.inputs`, `outputs`. Terminal: `P2177Cuts.terminal_out`, `P2135.terminal_shape`, `P2177.stop_from`; the target is one more slot at the end of the left list, below L it does not occur. Fresh or not: `p.last = 0` only for `.start`, or from some size on never (a mark is at a time > 0); source 0 exactly for callers
which continue a list (`P964.fresh_fin`, `P1997Terminal`). Length of the whole rim: `P1860.perim_limit`. Bridge, chunk: slots of the rim before the jump which are neither in the survivor nor in the child: only the active one and, for a bridge, its partner (`P965`, `P1345Consume`, `P1312Jump`, `P1684Cons`). -/
def Gap6 : Prop := OnBlocks fun y b => Lasts y b

/-- Interfaces of slices. Outer and inner side of a slice between the fractions e and f have the length perimeter times (f - e), and the part between two lengths is the arc of the ring between the corresponding fractions. h tells from the signs of the child whether the word of the ring runs with the fractions or against them;
expected: h q = !q.2 (left faces, `P1867.leftBit`; `facePanel` has j for left and runs.length - 1 - j for right). The central ring runs with them.
Idea: `RingPanel.interface` numbers the bases of one side in the order of the word. A part of it is, up to o(scale) bases at its ends, one side of the slice of the panel between two numbers of outer bases; for the inner side by `SliceBalance` (`P1867.Seen.slice`). The slice has the arc as limit: `P2137.run_set`, `slice_set`,
`chunk_arcs`, `central_arcs`, `P2148.arc_eq`. The edges of the bases lie in the slice, and near every point of it there is one: `P1867.RingRun.mesh`, `RingRun.arc`; or show `P1823.FollowsArc` for the edges and use `P2137.ring_set`. Outer bases which are not in the rim after the jump: at most the root base
(`EmbeddedFace`: E + 2 = z + runs). Lengths: `P2177Slices.chunk_out`, `central_out`. Fractions: `P2177.cut_pos`. -/
def Gap7 : Prop := ∃ h : Bool × Bool → Bool, OnBlocks fun y b => Arcs h y b

/-! ### Assembly -/

section Pairs
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω} {W : Window} {V V' : S12.Address → K13.Visit} {g g' : Rule} {h : Bool × Bool → Bool} {n i i' : ℕ}

theorem perim_eq {v : SurfaceInput} {a : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v a = some p) : P594.perimOf (v.1 a) = perimOf p := by
  rw [P2036.nodeAt_inr hp]; rfl

/-- **One piece and its partner.** -/
theorem alike_of (S : Sound g g' y b.ω) (S' : Sound g g' y b'.ω) (e : surfaceInput y b.ω = b.r.1.1) (e' : surfaceInput y b'.ω = b'.r.1.1) (L : Link W (tt b.r) (tt b'.r) V V')
    (s : Sweeps y b) (s' : Sweeps y b') (l : Lasts y b) (l' : Lasts y b') (c : Arcs h y b) (c' : Arcs h y b') {P P' : P1548.Part} (h1 : b.Spot n i P) (h1' : b'.Spot n i' P')
    (hP : SamePart (points W) b.r b'.r P P') (hin : body b.r P ⊆ pt '' points W) (hp : Proper b.r.1.1 P) (hp' : Proper b'.r.1.1 P') : Alike y b b' i i' := by
  have F := L.one.tree
  have F' := L.two.tree
  cases P <;> cases P' <;> try exact hP.elim
  · refine sweep_pair S S' e e' s s' h1 h1' hP hin fun t p k1 k2 => ?_
    obtain ⟨_, t', p', m1, -, m2, -, m3⟩ := hp
    cases Option.some.inj (m1.symm.trans k2)
    exact P2148.at_only F m2 k1 ▸ m3
  · refine rest_pair S S' e e' l l' h1 h1' hP (fun t p k1 k2 => ?_) fun p k => ?_
    · obtain ⟨t', p', m1, m2, m3, m4⟩ := hp
      cases Option.some.inj (m1.symm.trans k2)
      exact ⟨P2148.at_only F m2 k1 ▸ m3, m4⟩
    · obtain ⟨-, p', m1, -, -, m4⟩ := hp'
      cases Option.some.inj (m1.symm.trans k)
      exact m4
  · intro o k hk
    have q := l n i _ h1
    have q' := l' n i' _ h1'
    cases o
    · exact quiet_pair hk q.1 q'.1
    · exact quiet_pair hk q.2 q'.2
  · intro o k hk
    cases o
    · exact quiet_pair hk (l n i _ h1) (l' n i' _ h1')
    obtain ⟨⟨_, _, p, -, m1, m2⟩, o1, o2, o3⟩ := hp
    obtain ⟨⟨_, _, p', -, m1', m2'⟩, o1', o2', o3'⟩ := hp'
    have hL := P2177.slice_same L hP hin ⟨p, m1, m2⟩ (P2148.cut_mem o1).1 o3.le (P2148.cut_mem o2).2 (P2148.cut_mem o1').1 o3'.le (P2148.cut_mem o2').2
    rw [perim_eq m1, perim_eq m1'] at hL
    have hs := hP.2.1
    rw [m1, m1'] at hs
    exact arc_pair c c' h1 h1' (.inl ⟨_, _, rfl, rfl⟩) (.inl ⟨_, _, rfl, rfl⟩) m1 m1' ⟨fun k => absurd k (kid_ne _ _), fun k => absurd k (kid_ne _ _)⟩ (fun _ => Option.some.inj hs) hP.2.2.2 hL o3 o3' hk
  · intro o k hk
    cases o
    · exact quiet_pair hk (l n i _ h1) (l' n i' _ h1')
    obtain ⟨o1, o2, o3⟩ := hp
    obtain ⟨o1', o2', o3'⟩ := hp'
    obtain ⟨p, m1, -⟩ := F.live []
    obtain ⟨p', m1', -⟩ := F'.live []
    have hL := P2177.central_same L hP hin (P2148.cut_mem o1).1 o3.le (P2148.cut_mem o2).2 (P2148.cut_mem o1').1 o3'.le (P2148.cut_mem o2').2
    rw [perim_eq m1, perim_eq m1'] at hL
    exact arc_pair c c' h1 h1' (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) m1 m1' Iff.rfl (fun k => absurd rfl k) hP hL o3 o3' hk

end Pairs

theorem both_true {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {q : Kernel I01.SurfaceInput K13.Data} {U W : Window} {A : Ω → Prop} {B : Full → Prop} (hA : ∀ᵐ ω ∂y.primary.law, A ω) (hB : ∀ᵐ r ∂K13.jointInput y q, B r) :
    Both y q U W fun ω r _ ω' r' _ => A ω ∧ A ω' ∧ B r ∧ B r' ∧ surfaceInput y ω = r.1.1 ∧ surfaceInput y ω' = r'.1.1 ∧ Twins U W r r' :=
  ⟨{ω | A ω}, {r | B r}, hA, hB, fun _ a _ b _ a' _ b' e e' t => ⟨∅, ∅, measure_empty, measure_empty, fun _ _ _ _ => ⟨a, a', b, b', e, e', t⟩⟩⟩

/-- **`P2153.Gap3` from the seven pieces.** The other hypotheses are the named steps of `P2177.Gap2_of` and `P2148.Gap14_of`. -/
theorem Gap3_plan (g1 : CriticalFK.P2178.Gap1) (g2 : CriticalFK.P2178.Gap2) (g3 : CriticalFK.P2178.Gap3) (g4 : CriticalFK.P2178.Gap4) (g5 : CriticalFK.P2178.Gap5) (g6 : CriticalFK.P2178.Gap6) (g7 : CriticalFK.P2178.Gap7)
    (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2153.Gap3 := by
  obtain ⟨g, g1⟩ := g1
  obtain ⟨g', g4⟩ := g4
  obtain ⟨h, g7⟩ := g7
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have hA : ∀ᵐ ω ∂y.primary.law, Sound g g' y ω := by
    filter_upwards [P2078.fit h1 h3 hy, g1 Ω y hy, g2 Ω y hy, g3 g g' Ω y hy, g4 Ω y hy] with ω a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5⟩
  have hB := P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq
  have H := both_and (both_true (U := U) (W := W) hA hB) (both_and (both_of_pairs (g5 Ω y hy q hq K W hK hKW)) (both_and (both_of_pairs (g6 Ω y hy q hq K W hK hKW)) (both_of_pairs (g7 Ω y hy q hq K W hK hKW))))
  refine both_mono H ?_
  rintro ω r u ω' r' u' ⟨⟨S, S', ⟨V, hV⟩, ⟨V', hV'⟩, e, e', tw⟩, ⟨k5, k5'⟩, ⟨k6, k6'⟩, k7, k7'⟩ c c' J J' π π' ok hin ok' hS p i i' P P' s1 s1'
  have f := ok.2.2.2.1
  have f' := ok'.2.2.2.1
  have hP : SamePart (points W) r r' P P' := by
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 s1.2
    obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 s1'.2
    exact List.Forall₂.get hS l1 l2
  have m := List.mem_of_getElem? s1.2
  have m' := List.mem_of_getElem? s1'.2
  exact alike_of (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) S S' e e' (P2148.link_of hWU hV hV' tw) (k5 c J π ok) (k5' c' J' π' ok') (k6 c J π ok) (k6' c' J' π' ok') (k7 c J π ok) (k7' c' J' π' ok') s1 s1' hP
    (hin P m) (f.proper P m) (f'.proper P' m')

end CriticalFK.P2178
#print axioms CriticalFK.P2178.Gap3_plan
