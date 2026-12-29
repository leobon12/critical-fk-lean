import CriticalFK.P2179Back
import CriticalFK.P2179Fore
import CriticalFK.P2179Ports
import CriticalFK.P2218

/-! PLAN of P2179 for `P2153.Gap4` (same slots = same place on the same side; one surface). **Idea**: name a slot by the ring on which it lies, the side of this ring and its number there (`P2179Defs`: `Ring`, `Sides`, `Follows`, `Runs`). Then both ways of reading are compared with the ring, never with each other.
Proved: everything about limits (`P2179Rim`), from common rims to common labels (`P2179Back`), from common labels to common rims and to the open side (`P2179Fore`), what is consumed (`P2179Ports`), and the assembly at the end of this file. Open: six statements about ONE surface;
none of them compares two interfaces, except `Gap6`, which is about finite lists. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153

/-- Passages create slots of rings. In every interval of depths of what a passage of the caller a creates there is a smaller one where the interface runs along the OUTER side of the ring of one positive child i of a, born in the passage; this side is open to `roof a` (which is `Under` for a passage).
Idea: `P2221.Gap5_of` gives the interface (`Shown`, the slots `SlotAt a H k` at the last step H, L' = E - infimum). Almost every level below E is passed for the last time by a strict jump upwards: `P2186.last_below`, `P2219.rises`, `P2219.ready_ae`; so the depth c has a birth σ (`P2178.Rises`), and the same child serves all depths
near c. A slot at the height h = E - c keeps its height from the step I + 1 after the birth until H, because all lengths between are larger (`P2217.stays`, `P2217.kept_from`, `P2217.label_at`, `label_back`); so its number on the ring is n + length(I+1) - length(H), exactly: rev = false, κ = side(σ) - E (`P2220.end_len`, `P1644.lim_after`).
The ring has runs.length - 2 new slots (`P2220.face_len`), so 0 < x < size. `OuterAt` speaks of ANY step whose child is `kid a i`: `P2078.kid_of` gives the step; it is unique, since different steps have different disks. Uniformity on a closed interval: take a bad sequence of slots, a subsequence has a limit depth. -/
def Gap1 : Prop := OnBlocks fun y b => ∀ p i a e f, b.Spot p i (.sweep a e f) → ∀ k < 2, Runs y b (i,true,k) (roof b.r.1.1 a)

/-- Slices create slots of their ring. The outer interface of a slice of the ring over c runs along the outer side, the inner one along the inner side; the blue and red interface of a slice of the central ring run along the rims of [] and [0]. `Under` is this side. One ring, and the same κ for all depths.
Idea: `RingPanel.interface` numbers the bases of one side in the order of the ring word: `P2223Count.outer_at`, `inner_at`, `outer_length`, `inner_length'`, `P1646.face_ring`. Outer side: base number and number from the tip differ by at most one (`P2220.ring_slot`; left rings run with the word, right rings against it: rev);
the filter `∈ w.disk.boundary` drops at most the root base. Inner side: the bases are the rim of the child from its root on (`P1867.Seen.face_run`, `P1480.slot_over`, `P1981Source`), so κ is the number of inner bases before the slice, over the scale (`P872.mesh_of_marked`, `P1867.Seen.slice`). Central ring: `P2223Central`, `P1981Source`.
Lengths and fractions: `P2177Slices.chunk_out`, `central_out`, `P2177.cut_pos`. The step of the ring is the birth of the child: `P2078.kid_of`, `P2137.follows_name`. No limit set occurs. -/
def Gap2 : Prop := OnBlocks fun y b => ∀ p i P c e f, b.Spot p i P → ArcOf P c e f → ∀ k < 2, Runs y b (i,true,k) (Under b.r.1.1 P k)

/-- Where the consumed slots come from. In every interval of depths of what a piece on the caller c consumes there is a smaller one where the interface runs along one side of one ring, and this side is open to `roof c`: the outer side of the ring of a positive child of a caller a between `roof c` and c, or the inner side of the ring of `roof c` (the blue or
red rim of the central ring if the roof is [] or [0]).
Idea: induction on the address of c, backwards in time. (1) `P2221.Gap5_of`, `P2222.Gap6_of`: the interface consists of slots `SlotAt c F k`, or `RimAt c` for a fresh disk; jumps have length 0, nothing to prove. (2) A slot on a side at a time s: at almost every depth it is either new since time 0, then it lies on the ring of a positive child
(as in `Gap1`; `P2186.last_below`), or it was there at time 0, then it is a slot of the whole rim (`P2217.turn_of`, `P2178.OnSide`). (3) A slot of the whole rim of c: if c = [], [0] or c is positive, this is the claim (`Ring` is `RimAt`). If c is a negative child of a, the rim of c is a segment of one side of a just before the birth
(`P1647.child_rel`, `P2217.eat_of` read backwards), and `roof c = roof a`; go on with a. Each step maps depths by a translation or a reflection, so intervals go to intervals and null sets to null sets (`P2219.kids_ae`). `full`: follow the slot of the ring forwards, as in `P2217.eat_of`. -/
def Gap3 : Prop := OnBlocks fun y b => ∀ s j Q c, b.Spot s j Q → Q.home = some c → ∀ l < 2, Runs y b (j,false,l) (roof b.r.1.1 c)

/-- Labels of rings. From some size on every number on a side of a ring has one label, and no label occurs on both sides of one ring. Finite incidence; limits only say which children are positive.
Idea: inner sides: `RimAt` is an entry of a list, so `one` is clear; outer sides: `SlotAt` is a function of the step, and the step is unique, because two steps of one caller cut off disks without common darts (`P2220Ring`, `P1984Birth`, `P1689.off_rings`, `P1686Off`) while `detachedCaller` keeps the disk (`P505.detachedCaller_disk`).
`kid` is injective. `two`: outer slots are in the rim of the disk after the step (`P1312.mem_boundary`), inner ones in the rim of the child, and these two disks have no side in common (`P1172.event_face`, `P1647.face_child_new`, `FacePanelIdentification`); central ring: the two disks of `embeddedCut` (`P1981Source`, `P1984Names`).
The case d = g = kid a i against d = roof a, and [] against [0]. `sideNumber` tells sides apart as in `P656.boundary_mem`. -/
def Gap4 : Prop := P2178.OnSamples fun y ω => Labels y ω

/-- Rings do not touch, and one ring is a simple loop. The limit of the part of a side of a ring between two numbers is the arc of the loop between the corresponding fractions; an arc of positive length lies in an arc only if the loops are the same, and then the fractions are in the right order.
Idea: first `ringRim g d u w` = `ringPath` of the caller g on an interval of fractions. Inner side: the edges of the rim of a positive child follow its loop by length (`P2137.ring_set`, `P1823.FollowsArc`, `P2104.shows`). Outer side: `P2220.ring_close`, or: slot x lies over the base x or x + 1 (`P2220.ring_slot`), the slices of the ring between two bases
tend to arcs (`P2137.run_set`, `slice_set`, `P1867.RingRun.arc`, `RingRun.mesh`); left rings run against the fractions, right ones with them. Central ring: `P2137.central_arcs`. Then loops: `P2148.touch_one` (two rings which meet are equal; the central ring against the others: `P1950Read.sphere_fine`), and `P2148.ring_point`, `placeOf`:
the path is injective on the open interval; the windows stay away from the root (0 < u, w < size). Fields `Good r V` for almost every input: `P2148.fine_joint` or `P2176.inputs_ae`. -/
def Gap5 : Prop := P2178.OnSamples fun y ω => Loops y ω

/-- Common slots are consecutive. Two common labels of a created interface s and a consumed one t which are close in s and in t have the same distance in both, and all slots of s between them are slots of t. (It holds also if there is no common label.) δ may depend on the block and the windows.
Idea: finite lists, one caller after the other, from the caller a of P to the caller c of Q, which lies below a or is a (`P1647Chain.none_above`, `seen_by`, `P1981Chain`). Call a list good if two labels of s in it whose numbers IN s differ by at most δ times the scale have the same distance in the list and only labels of s between them. (1) What P creates is good on the
side or rim where it is created (`P1647.sweep_side`, `newLabels_eq`; slices: `P1981Source`, `P1981Outer`). (2) Later cut of the same caller: a side keeps an initial segment of heights (`P1647.side_later`). (3) Rim of a negative child: a segment of one side of the mother (`P1647.child_rel`). (4) From the rim to the two sides at the start:
`P1647.Rim.start_side`. This is the only place where the cyclic order is cut: the two labels would lie on ONE side but on both ends of the list of the rim; then the short piece of the rim between them contains the whole other side, so this side is shorter than δ times the scale. But both sides of a caller of the chart have a positive length at the start in the limit
(`P2177.start_sides`); so choose δ smaller than all of them. (5) What Q consumes is a segment of such a side or the whole rim, numbered from the tip (`P1649.lost_reads`). The windows leave out the active slot, the target and the root base. -/
def Gap6 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → ∀ k < 2, ∀ l < 2, Tight y b (i,true,k) (j,false,l)

/-- Close consumed slots have close edges, for the good blocks of one surface. Proved below (`closed`), from `P2218.Gap2_of`. -/
def Closed : Prop := OnBlocks fun y b => ∀ s j Q, b.Spot s j Q → ∀ l < 2, Close y b (j,false,l)

/-! ### Assembly -/

section Blocks
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

/-- One block: labels and sets give the same common places. -/
theorem block_iff (hs : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (hL : Loops y b.ω) {i j k l : ℕ} {P Q : Part} (R : Runs y b (i,true,k) (Under b.r.1.1 P k)) (R' : ∀ c, Q.home = some c → Runs y b (j,false,l) (roof b.r.1.1 c))
    (T : Tight y b (i,true,k) (j,false,l)) (hC : Close y b (j,false,l)) (hA : P2176.Admitted y b) (hQ : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q) (hM : ∃ M, b.Reach y (j,false,l) M) {σ : Bool} {o φ : ℝ} :
    b.Common y (i,true,k) (j,false,l) σ o φ ↔ Facing b.r.1.1 P k Q ∧ b.Overlap y (i,true,k) (j,false,l) σ o φ := by
  constructor
  · rintro ⟨L, r1, α, β, h0, h1, h2, h3, v, hv, h⟩
    have C := shared_of h
    obtain ⟨M, r2⟩ := hM
    obtain ⟨hm, F⟩ := full_of hA hQ (many hs R r1 h0 (h1.trans h2) h3 C)
    obtain ⟨c, hc⟩ := home_of hm
    obtain ⟨α₁, a1, a2⟩ := exists_between h1
    obtain ⟨β₁, b1, b2⟩ := exists_between h2
    obtain ⟨i1, i2⟩ := image_in hs R F r1 r2 h0 h3 hv C a1 (a2.trans b1) b2
    have A := agrees_of hs R F hC r1 r2 h0 h3 hv C a1 b2
    refine ⟨⟨c, hc, ?_⟩, overlap_iff.2 ⟨L, M, r1, r2, α₁, β₁, h0.trans a1.le, a2, b1, b2.trans h3, i1.le, i2, A⟩⟩
    refine same_side hs hl hL R (R' c hc) r1 r2 (h0.trans a1.le) (b2.trans h3) hv ?_ (a2.trans b1) i1.le i2.le A
    filter_upwards [C, hs.eventually_gt_atTop 0] with n k1 k2 a m1 m2 m3
    exact k1 a m1 ((mul_le_mul_of_nonneg_right a1.le k2.le).trans m2) (m3.trans (mul_le_mul_of_nonneg_right b2.le k2.le))
  · rintro ⟨⟨c, hc, hd⟩, hO⟩
    obtain ⟨L, M, r1, r2, α, β, h0, h1, h2, h3, h4, h5, A⟩ := overlap_iff.1 hO
    have R' := R' c hc
    rw [← hd] at R'
    exact common_of hs T r1 r2 h0 h3 h4 h5 h1 h2 fun x₀ x₁ ε a1 a2 a3 a4 => near_labels hs hl hL R R' r1 r2 h0 h3 h4 h5 A a1 a2 a3 a4

/-- An interface without length. -/
theorem runs_quiet {q : BoundaryPort} {d : S12.Address} (h : b.Reach y q 0) : Runs y b q d := fun L hL u w h0 h1 h2 => by
  obtain rfl := tendsto_nhds_unique hL h
  exact absurd (h0.trans_lt h1) (not_lt.2 h2)

end Blocks

/-- From `P2178.Gap2`. -/
theorem closed (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : Closed := by
  have g := P2218.Gap2_of h1 h3
  intro Ω _ _ y hy q hq K W hK hKW
  obtain ⟨A₁, B₁, x1, y1, z1⟩ := P2221.Gap5_of h1 h3 Ω y hy q hq K W hK hKW
  obtain ⟨A₂, B₂, x2, y2, z2⟩ := P2222.Gap6_of h1 h3 Ω y hy q hq K W hK hKW
  refine ⟨(A₁ ∩ A₂) ∩ {ω | P2178.Smooth y ω ∧ P1860.Fit y ω}, B₁ ∩ B₂, (x1.and x2).and ((g Ω y hy).and (P2078.fit h1 h3 hy)), y1.and y2, fun ω hω r hr e => ?_⟩
  filter_upwards [z1 ω hω.1.1 r hr.1 e, z2 ω hω.1.2 r hr.2 e] with u s l c J π ok s' j Q sp l' hl'
  exact close_of hω.2.2.sam.fine.base.scale e hω.2.1 (s c J π ok) (l c J π ok) sp (ok.2.2.2.1.proper Q (List.mem_of_getElem? sp.2)) hl'

/-- **`P2153.Gap4` from the six pieces.** The two S48 steps give the lengths of the consumed interfaces (`P2221`, `P2222`) and that close slots have close edges (`P2218`). -/
theorem Gap4_plan (g1 : CriticalFK.P2179.Gap1) (g2 : CriticalFK.P2179.Gap2) (g3 : CriticalFK.P2179.Gap3) (g4 : CriticalFK.P2179.Gap4) (g5 : CriticalFK.P2179.Gap5) (g6 : CriticalFK.P2179.Gap6)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2153.Gap4 := by
  intro Ω _ _ y hy q hq K W hK hKW
  obtain ⟨A₁, B₁, x1, y1, z1⟩ := g1 Ω y hy q hq K W hK hKW
  obtain ⟨A₂, B₂, x2, y2, z2⟩ := g2 Ω y hy q hq K W hK hKW
  obtain ⟨A₃, B₃, x3, y3, z3⟩ := g3 Ω y hy q hq K W hK hKW
  obtain ⟨A₆, B₆, x6, y6, z6⟩ := g6 Ω y hy q hq K W hK hKW
  obtain ⟨A₇, B₇, x7, y7, z7⟩ := closed h1 h3 Ω y hy q hq K W hK hKW
  obtain ⟨A₈, B₈, x8, y8, z8⟩ := P2221.Gap5_of h1 h3 Ω y hy q hq K W hK hKW
  obtain ⟨A₉, B₉, x9, y9, z9⟩ := P2222.Gap6_of h1 h3 Ω y hy q hq K W hK hKW
  refine ⟨((A₁ ∩ A₂) ∩ (A₃ ∩ A₆)) ∩ ((A₇ ∩ A₈) ∩ A₉) ∩ {ω | (Labels y ω ∧ Loops y ω) ∧ P1860.Fit y ω}, ((B₁ ∩ B₂) ∩ (B₃ ∩ B₆)) ∩ ((B₇ ∩ B₈) ∩ B₉),
    (((x1.and x2).and (x3.and x6)).and ((x7.and x8).and x9)).and (((g4 Ω y hy).and (g5 Ω y hy)).and (P2078.fit h1 h3 hy)), ((y1.and y2).and (y3.and y6)).and ((y7.and y8).and y9), ?_⟩
  rintro ω ⟨⟨⟨⟨a1, a2⟩, a3, a6⟩, ⟨a7, a8⟩, a9⟩, ⟨hl, hL⟩, fit⟩ r ⟨⟨⟨b1, b2⟩, b3, b6⟩, ⟨b7, b8⟩, b9⟩ e
  filter_upwards [z1 ω a1 r b1 e, z2 ω a2 r b2 e, z3 ω a3 r b3 e, z6 ω a6 r b6 e, z7 ω a7 r b7 e, z8 ω a8 r b8 e, z9 ω a9 r b9 e] with u k1 k2 k3 k6 k7 k8 k9 c J π ok p i P s j Q sp sq k hk l hl' σ o φ
  have k9 := k9 c J π ok
  have hQ : Reads r.1.1 (mosaicRequests c.1.key.requests) u j Q := by
    have h := ok.2.2.1
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 sq.1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 sq.2
    have := List.Forall₂.get h l1 l2
    dsimp only at e1 e2
    rwa [List.get_eq_getElem, List.get_eq_getElem, e1, e2] at this
  refine block_iff (b := ⟨ω,r,u,c,J,π⟩) fit.sam.fine.base.scale hl hL ?_ (fun d hd => k3 c J π ok s j Q d sq hd l hl') (k6 c J π ok p i P s j Q sp sq k hk l hl') (k7 c J π ok s j Q sq l hl') (P2176.ok_admitted ok) hQ
    (reach_ex (k8 c J π ok) k9 sq (ok.2.2.2.1.proper Q (List.mem_of_getElem? sq.2)) hl')
  cases P with
  | sweep a e f => exact k1 c J π ok p i a e f sp k hk
  | rest a e => exact runs_quiet ((k9 p i _ sp).1 k hk)
  | bridge a n => exact runs_quiet ((k9 p i _ sp).2 k hk)
  | slice a n e f => exact k2 c J π ok p i _ _ e f sp (.inl ⟨a, n, rfl, rfl⟩) k hk
  | central e f => exact k2 c J π ok p i _ _ e f sp (.inr ⟨rfl, rfl⟩) k hk

end CriticalFK.P2179
#print axioms CriticalFK.P2179.Gap4_plan
#print axioms CriticalFK.P2179.closed
