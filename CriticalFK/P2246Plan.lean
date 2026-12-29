import CriticalFK.P2246Near
import CriticalFK.P2052Plan

/-! P2246: plan of `P2052.Gap3` (one corner of a frontier). Everything happens at ONE point P, the corner between the two labels, so no distance adds up. In S the corner of the frontier of k was born at
the door of an older piece E (Gap1). There it is the same in S', or a slot differs (Gap4 to Gap7: one kind of piece each, given the corners of the frontier of E). In S' it lives until k unless a piece F uses
up the second label (Gap2); then F uses it up in S too (`takes_same`), so it is not on the frontier of k in S (Gap3). Induction on `age S k` (`corners_of`). Proved here: all but the seven gaps. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2246
open I01 P1856 P2051 P2052 P2247

/-- BIRTH OF A CORNER. Finite, one scene. Two neighbours on the frontier of k with corner P near by became neighbours at one step before k: go back along the states of the address of k and of the
addresses above it (`P1649.Bd.mid`, `child_rel`, `P865.child_darts`, `P872.step_data`) to the first step after which both are on the rim. This step belongs to a piece E: a new label has a triangle near P
(`Cover.seen`, `P2129.seen`), and it is a triangle of E; at a ring which closes up (one outer base, its root) the root triangle touches P; at a bridge the active slot ends or begins at P, and
`Closed.used` gives the piece. If the step is inside a sweep, E is the sweep, and the pair stays neighbours until its end. A step inside a piece which contains k is excluded: pieces own their darts (`Adm.apart`,
`P2129.apart`). At the root disks E is a slice of the central ring (`P2129.central_ringed`). `Here`: take the slice which holds the new triangle. Tools: `P2129.corner_tile`, `disk_touch`, `cons_meet`; `near_corner`. -/
def Gap1 : Prop := Base → ∀ (S : Scene) (η : ℝ) (Z : Set ℂ), Sound S η Z → ∀ (k : ℕ) (d : Bool) (a a' : Spot) (t u : Fl S), S.flag a = some t → S.flag a' = some u →
  Solid S k → Room Z (corner S d t u) (10 * η) → Beside S k d (label S t) (label S u) →
  ∃ E c, Door S E c ∧ Prior S E k ∧ Next d (rear S E c) (label S t) (label S u) ∧ (¬ Central S E → ¬ Beside S E d (label S t) (label S u)) ∧ Here S E a a' (label S t) (label S u)

/-- LIFE OF A CORNER. Finite, one scene. Two neighbours at the door c of E, and the first one is still on the frontier of k. Follow the steps from E to k (as in Gap1, forwards). A step replaces only the active slot (face)
or takes out the active slot, its partner and the slots between them (bridge, `P1649.bridge_frame`), so two neighbours which both survive stay neighbours, and two neighbours cannot go to different sides. If the second one is
used up, the step belongs to a piece F: a sweep has it at a slot (`P2129.Swept.slot`), a ring at its root slice (the root triangle touches P and is seen), a bridge by `Closed.used`
(both labels are `Op`: `P2129.Num.used_or_open` as in Gap3). F is older than k, since k works in what is left. The label of the first one decides the side c (`P1343.below_clash`, disjoint darts). Tools: `P1649.On.later`, `On.order`, `P866.height_kept`, `P2246.face_left`,
`jump_state`. -/
def Gap2 : Prop := Base → ∀ (S : Scene) (η : ℝ) (Z : Set ℂ), Sound S η Z → ∀ (E k : ℕ) (c d : Bool) (t u : Fl S), Solid S k → Door S E c → Prior S E k →
  Room Z (corner S d t u) (10 * η) → Next d (rear S E c) (label S t) (label S u) → label S t ∈ front S k →
  Beside S k d (label S t) (label S u) ∨ ∃ F, Elder S F k ∧ Uses S F (label S u)

/-- DEATH OF A LABEL. Finite, one scene. (a) What an older piece uses up is not on the frontier of k. Its base belongs to `Cs` of F or to `At` of the step of F without its child (`P2129.Num.slot_iff`, `P2246.jump_state`, `P1343.step_keep`);
the disk of k lies after F or in the child of another step (`P872.at_disj`, `state_anti`, `P865.nest`, `under_some`), else k works inside of F, but k has a triangle or is a bridge, so it owns darts there (`Adm.apart`,
`P2129.apart`, `cons_meet`; proof of `P2129.below`). (b) The base of a triangle of a piece is used up by this piece or open (`P2129.Num.used_or_open`); if it is on the frontier of k, the triangle lies outside of the disk of k (`P2129.bd_iff`) and the base inside, so by the
same comparison of the two pieces it was not used up by its own piece. Copy `P2129.cons_meet` and `held_open`. -/
def Gap3 : Prop := Base → ∀ S : Scene, S.Fit → AllLive S → (∀ F k v, Elder S F k → Solid S k → Uses S F v → v ∉ front S k) ∧
  ∀ k a t, Solid S k → S.flag a = some t → label S t ∈ front S k → ∃ y p, Open S a y p

/-- THE DOOR OF A SWEEP. Finite, two scenes. The rim after E is: old slots of one side, new labels, old slots of the other side. The new labels stand at the positions from `P1649.low` upwards on both output ports (`Swept.out`, `On.new`, `On.old`, `IsA.old`,
`isT_iff`), and their places have the same positions in S' (`LocalRigid.rim`); a further new label next to P in S' would be seen and so be there in S. The used slots of each side are 0, ..., m, the same m in both scenes
(`LocalRigid.slots`, `Facts.slotDown`). Pair new-new: positions. Pair new-old or old-old: the old one is next to the slot m of its side on the frontier of E (`P2052.slot_step`), with the same corner P (bases which are replaced fill the gap from P to P).
If this slot is `Same`, use `Corners` of E at it, else it is the bad slot. `Two` for its place: `Cover.openSlot`, `near_corner`. -/
def Gap4 : Prop := Kind Sweep
/-- THE DOORS OF A BRIDGE. Finite, two scenes. The rim before E is v, s, X, r, w with s the active slot and r its partner; the survivor has v next to w, the child X its last slot next to its first (`P1649.bridge_frame`, `child_rel`). All corners
of these pairs are P, since s and r are the two sides of one edge. Two labels which were neighbours before are excluded by the premise. The input ports of E show s on both sides and r on one side only; so
s and r stand at the same places in S' (`P2246.takes_same` for one port; rows as in its proof: `P2051.row_of`, `row_same`, `row_back`; places: Gap3 (b) or `Closed.used`, which gives `Op`). The side of r is the same in S' (`Sided`). Then
`Corners` of E at (s,v), (r,w), (s,first of X), (r,last of X) and `takes_front` in S'. -/
def Gap5 : Prop := Kind Bridge
/-- THE DOORS OF A RING. Finite, two scenes. The outer bases without the root replace the active slot (survivor), the inner bases are the child (`P2129.face_ringed`, `Ringed`, `Sliced`, `P1343.face_tidy`). Two new labels: in one slice their positions are next to each other (`LocalRigid.rim`);
in two slices these are joined (`Linked`, clause `Joined`), or on the inner side joined by a chain of slices whose triangles all touch P and have no inner base there; the order in a slice turns round with the side of the ring (`Sided`). A further base next to P in S' would be seen,
so it would be there in S. New-old and old-old: the root stands at the beginning of the ring in the slice with `holdsRoot`, the only one which uses up the active slot (`P2246.takes_same`, `zero_pos`), so the first and the last outer base are the same; the old one is the neighbour of the active slot with
the same corner P: `Corners` of E. `Here` says which slice E is. -/
def Gap6 : Prop := Kind Ring
/-- THE TWO ROOT DISKS. Finite, two scenes. The rims of the root disks are the outer and the inner bases of the central ring in cyclic order (`P2129.central_ringed`, `central_made`, `P1343.central_tidy`, `embeddedCut`). In one slice the positions are the same in both scenes (`LocalRigid.rim`);
slices which follow each other are `Joined` in both (`Linked`; also the last and the first one), on the inner side by a chain of slices whose triangles all touch P. A further base next to P in S' would be seen and so be there in S. At the marked link: `Pair.head`, `Closed.start`; the inner bases before the first
outer one belong to the first slice and stand first on its port. The conclusion is the first alternative: a central piece has no slots (`central_good`). -/
def Gap7 : Prop := Kind Central

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem sound_left (hη : 0 ≤ η) (H : Pair S S' η Z N) (C : Closed S Z) : Sound S η Z := ⟨hη, H.fits.1, H.live, H.twins.covers, H.twins.fine, C⟩
theorem sound_right (hη : 0 ≤ η) (H : Pair S S' η Z N) (C : Closed S' Z) : Sound S' η Z :=
  ⟨hη, H.fits.2, live_rigid (N := fun _ => N) H.twins.rigid H.live, H.twins.drawn.covers, H.twins.drawn.fine, C⟩

theorem solid_right (H : Pair S S' η Z N) {k} (h : Solid S k) : Solid S' k := by
  rcases h with ⟨c, u, h1, h2⟩ | h
  · obtain ⟨u', h3, -⟩ := H.twins.shape c h2
    exact .inl ⟨c, u', h1, h3⟩
  · exact .inr (bridge_iff H.data h)

theorem prior_right (H : Pair S S' η Z N) {E k} (h : Prior S E k) : Prior S' E k :=
  h.imp (central_iff H.data) fun h => ⟨(elder_iff H.data H.linked).1 h.1, solid_right H h.2⟩

/-- The central ring has no slots, and nothing is older. -/
theorem central_good {P E} (hC : Central S E) (hC' : Central S' E) : ¬ BadAt S S' η P E ∧ ¬ Worse S S' η P E := by
  refine ⟨?_, fun ⟨D, h1, _⟩ => central_first hC D h1⟩
  obtain ⟨t, u, h⟩ := hC
  obtain ⟨t', u', h'⟩ := hC'
  rintro ⟨y, e, b, ⟨v, -, h1⟩ | ⟨v, -, h1⟩, -⟩ <;> unfold Slot at h1
  · rw [h] at h1; exact h1
  · rw [h'] at h1; exact h1

/-- **The induction.** -/
theorem corners_of (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (B : Base) (hη : 0 ≤ η) (H : Pair S S' η Z N)
    (C : Closed S Z) (C' : Closed S' Z) {P} (hZ : Room Z P (20 * η)) : ∀ n k, age S k < n → Solid S k → Corners S S' η P k := by
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k hk hs d a a' t u t' u' W hP hb hv
    have X := sound_left hη H C
    have X' := sound_right hη H C'
    have T := H.twins
    have hZ0 : Room Z (corner S d t u) (10 * η) := fun x hx => hZ x (by rw [← hP]; linarith)
    obtain ⟨E, c, hd, hpr, hn, hnew, hh⟩ := g1 B S η Z X k d a a' t u W.one W.two hs hZ0 hb
    have hE : ¬ Central S E → Corners S S' η P E := fun h => by
      rcases hpr with h' | ⟨h1, h2⟩
      · exact absurd h' h
      · exact ih E (lt_of_lt_of_le (age_lt h1) (Nat.lt_succ_iff.1 hk)) h2
    have hpass : Passes S S' η P E c := by
      rcases id hd with ⟨h, -⟩ | h | h | h
      · exact g4 B S S' η Z N hη H C C' P E c hZ h hd hE
      · exact g5 B S S' η Z N hη H C C' P E c hZ h hd hE
      · exact g6 B S S' η Z N hη H C C' P E c hZ h hd hE
      · exact g7 B S S' η Z N hη H C C' P E c hZ h hd hE
    have old : BadAt S S' η P E ∨ Worse S S' η P E → Worse S S' η P k := fun h => by
      rcases hpr with h' | ⟨h1, -⟩
      · have := central_good (η := η) (P := P) h' (central_iff H.data h')
        exact absurd h (not_or.2 this)
      · rcases h with h | ⟨D, h2, h3⟩
        · exact ⟨E, h1, h⟩
        · exact ⟨D, h2.trans h1, h3⟩
    rcases hpass d a a' t u t' u' W hP hn hnew hh with h | h
    swap; · exact .inr (old h)
    have hm := corner_move T W hη (d := d) (by rw [hP]; exact hZ)
    rw [hP] at hm
    rcases g2 B S' η Z X' E k c d t' u' (solid_right H hs) (door_iff H.data hd) (prior_right H hpr)
      (fun x hx => hZ x (by linarith [dist_triangle x (corner S' d t' u') P])) h hv with h | ⟨F, h1, h2⟩
    · exact .inl h
    have h1' : Elder S F k := (elder_iff H.data H.linked).2 h1
    have hu : label S u ∈ front S k := by
      cases d
      · exact Cyc.mem (l := front S k) hb
      · exact Cyc.mem' (l := front S k) hb
    obtain ⟨g, -⟩ := g3 B S H.fits.1 H.live
    rcases h2 with ⟨y, e, h2⟩ | h2
    · by_cases hsame : Same S S' F y e
      · exact absurd hu (g F k _ h1' hs (.inl ⟨y, e, (hsame a' u u' W.two W.two').2 h2⟩))
      · refine .inr ⟨F, h1', y, e, a', .inr ⟨u', W.two', h2⟩, fun x hx => ?_, hsame⟩
        rw [spot_eq W.two] at hx
        have := (near_corner H.fits.1 T.fine hb).2 x hx
        rw [hP] at this; linarith
    · have hs' : Solid S' F := h2.1.elim .inr fun h => .inl (ring_live H.fits.2 h)
      have ho := (g3 B S' H.fits.2 X'.live).2 F a' u' hs' W.two' (takes_front H.fits.2 h2)
      exact absurd hu (g F k _ h1' hs (.inr (takes_same H.fits.1 H.fits.2 H.data T W.two W.two' ho h2)))

/-- **The plan.** -/
theorem Gap3_plan (g1 : CriticalFK.P2246.Gap1) (g2 : CriticalFK.P2246.Gap2) (g3 : CriticalFK.P2246.Gap3) (g4 : CriticalFK.P2246.Gap4) (g5 : CriticalFK.P2246.Gap5)
    (g6 : CriticalFK.P2246.Gap6) (g7 : CriticalFK.P2246.Gap7) : CriticalFK.P2052.Gap3 := by
  intro B S S' η Z N hη H C C' k d a a' o t u t' u' hl h1 h2 h1' h2' ho hZ hw hb hv
  have hP := near_corner H.fits.1 H.twins.fine hb
  rw [spot_eq h1] at ho
  have hd := hP.1 o ho
  rcases corners_of g1 g2 g3 g4 g5 g6 g7 B hη H C C' (P := corner S d t u) (fun x hx => hZ x (by linarith [dist_triangle x (corner S d t u) o, dist_comm o (corner S d t u)]))
    _ k (Nat.lt_succ_self _) (.inl hl) d a a' t u t' u' ⟨h1, h2, h1', h2'⟩ rfl hb hv with h | ⟨D, h3, y, e, b, h4, h5, h6⟩
  · exact .inl h
  · exact .inr ⟨D, y, e, b, h3, h4, fun x hx => by linarith [h5 x hx, dist_triangle x (corner S d t u) o, dist_comm o (corner S d t u)], h6⟩
end
end CriticalFK.P2246
