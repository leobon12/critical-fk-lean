import CriticalFK.P1551Disks
import CriticalFK.P1915Walls

/-! P1992, rings of two explorations whose signed fields differ by a homeomorphism f of the sphere (deterministic). `Matched f r r'`: the walls of r' are the images under f of the walls of r,
and so is the central one. Then every positive disk of r has its image as positive disk of r', with the same signs, and the two roots go to the two roots (`ring_match`). No window occurs. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1992
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open P1018 (mapWall mapSystem)
open P705 (Zero4)

/-- What is used of one exploration. -/
structure Sound (r : Tour) : Prop where
  fine : Fine r
  nest : ∀ V, IsTour r.2 V → (∀ a, K13.core r.1 a = closure (cell r (V a))) → Nest r V

variable {r r' : Tour}

/-- One trace, one wall. -/
theorem wall_one (h : Seen r) {V W : Wall} (hV : Occurs (walls false (signs r)) V) (hW : Occurs (walls false (signs r)) W) (e : V.loop.trace = W.loop.trace) : V = W := by
  have hS := h.nice.valid false
  refine P357.occ_eq hS hV hW ?_
  by_contra hne
  have hd := hS.2.2.2 V W hV hW hne
  rw [e, disjoint_self] at hd
  exact (range_nonempty _ : W.loop.trace.Nonempty).ne_empty hd

/-- A root is the side of the central wall with its colour. -/
theorem root_full (hs : Seen r) {b : Bool} {n : ℕ} (hn : IsRoot r.2.1 b n) (hc : Centred r) :
    ∃ W t, Occurs (walls false (signs r)) W ∧ WallParity false W ∧ region r n = W.side t ∧ W.loop.trace = centreOf r ∧ (Zero4 (W.datum t) ↔ b = true) ∧
      (caller r.2.1 n).interiorSide = decide (t = .left) := by
  obtain ⟨W, h1, h2⟩ := hc
  obtain ⟨hm, g1, g2, g3⟩ := hn
  have hW := occurs_of hs.fair h1 h2
  have hsel : selectedWall (comparisonWalls (signs r)) (callerIndex n).1 = W := by
    rw [g2]; unfold selectedWall
    exact congrArg (fun o : Option Wall => o.getD defaultWall) h1
  have hroot : (caller r.2.1 n).node = (caller r.2.1 n).root := by
    unfold S11.UnroutedCaller.node
    have : (caller r.2.1 n).address = [] := kind_zero g1
    rw [this]; rfl
  let u : Side := if (callerIndex n).2.1 then .left else .right
  have hdom : (caller r.2.1 n).node.domain = sideWindow W u := by rw [hroot, ← hsel]; rfl
  have hmean : (caller r.2.1 n).node.mean = W.datum u / heightGap := by rw [hroot, ← hsel]; rfl
  have hT := hs.tame n hm
  rw [hdom] at hT
  refine ⟨W, u, hW, h2, image_side hT (P202.valid_of (hs.nice.valid false) hW) (hs.nice.noPole false W hW), ?_, ?_, rfl⟩
  · unfold centreOf wallTrace; rw [h1]
  · rw [← g3]
    refine exists_congr fun k => ?_
    rw [hmean, div_eq_iff P705.heightGap_pos.ne']

/-- A positive disk which is not a root is not a side of the central wall. -/
theorem off_centre (h : Sound r) {V : S12.Address → Visit} (hV : IsTour r.2 V) (hc : ∀ a, K13.core r.1 a = closure (cell r (V a))) {a : S12.Address}
    (h0 : a ≠ []) (h1 : a ≠ [0]) {W : Wall} {t : Side} (hW : Occurs (walls false (signs r)) W) (e : cell r (V a) = W.side t) : W.loop.trace ≠ centreOf r := by
  intro hW'
  have hs := h.fine.seen
  have hN := h.nest V hV hc
  have hcr := centred h.fine.shown
  have key : ∀ b : Bool, ∃ s, cell r (V (if b then [] else [0])) = W.side s := fun b => by
    obtain ⟨X, s, x1, -, x2, x3, -⟩ := root_full hs (hV.roots b) hcr
    obtain rfl := wall_one hs x1 hW (x3.trans hW'.symm)
    refine ⟨s, ?_⟩
    cases b
    · exact (enters_region hV.red).trans x2
    · exact (enters_region hV.blue).trans x2
  have hroot : ∃ b : Bool, cell r (V (if b then [] else [0])) = W.side t := by
    obtain ⟨s, hs1⟩ := key true
    obtain ⟨s', hs2⟩ := key false
    rcases P209.side_cases t s with k | k
    · exact ⟨true, k ▸ hs1⟩
    rcases P209.side_cases t s' with k' | k'
    · exact ⟨false, k' ▸ hs2⟩
    have hd := hN.roots
    have e1 : cell r (V []) = cell r (V [0]) := hs1.trans (by rw [k, ← k']; exact hs2.symm)
    rw [e1, disjoint_self] at hd
    exact absurd hd (cell_ne hV [0]).ne_empty
  obtain ⟨b, hb⟩ := hroot
  rcases position hN h0 h1 (if b then [] else [0]) with k | k | k
  · cases b
    · have hl := k
      rcases a with _ | ⟨x, _ | ⟨y, l⟩⟩
      · exact h0 rfl
      · simp at hl; exact h1 (by rw [hl])
      · simp at hl
    · exact h0 (by simpa using k)
  · exact over_strict hV hN k (by rw [hb, e])
  · rw [hb, e, disjoint_self] at k
    exact (cell_ne hV a).ne_empty (e.trans k)

/-- The central loop is a wall. -/
theorem centre_wall' (h : Sound r) : ∃ W, Occurs (walls false (signs r)) W ∧ W.loop.trace = centreOf r := by
  obtain ⟨n, W, h1, h2⟩ := centred_trace h.fine.seen (centred h.fine.shown)
  exact ⟨W, ⟨n, h1⟩, h2⟩

/-- The walls of r' are the images of the walls of r, and so is the central one. -/
structure Matched (f : Sph ≃ₜ Sph) (r r' : Tour) : Prop where
  walls : SameSystem (mapSystem f (walls false (signs r))) (S10.walls false (signs r'))
  centre : centreOf r' = f '' centreOf r

theorem Matched.carry {f : Sph ≃ₜ Sph} (hM : Matched f r r') (h : Seen r) {W : Wall} (hW : Occurs (S10.walls false (signs r)) W) :
    ∃ X, Occurs (S10.walls false (signs r')) X ∧ X.loop.trace = f '' W.loop.trace ∧ ∀ s, X.side s = f '' W.side s ∧ X.datum s = W.datum s := by
  obtain ⟨X, hX, e⟩ := hM.walls.1 _ (P1064.occurs_mapSystem hW)
  have hv := P202.valid_of (h.nice.valid false) hW
  refine ⟨X, hX, ?_, fun s => ⟨?_, (P208.sameWall_datum e s).symm⟩⟩
  · rw [← e.1]; exact P38.loop_map_trace _ _
  · rw [← P208.sameWall_side e s, P1064.side_mapWall f hv]

/-- **Rings.** -/
theorem ring_match {f : Sph ≃ₜ Sph} (h : Sound r) (h' : Sound r') (hM : Matched f r r') {a : S12.Address} {p : S12.PrimaryNode} (hp : K13.nodeAt r.1 a = some p)
    (h1 : p.2.1 = true) : ∃ a' p', K13.nodeAt r'.1 a' = some p' ∧ K13.signOf p = K13.signOf p' ∧ K13.core r'.1 a' = f '' K13.core r.1 a ∧
      (a = [] ↔ a' = []) ∧ (a = [0] ↔ a' = [0]) := by
  have hs := h.fine.seen
  have hs' := h'.fine.seen
  obtain ⟨V, hV, hc⟩ := h.fine.shown.tour
  obtain ⟨V', hV', hc'⟩ := h'.fine.shown.tour
  have hcc : ∀ a, K13.core r.1 a = closure (cell r (V a)) := fun a => (hc a).2.1
  have hcc' : ∀ a, K13.core r'.1 a = closure (cell r' (V' a)) := fun a => (hc' a).2.1
  -- the roots
  have root : ∀ b : Bool, region r' (rootCaller r'.2.1 b) = f '' region r (rootCaller r.2.1 b) ∧
      (caller r'.2.1 (rootCaller r'.2.1 b)).interiorSide = (caller r.2.1 (rootCaller r.2.1 b)).interiorSide := fun b => by
    obtain ⟨W, t, x1, x2, x3, x4, x5, x6⟩ := root_full hs (hV.roots b) (centred h.fine.shown)
    obtain ⟨W', t', y1, y2, y3, y4, y5, y6⟩ := root_full hs' (hV'.roots b) (centred h'.fine.shown)
    obtain ⟨X, z1, z2, z3⟩ := hM.carry hs x1
    obtain rfl := wall_one hs' z1 y1 (by rw [z2, x4, y4, hM.centre])
    have ht : t' = t := by
      refine ((P209.side_cases t t').resolve_right fun k => ?_)
      have q1 := P1827.zero4_opp y2 t
      rw [← k, y5, (z3 t).2, x5] at q1
      exact iff_not_self q1
    subst ht
    exact ⟨by rw [y3, x3, (z3 _).1], y6.trans x6.symm⟩
  have rootcase : ∀ b : Bool, a = (if b then [] else [0]) → ∃ a' p', K13.nodeAt r'.1 a' = some p' ∧ K13.signOf p = K13.signOf p' ∧ K13.core r'.1 a' = f '' K13.core r.1 a ∧
      (a = [] ↔ a' = []) ∧ (a = [0] ↔ a' = [0]) := fun b hb => by
    obtain ⟨⟨q, hq, hS⟩, -⟩ := hc a
    obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
    obtain ⟨⟨p', hp', hS'⟩, -⟩ := hc' a
    refine ⟨a, p', hp', ?_, ?_, Iff.rfl, Iff.rfl⟩
    · rw [hS.sign, hS'.sign, hb]
      cases b
      · exact Prod.ext (hV.red.positive.trans hV'.red.positive.symm) (hV.red.up.trans ((root true).2.symm.trans hV'.red.up.symm))
      · exact Prod.ext (hV.blue.positive.trans hV'.blue.positive.symm) (hV.blue.up.trans ((root true).2.symm.trans hV'.blue.up.symm))
    · rw [hcc, hcc', f.image_closure, hb]
      cases b
      · exact congrArg closure ((enters_region hV'.red).trans ((root false).1.trans (congrArg (f '' ·) (enters_region hV.red).symm)))
      · exact congrArg closure ((enters_region hV'.blue).trans ((root true).1.trans (congrArg (f '' ·) (enters_region hV.blue).symm)))
  by_cases a1 : a = []
  · exact rootcase true a1
  by_cases a2 : a = [0]
  · exact rootcase false a2
  -- the other disks
  obtain ⟨⟨q, hq, hS⟩, -⟩ := hc a
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  have hP : (V a).positive = true := (congrArg Prod.fst hS.sign).symm.trans h1
  obtain ⟨k0, hcell, hup⟩ := whole hV a hP
  obtain ⟨-, W, t, -, -, x1, -, x2, -, x3, -, x4⟩ := region_side hs (visit_met hV a) k0
  have e := hcell.trans x2
  have hne := off_centre h hV hcc a1 a2 x1 e
  obtain ⟨X, z1, z2, z3⟩ := hM.carry hs x1
  have hne' : X.loop.trace ≠ centreOf r' := fun k => hne (f.injective.image_injective (by rw [← z2, k, hM.centre]))
  obtain ⟨a', p', t', b1, b2, b3, b4, b5, b6⟩ := exists_disk h'.fine z1 hne'
  have hd : Disjoint (centreOf r') (X.side t) := by
    rw [hM.centre, (z3 t).1, disjoint_image_iff f.injective, ← x2]; exact x4
  have hv := P202.valid_of (hs'.nice.valid false) z1
  have ht : t' = t := by
    refine (P209.side_cases t t').resolve_right fun k => ?_
    subst k
    obtain ⟨C, hC, eC⟩ := centre_wall' h'
    have hsub : C.loop.trace ⊆ X.loop.trace := fun y hy => by
      by_contra hn
      rw [eC] at hy
      rcases ((P209.sides hv t).union.ge hn : y ∈ X.side t ∪ X.side t.opp) with k | k
      · exact disjoint_left.1 hd hy k
      · exact disjoint_left.1 b6 hy k
    exact hne' ((P209.trace_eq_of_subset (P202.valid_of (hs'.nice.valid false) hC).1 hv.1 hv.2 hsub).symm.trans eC)
  subst ht
  refine ⟨a', p', b3, ?_, ?_, iff_of_false a1 b1, iff_of_false a2 b2⟩
  · rw [b4, hS.sign, hP, hup a1 a2, x3]
  · rw [b5, hcc, e, f.image_closure, (z3 _).1]

end CriticalFK.P1992
#print axioms CriticalFK.P1992.ring_match
