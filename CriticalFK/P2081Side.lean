import CriticalFK.P1992
import CriticalFK.P1996Pieces
import CriticalFK.P2067Rim

/-! P2081, disks. Two rings have a point in common in W. By `Rings` the disk of x has a partner in y with the same trace in W and the same signs; loops do not touch, so all three loops are one, and the partner is on the same side.
The disk of the ring of y is on this side too, as both do not meet the central loop. So both rings bound the same disk and run in the same direction (`same_disk`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2081
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open P1992 (Rimmed Sound off_centre)

/-! Two sides of a set. -/

theorem sides_only {T A B A' B' : Set Sph} (h : P209.TwoSides T A B) (h' : P209.TwoSides T A' B') : A = A' ∨ A = B' := by
  have key : ∀ {A' B' : Set Sph}, P209.TwoSides T A' B' → A ⊆ A' → A = A' := by
    intro A' B' h' hs
    refine hs.antisymm ?_
    rcases h.side_of h'.connA.isPreconnected (disjoint_left.2 fun y hy hT => (h'.union.subset (.inl hy)) hT) with k | k
    · exact k
    · obtain ⟨y, hy⟩ := h.connA.nonempty
      exact absurd (k (hs hy)) (disjoint_left.1 h.disj hy)
  rcases h'.side_of h.connA.isPreconnected (disjoint_left.2 fun y hy hT => (h.union.subset (.inl hy)) hT) with k | k
  · exact .inl (key h' k)
  · exact .inr (key h'.symm k)

theorem sides_image (f : Sph ≃ₜ Sph) {T A B : Set Sph} (h : P209.TwoSides T A B) : P209.TwoSides (f '' T) (f '' A) (f '' B) where
  openA := f.isOpenMap _ h.openA
  openB := f.isOpenMap _ h.openB
  connA := h.connA.image _ f.continuous.continuousOn
  connB := h.connB.image _ f.continuous.continuousOn
  disj := (disjoint_image_iff f.injective).2 h.disj
  union := by rw [← image_union, h.union, image_compl_eq f.bijective]
  clA := by rw [← f.image_closure]; exact image_mono h.clA
  clB := by rw [← f.image_closure]; exact image_mono h.clB

theorem interior_closed {T A B : Set Sph} (h : P209.TwoSides T A B) : interior (closure A) = A :=
  Subset.antisymm (P1761.interior_side h) (interior_maximal subset_closure h.openA)

theorem frontier_closed {W : Wall} (hv : W.Valid) (s : Side) : frontier (closure (W.side s)) = W.loop.trace := by
  have T := P209.sides hv s
  rw [frontier, closure_closure, interior_closed T, ← T.openA.frontier_eq]
  exact (P1964.side_frontier hv s).1

/-- Two sides of one loop with the same trace near a point of the loop. -/
theorem side_near {T A B O : Set Sph} (h : P209.TwoSides T A B) (hO : IsOpen O) {y : Sph} (hy : y ∈ T) (hyO : y ∈ O) (e : closure A ∩ O = closure B ∩ O) : False := by
  obtain ⟨u, u1, u2⟩ := mem_closure_iff.1 (h.clA hy) O hO hyO
  exact disjoint_left.1 (h.disj.closure_right h.openA) u2 (e.subset ⟨subset_closure u2, u1⟩).1

variable {r r' : Tour}

/-- Two walls which touch have one loop. -/
theorem touch (h : Seen r) {V W : Wall} (hV : Occurs (walls false (signs r)) V) (hW : Occurs (walls false (signs r)) W) {y : Sph} (h1 : y ∈ V.loop.trace) (h2 : y ∈ W.loop.trace) : V = W := by
  have hS := h.nice.valid false
  refine P357.occ_eq hS hV hW ?_
  by_contra hne
  exact disjoint_left.1 (hS.2.2.2 V W hV hW hne) h1 h2

/-- A disk which is no root is no side of the central wall. -/
theorem disk_off (h : Sound r) {a : S12.Address} {p : S12.PrimaryNode} (hp : K13.nodeAt r.1 a = some p) (h1 : p.2.1 = true) (h0 : a ≠ []) (h0' : a ≠ [0]) {W : Wall} {t : Side}
    (hW : Occurs (walls false (signs r)) W) (e : K13.core r.1 a = closure (W.side t)) : W.loop.trace ≠ centreOf r := by
  obtain ⟨V, hV, hc⟩ := h.fine.shown.tour
  refine off_centre h hV (fun a => (hc a).2.1) h0 h0' (t := t) hW ?_
  obtain ⟨⟨q, hq, hS⟩, hcore, -⟩ := hc a
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  obtain ⟨k0, hcell, -⟩ := whole hV a ((congrArg Prod.fst hS.sign).symm.trans h1)
  obtain ⟨-, X, s, -, -, x1, -, x2, -⟩ := region_side h.fine.seen (visit_met hV a) k0
  have hS := h.fine.seen.nice.valid false
  rw [hcell, x2]
  exact closed_side (P202.valid_of hS x1) (P202.valid_of hS hW) (by rw [← x2, ← hcell, ← e]; exact hcore.symm)

/-- **The same disk.** f carries y to x (`P1991.move`). The rings bound d and d' and have a point y₀ in common in the open set O; a' is the partner of d in O. -/
theorem same_disk (f : Sph ≃ₜ Sph) (h : Sound r) (h' : Sound r') (hM : ∀ W, Occurs (walls false (signs r)) W → ∃ X, Occurs (walls false (signs r')) X ∧ X.loop.trace = f.symm '' W.loop.trace)
    {d d' a' : S12.Address} {p p' q : S12.PrimaryNode} (hp : K13.nodeAt r.1 d = some p) (h1 : p.2.1 = true) (hp' : K13.nodeAt r'.1 d' = some p') (h1' : p'.2.1 = true)
    (hq : K13.nodeAt r'.1 a' = some q) (hs : K13.signOf p = K13.signOf q) (hd : d' = [] ↔ d = []) (ha : a' = [] ↔ d = []) {O : Set Sph} (hO : IsOpen O)
    (hc : (f.symm '' K13.core r.1 d) ∩ O = K13.core r'.1 a' ∩ O) {y : Sph} (hy : y ∈ O) (y1 : y ∈ frontier (f.symm '' K13.core r.1 d)) (y2 : y ∈ frontier (K13.core r'.1 d')) :
    K13.core r'.1 d' = f.symm '' K13.core r.1 d ∧ (d ≠ [] → K13.signOf p' = K13.signOf p) := by
  have g1 : q.2.1 = true := (congrArg Prod.fst hs).symm.trans h1
  have hS := h.fine.seen.nice.valid false
  have hS' := h'.fine.seen.nice.valid false
  obtain ⟨-, W, t, -, -, w1, -, -, w3, -, -⟩ := disk h.fine hp h1
  obtain ⟨-, W', t', -, -, x1, -, x2, x3, -, x4⟩ := disk h'.fine hp' h1'
  obtain ⟨-, A, s, -, -, z1, -, z2, z3, -, z4⟩ := disk h'.fine hq g1
  obtain ⟨X, k1, k2⟩ := hM W w1
  have vW := P202.valid_of hS w1
  have vX := P202.valid_of hS' k1
  -- one loop
  have y3 : y ∈ X.loop.trace := by
    rw [k2, ← frontier_closed vW t, ← w3, f.symm.image_frontier]; exact y1
  have y4 : y ∈ A.loop.trace := by
    rw [← frontier_closed (P202.valid_of hS' z1) s, ← z3]
    have e : frontier (K13.core r'.1 a') ∩ O = frontier (f.symm '' K13.core r.1 d) ∩ O := by
      rw [← frontier_inter_open_inter hO, ← hc, frontier_inter_open_inter hO]
    exact (e.superset ⟨y1, hy⟩).1
  have y5 : y ∈ W'.loop.trace := by rw [← frontier_closed (P202.valid_of hS' x1) t', ← x3]; exact y2
  obtain rfl := touch h'.fine.seen k1 z1 y3 y4
  obtain rfl := touch h'.fine.seen k1 x1 y3 y5
  -- the side of x
  obtain ⟨e, he⟩ : ∃ e, f.symm '' W.side t = X.side e := by
    have T := sides_image f.symm (P209.sides vW t)
    rw [← k2] at T
    rcases sides_only T (P209.sides vX .left) with k | k
    · exact ⟨_, k⟩
    · exact ⟨_, k⟩
  have hC : f.symm '' K13.core r.1 d = closure (X.side e) := by rw [w3, f.symm.image_closure, he]
  rw [hC, z3] at hc
  obtain rfl : s = e := (P209.side_cases e s).resolve_right fun k => by
    subst k; exact side_near (P209.sides vX e) hO y3 hy hc
  rw [hC, x3]
  by_cases h0 : d = []
  · obtain rfl := hd.2 h0
    obtain rfl := ha.2 h0
    exact ⟨x3.symm.trans z3, fun k => absurd h0 k⟩
  have d0 := mt hd.1 h0
  have a0 := mt ha.1 h0
  by_cases hX : X.loop.trace = centreOf r'
  · have d1 : d' = [0] := by by_contra k; exact disk_off h' hp' h1' d0 k k1 x3 hX
    have a1 : a' = [0] := by by_contra k; exact disk_off h' hq g1 a0 k k1 z3 hX
    subst d1 a1
    obtain rfl : p' = q := Option.some.inj (hp'.symm.trans hq)
    exact ⟨x3.symm.trans z3, fun _ => hs.symm⟩
  have d1 : d' ≠ [0] := by
    rintro rfl
    obtain ⟨-, U, u, -, -, u1, -, -, u3, u4, -⟩ := disk h'.fine hp' h1'
    obtain ⟨rfl, -⟩ := side_one h'.fine.seen u1 k1 (closed_side (P202.valid_of hS' u1) vX (u3.symm.trans x3))
    exact hX (u4 (.inr rfl))
  have a1 : a' ≠ [0] := by
    rintro rfl
    obtain ⟨-, U, u, -, -, u1, -, -, u3, u4, -⟩ := disk h'.fine hq g1
    obtain ⟨rfl, -⟩ := side_one h'.fine.seen u1 k1 (closed_side (P202.valid_of hS' u1) vX (u3.symm.trans z3))
    exact hX (u4 (.inr rfl))
  obtain rfl : t' = s := (P209.side_cases s t').resolve_right fun k => by
    subst k
    obtain ⟨C, hC, eC⟩ := P1992.centre_wall' h'
    have hsub : C.loop.trace ⊆ X.loop.trace := fun y hy => by
      by_contra hn
      rw [eC] at hy
      rcases ((P209.sides vX s).union.ge hn : y ∈ X.side s ∪ X.side s.opp) with k | k
      · exact disjoint_left.1 z2 hy k
      · exact disjoint_left.1 x2 hy k
    exact hX ((P209.trace_eq_of_subset (P202.valid_of hS' hC).1 vX.1 vX.2 hsub).symm.trans eC)
  exact ⟨rfl, fun _ => by rw [x4 d0 d1, hs, z4 a0 a1]⟩

/-! The rim of a disk. -/

/-- The rim is the frontier of the closed disk. -/
theorem rim_frontier (h : Rimmed r) {n : ℕ} (hn : Met r.2.1 n) {v : ℂ} (hv : v ∈ S04.boundaryCircle) :
    (quantum r.2.1 n).embed v ∈ frontier (closure ((quantum r.2.1 n).embed '' IGBlueprint.D)) := by
  have hc := P1863.circle_closed hv
  have cB : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have e : interior (closure ((quantum r.2.1 n).embed '' IGBlueprint.D)) = (quantum r.2.1 n).embed '' IGBlueprint.D := P2067.fits_regular (P231.fits_slot (h.tour.charts.charts n hn))
  rw [frontier, closure_closure, e]
  refine ⟨image_closure_subset_closure_image (quantum r.2.1 n).continuous_embed ⟨v, by rw [cB]; exact hc, rfl⟩, ?_⟩
  rintro ⟨u, hu, e⟩
  have hu' : u ∈ Metric.ball (0 : ℂ) 1 := hu
  have := P1863.embed_inj h.tour.charts hn (Metric.ball_subset_closedBall hu') hc e
  rw [this, mem_ball_zero_iff, show ‖v‖ = 1 from hv] at hu'
  exact lt_irrefl _ hu'

end CriticalFK.P2081
#print axioms CriticalFK.P2081.same_disk
