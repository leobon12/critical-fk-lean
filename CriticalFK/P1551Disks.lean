import CriticalFK.P1767Exist
import CriticalFK.P1855Geo
import CriticalFK.P1889Read

/-! P1551, part 1: **the positive disks of one exploration are sides of loops of J'** (deterministic). `disk`: the core of a positive address is a closed side of a
loop of J', away from the central loop; for the two roots the loop is the central one; for the others the direction bit is the name of the side.
`exists_disk`: every other loop of J' is the rim of such a disk (from `P1767.Found`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1551
open S10 S11 K13 P231 P1832 P1853 P1864 P1855

/-- What is used of one exploration. -/
structure Fine (r : Tour) : Prop where
  seen : Seen r
  shown : Realizes r.1 r.2
  found : P1767.Found r.1
  painted : ∃ w : S10.WallSample, w.1 = r.2.1.1.1 ∧ P1827.Painted .marks r.1.2.1.1 w

variable {r : Tour}

/-- A root is a side of the central wall. -/
theorem root_side (hs : Seen r) {b : Bool} {n : ℕ} (hn : IsRoot r.2.1 b n) (hc : Centred r) :
    ∃ W t, Occurs (walls false (signs r)) W ∧ region r n = W.side t ∧ W.loop.trace = centreOf r := by
  obtain ⟨W, h1, h2⟩ := hc
  obtain ⟨hm, g1, g2, -⟩ := hn
  have hW := occurs_of hs.fair h1 h2
  have hsel : selectedWall (comparisonWalls (signs r)) (callerIndex n).1 = W := by
    rw [g2]; unfold selectedWall
    exact congrArg (fun o : Option Wall => o.getD defaultWall) h1
  have ha := kind_zero g1
  have hroot : (caller r.2.1 n).node = (caller r.2.1 n).root := by
    unfold S11.UnroutedCaller.node
    have : (caller r.2.1 n).address = [] := ha
    rw [this]; rfl
  have hdom : (caller r.2.1 n).node.domain = sideWindow W (if (callerIndex n).2.1 then .left else .right) := by
    rw [hroot, ← hsel]; rfl
  have hT := hs.tame n hm
  rw [hdom] at hT
  refine ⟨W, _, hW, image_side hT (P202.valid_of (hs.nice.valid false) hW) (hs.nice.noPole false W hW), ?_⟩
  unfold centreOf wallTrace
  rw [h1]

theorem centred (h : Realizes r.1 r.2) : Centred r := by
  obtain ⟨w, h1, h2, -⟩ := h.central
  exact ⟨w, h1, h2⟩

/-- The central loop of the input is the central wall. -/
theorem centre_loop (h : Realizes r.1 r.2) : centreOf r = (I01.gaugeLoop .marks r.1.2.1.1).trace := by
  obtain ⟨w, h1, -, h3⟩ := h.central
  have e : centreOf r = w.loop.trace := by
    unfold centreOf wallTrace
    rw [show comparisonWalls (signs r) r.2.1.1.2.2.1 = some w from h1]
  rw [e, h3]
  exact (P38.loop_map_trace _ _).symm

/-- Positive visits are fresh callers of kind 0. -/
theorem whole {V : S12.Address → Visit} (hV : IsTour r.2 V) : ∀ a, (V a).positive = true →
    (caller r.2.1 (V a).caller).kind = 0 ∧ cell r (V a) = region r (V a).caller ∧
      (a ≠ [] → a ≠ [0] → (V a).up = (caller r.2.1 (V a).caller).interiorSide) := by
  refine address_cases _ ?_ ?_ fun a i _ => ?_
  · exact fun _ => ⟨hV.blue.caller ▸ (hV.roots true).2.1, enters_cell hV.blue, fun h => absurd rfl h⟩
  · exact fun _ => ⟨hV.red.caller ▸ (hV.roots false).2.1, enters_cell hV.red, fun _ h => absurd rfl h⟩
  intro hp
  obtain ⟨j, -, x, -, hW⟩ := hV.children a i
  dsimp only at hW
  split_ifs at hW with c1 c2
  · obtain ⟨n, hn, hE⟩ := hW
    exact ⟨hE.caller ▸ hn.1.2.1.2 rfl, enters_cell hE, fun _ _ => by rw [hE.up, hE.caller]⟩
  · rw [hW] at hp; cases hp
  · obtain ⟨n, -, hE⟩ := hW
    rw [hE.positive] at hp; cases hp

/-- **A positive disk is a closed side of a loop of J'.** -/
theorem disk (h : Fine r) {a : S12.Address} {p : S12.PrimaryNode} (hp : K13.nodeAt r.1 a = some p) (h1 : p.2.1 = true) :
    ∃ n W t, Met r.2.1 n ∧ (caller r.2.1 n).kind = 0 ∧ Occurs (walls false (signs r)) W ∧ region r n = W.side t ∧
      Disjoint (centreOf r) (W.side t) ∧ K13.core r.1 a = closure (W.side t) ∧ (a = [] ∨ a = [0] → W.loop.trace = centreOf r) ∧
      (a ≠ [] → a ≠ [0] → K13.signOf p = (true, decide (t = .left))) := by
  have hs := h.seen
  obtain ⟨V, hV, hc⟩ := h.shown.tour
  obtain ⟨⟨p', hp', hS⟩, hcore, -⟩ := hc a
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  have hP : (V a).positive = true := (congrArg Prod.fst hS.sign).symm.trans h1
  obtain ⟨k0, hcell, hup⟩ := whole hV a hP
  have hm := visit_met hV a
  obtain ⟨-, W, t, -, -, h3, -, h5, -, h7, -, h9⟩ := region_side hs hm k0
  refine ⟨_, W, t, hm, k0, h3, h5, h5 ▸ h9, ?_, fun ha => ?_, fun a1 a2 => ?_⟩
  · rw [← h5, ← hcell]; exact hcore
  · have : ∃ b, IsRoot r.2.1 b (V a).caller := by
      rcases ha with rfl | rfl
      · exact ⟨true, hV.blue.caller ▸ hV.roots true⟩
      · exact ⟨false, hV.red.caller ▸ hV.roots false⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨W', t', g1, g2, g3⟩ := root_side hs hb (centred h.shown)
    obtain ⟨rfl, -⟩ := side_one hs h3 g1 (h5.symm.trans g2)
    exact g3
  · rw [hS.sign, hP, hup a1 a2, h7]

/-- One closed side, one side. -/
theorem closed_side {W : Wall} {W' : Wall} {t t' : Side} (hv : W.Valid) (hw : W'.Valid) (e : closure (W.side t) = closure (W'.side t')) :
    W.side t = W'.side t' := by
  have reg : ∀ {T A B : Set Sph}, P209.TwoSides T A B → interior (closure A) = A := fun h =>
    Subset.antisymm (P1761.interior_side h) (interior_maximal subset_closure h.openA)
  rw [← reg (P209.sides hv t), e, reg (P209.sides hw t')]

/-- **Every loop of J' but the central one is the rim of a positive disk**, not of a root. -/
theorem exists_disk (h : Fine r) {W : Wall} (hW : Occurs (walls false (signs r)) W) (hne : W.loop.trace ≠ centreOf r) :
    ∃ a p t, a ≠ [] ∧ a ≠ [0] ∧ K13.nodeAt r.1 a = some p ∧ K13.signOf p = (true, decide (t = .left)) ∧ K13.core r.1 a = closure (W.side t) ∧
      Disjoint (centreOf r) (W.side t) := by
  have hS := h.seen.nice.valid false
  have hv := P202.valid_of hS hW
  obtain ⟨w, w1, w2⟩ := h.painted
  have hW' : Occurs (walls false w.1) W := by rw [w1]; exact hW
  obtain ⟨o, ho⟩ := P1827.loop_of_wall w2 hW'
  set f := I01.gaugeMap .marks r.1.2.1.1.1 with hf
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f r.1.2.1.1.1.1.2
  have h2 : (I01.gaugeTarget .marks r.1.2.1.1.1).2 = ST3.mapCollection f r.1.2.1.1.1.1.2 := by simp [I01.gaugeTarget, hf, I01.gaugeMap]
  have hF : P1767.Found r.1 := h.found
  unfold P1767.Found at hF
  rw [h2] at hF
  have h4 := P189.ae_counting.1 hF (e o)
  rw [he o, ← ho] at h4
  obtain ⟨a, k, h5, ⟨a1, a2, p, hp, hp1, -, -⟩, h7⟩ := h4 (by rw [← centre_loop h.shown]; exact hne)
  rw [P1767.sideCode_eq] at h7
  obtain ⟨b, hb⟩ := P1761.side_of_wall hv (q := TopologicalSpace.denseSeq ST1.Sphere k) h5
  obtain ⟨u, hu⟩ : ∃ u, connectedComponentIn W.loop.traceᶜ (TopologicalSpace.denseSeq ST1.Sphere k) = W.side u := by
    rw [hb]; cases b
    · exact ⟨.right, rfl⟩
    · exact ⟨.left, rfl⟩
  rw [hu] at h7
  obtain ⟨n, X, t, -, -, x1, -, x2, x3, -, x4⟩ := disk h hp hp1
  have e1 : closure (X.side t) = closure (W.side u) := by
    rw [← x3]
    have key : ∀ i, (K13.core r.1 a ∩ I01.ballUnion i).Nonempty ↔ (closure (W.side u) ∩ I01.ballUnion i).Nonempty := fun i =>
      decide_eq_decide.1 (congrFun h7 i)
    have hcl : IsClosed (K13.core r.1 a) := by rw [x3]; exact isClosed_closure
    exact (P1761.closed_of_places isClosed_closure key).antisymm (P1761.closed_of_places hcl fun i => (key i).symm)
  obtain ⟨rfl, rfl⟩ := side_one h.seen x1 hW (closed_side (P202.valid_of hS x1) hv e1)
  exact ⟨a, p, t, a1, a2, hp, x4 a1 a2, x3, x2⟩

end CriticalFK.P1551
#print axioms CriticalFK.P1551.exists_disk
