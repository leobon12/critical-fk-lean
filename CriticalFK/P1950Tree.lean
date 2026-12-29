import CriticalFK.P1950Child
import CriticalFK.P1855Geo

/-! P1950: **the parity of the positive callers above a disk is the class modulo 4 of its mean** (`disk_colour`, deterministic). One step (`step_mean`): a
fresh negative child has the class of its parent, a positive child the other one, by `mean_inside` and the clauses of `Kids`; a visit which goes on keeps its
caller. Then induction over the addresses. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1950
open S10 S11 P223 P227 P231 K13 P1832 P1853 P1864 P1855
open P705 (Zero4 datum_even zero4_int)

variable {r : Tour} {V : S12.Address → Visit}

/-- The field of a caller is a lift of J', restricted to the caller. -/
theorem field_lift (hs : Seen r) {n : ℕ} (hn : Met r.2.1 n) : ∃ h : PlaneField, IsRealLift (signs r) h ∧
    (caller r.2.1 n).node.field = restrictField (caller r.2.1 n).node.domain h :=
  slot_lift (b := baseOf r.2) (s := 0) hs.nice.lift hn.1

/-- **The mean of a piece which is a caller.** -/
theorem piece_mean (hs : Seen r) (hk : Kids r) {n n' k j : ℕ} (hn : Met r.2.1 n) (hn' : Met r.2.1 n') {x : S05.PinchDisk S05.D}
    (hx : (branchOf r.2.1 n k).exploration.offspring j = some x) (e : region r n' = (quantum r.2.1 n).embed '' (x.chart '' Metric.ball 0 1)) :
    ∃ m : ℤ, mean r n' = S44.cutConst (mean r n) x + m * (4 * heightGap) := by
  have g := hk.node n k hn
  have hf : MoT.Conf x.chart dWin dWin := by
    obtain ⟨y, h2, rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 _ (S44.signedExploration (mean r n) (source r.2.1 n) (target r.2.1 n k) (scal r n)).geometry j).map
      (S05.pinchChild 2 (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k) (S44.signedExploration (mean r n) (source r.2.1 n) (target r.2.1 n k) (scal r n)).geometry) = some x from hx)
    exact (P231.raw_conf g.marks g.sound.fin h2).1
  have t := hs.tame n hn
  have t' := hs.tame n' hn'
  have hsub : region r n' ⊆ region r n := by
    rw [e]
    refine image_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_D.2 (P88.mem_disk.1 (hf.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))))
  have hD : (caller r.2.1 n').node.domain ≤ (caller r.2.1 n).node.domain := domain_sub t' t hsub
  obtain ⟨h1, a1, b1⟩ := field_lift hs hn
  obtain ⟨h2, a2, b2⟩ := field_lift hs hn'
  obtain ⟨m, hm⟩ := lifts_on (U := ⊤) (D := (caller r.2.1 n').node.domain) le_top (J := signs r) (J' := signs r) rfl a1 a2
  refine ⟨m, ?_⟩
  refine mean_inside t.fits t'.fits hf e hD le_rfl le_rfl (hk.read n hn) (hk.read n' hn') ?_ (hk.kid n k hn j x hx) (hk.own n' hn')
  rw [b1, b2, MoT.S03S2.rest_rest le_rfl le_top, MoT.S03S2.rest_rest hD le_top]
  exact hm

/-- The sign of a piece is the sign of its jump. -/
theorem piece_sign (hk : Kids r) {n k j : ℕ} (hn : Met r.2.1 n) {x : S05.PinchDisk S05.D} {t : ℝ≥0} {s : S07.Side}
    (hx : (branchOf r.2.1 n k).exploration.offspring j = some x) (ht : x.time = t) (hs : x.side = S07.toBool s) :
    x.positive = true ↔ 0 < S07.sideJump (S07.branchPath (branchOf r.2.1 n k)) s t := by
  obtain ⟨a, a1, -, -, a4⟩ := (hk.node n k hn).matched.1 j x hx
  have : a = s := by
    rw [hs] at a1
    revert a1; cases a <;> cases s <;> simp [S07.toBool]
  subst this
  rw [← ht]; exact a4

/-- The colour of a child. -/
theorem blue_kid (v : Input) (a : S12.Address) (i : ℕ) : P598.blueAt v (kid a i) = (P598.blueAt v a != P598.posAt v (kid a i)) := by
  by_cases ha : a = []
  · subst ha
    have : kid [] i = [i + 1] := by simp [kid, below']
    rw [this]
    simp [P598.blueAt, P598.walkBlue]
  · rw [kid_of ha, P598.blueAt_append v ha]
    simp [P598.walkBlue]

/-- What is carried along the addresses. -/
structure Coloured (r : Tour) (V : S12.Address → Visit) (a : S12.Address) : Prop where
  met : Met r.2.1 (V a).caller
  colour : ∃ z : ℤ, mean r (V a).caller = (2 * z : ℤ) * heightGap ∧ (P598.blueAt r.1 a = true ↔ Even z)
  whole : (V a).positive = true → (caller r.2.1 (V a).caller).kind = 0 ∧ cell r (V a) = region r (V a).caller

theorem root_mean (hs : Seen r) {n : ℕ} (hn : Met r.2.1 n) (h0 : (caller r.2.1 n).kind = 0) : ∃ W t, WallParity false W ∧ Occurs (walls false (signs r)) W ∧
    region r n = W.side t ∧ Disjoint (centreOf r) (W.side t) ∧ mean r n = W.datum t := by
  obtain ⟨-, W, t, -, h2, h3, -, h5, h6, -, -, h9⟩ := region_side hs hn h0
  refine ⟨W, t, h2, h3, h5, h5 ▸ h9, ?_⟩
  unfold mean
  rw [h6]
  show W.datum t / heightGap * heightGap = _
  exact div_mul_cancel₀ _ P705.heightGap_pos.ne'

theorem coloured_root (hs : Seen r) {a : S12.Address} {b : Bool} (hb : P598.blueAt r.1 a = b) (hR : IsRoot r.2.1 b (rootCaller r.2.1 b)) {p : Bool}
    (hE : (V a).Enters r.2.1 (rootCaller r.2.1 b) true p r.2.2) : Coloured r V a := by
  have hm : Met r.2.1 (V a).caller := hE.caller ▸ hR.1
  refine ⟨hm, ?_, fun _ => ⟨hE.caller ▸ hR.2.1, enters_cell hE⟩⟩
  rw [hE.caller, hb]
  obtain ⟨W, t, h1, -, -, -, h5⟩ := root_mean hs hR.1 hR.2.1
  obtain ⟨z, hz⟩ := datum_even h1 t
  refine ⟨z, h5.trans hz, hR.2.2.2.symm.trans ?_⟩
  have e : (∃ k : ℤ, (caller r.2.1 (rootCaller r.2.1 b)).node.mean = 4 * k) ↔ Zero4 (mean r (rootCaller r.2.1 b)) := by
    refine exists_congr fun k => ?_
    unfold mean
    exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ P705.heightGap_pos.ne' h⟩
  rw [e, h5, hz, zero4_int, Int.even_iff]; omega

theorem coloured (hs : Seen r) (hk : Kids r) (hV : IsTour r.2 V) (hp : ∀ a, P598.posAt r.1 a = (V a).positive) : ∀ a, Coloured r V a := by
  refine address_cases _ ?_ ?_ fun a i ih => ?_
  · exact coloured_root hs rfl (hV.roots true) hV.blue
  · exact coloured_root hs rfl (hV.roots false) hV.red
  obtain ⟨j, -, hc⟩ := hV.children a i
  obtain ⟨hm, -⟩ := child_cell hc ih.met
  obtain ⟨z, hz, hb⟩ := ih.colour
  obtain ⟨x, hx, hW⟩ := hc
  obtain ⟨l, h1, h2, h3⟩ := P1864.component_spec hx
  have hsg := piece_sign hk ih.met h1 h2 h3
  have hbl := blue_kid r.1 a i
  rw [hp] at hbl
  dsimp only at hW
  split_ifs at hW with c1 c2
  · obtain ⟨n, hn, hE⟩ := hW
    obtain ⟨m, e⟩ := piece_mean hs hk ih.met hn.1.1 h1 hn.1.2.2
    refine ⟨hm, ?_, fun _ => ⟨hE.caller ▸ hn.1.2.1.2 rfl, enters_cell hE⟩⟩
    rw [hE.positive] at hbl
    rw [hbl, hE.caller]
    rw [S44.cutConst, ite_eq_left (hsg.2 c1), hz] at e
    have hb' : (P598.blueAt r.1 a != true) = true ↔ ¬ Even z := by
      rw [← hb]; cases P598.blueAt r.1 a <;> simp
    split_ifs at e
    · refine ⟨z - 1 + 2 * m, by rw [e]; push_cast; ring, hb'.trans ?_⟩
      rw [Int.even_iff, Int.even_iff]; omega
    · refine ⟨z + 1 + 2 * m, by rw [e]; push_cast; ring, hb'.trans ?_⟩
      rw [Int.even_iff, Int.even_iff]; omega
  · have e1 : (V (kid a i)).caller = (V a).caller := by rw [hW]
    have e2 : (V (kid a i)).positive = false := by rw [hW]
    refine ⟨hm, ⟨z, e1 ▸ hz, ?_⟩, fun h => ?_⟩
    · rw [hbl, e2, ← hb]; simp
    · rw [e2] at h; cases h
  · obtain ⟨n, hn, hE⟩ := hW
    obtain ⟨m, e⟩ := piece_mean hs hk ih.met hn.1.1 h1 hn.1.2.2
    refine ⟨hm, ?_, fun h => ?_⟩
    swap
    · rw [hE.positive] at h; cases h
    rw [hE.positive] at hbl
    rw [hbl, hE.caller]
    rw [S44.cutConst, ite_eq_right (fun h => c1 (hsg.1 h)), hz] at e
    refine ⟨z + 2 * m, by rw [e]; push_cast; ring, ?_⟩
    have hb' : (P598.blueAt r.1 a != false) = true ↔ Even z := by
      rw [← hb]; cases P598.blueAt r.1 a <;> simp
    rw [hb', Int.even_iff, Int.even_iff]; omega

/-- **The colour of a disk is read from the wall around it**, in the field J'. -/
theorem disk_colour (hs : Seen r) (hk : Kids r) (hr : Realizes r.1 r.2) {a : S12.Address} {p : S12.PrimaryNode} (hp : K13.nodeAt r.1 a = some p) (h1 : p.2.1 = true) :
    ∃ W t, Occurs (walls false (signs r)) W ∧ K13.core r.1 a = closure (W.side t) ∧ (P598.blueAt r.1 a = true ↔ Zero4 (W.datum t)) := by
  obtain ⟨V, hV, hc⟩ := hr.tour
  have hpos : ∀ a, P598.posAt r.1 a = (V a).positive := fun a => by
    obtain ⟨⟨p, hp, hS⟩, -⟩ := hc a
    have : P598.posAt r.1 a = p.2.1 := by
      unfold P598.posAt
      rw [show P598.nodeAt r.1 a = some p from hp]; rfl
    rw [this]; exact congrArg Prod.fst hS.sign
  have C := coloured hs hk hV hpos a
  have hP : (V a).positive = true := by
    obtain ⟨⟨p', hp', hS⟩, -⟩ := hc a
    obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
    rw [← h1]; exact (congrArg Prod.fst hS.sign).symm
  obtain ⟨k0, hcell⟩ := C.whole hP
  obtain ⟨W, t, h2, h3, h4, -, h5⟩ := root_mean hs C.met k0
  refine ⟨W, t, h3, ?_, ?_⟩
  · rw [← h4, ← hcell]; exact (hc a).2.1
  · obtain ⟨z, hz, hb⟩ := C.colour
    rw [hb, ← h5, hz, zero4_int, Int.even_iff]; omega

end CriticalFK.P1950
#print axioms CriticalFK.P1950.disk_colour
