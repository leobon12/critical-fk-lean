import CriticalFK.P2151Plan
import CriticalFK.P1883Zero
import CriticalFK.P1926Limit

/-! P2172: `P2151.Gap4` (`P865.Links` for stable codes in normal form). One late realization is enough (`P1629.common_all`). There every slice has an inner slot
(`P1343.ring_grows`), and a slot on the rim of a caller of the chart always meets a consumer below this caller (`consumed`): follow the chain of the caller. A
sweep or a bridge consumes what it removes, a ring consumes the active slot by the slice which holds the root, the rest of what a jump removes lies on the rim of
the next child, which is a caller of the chart (`P1926.closed_ev`). No slot is lost, so nothing has to be counted. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2172
open I01 S08 P873 P865 P1302 P1597
open P1649 (mem_sideLabels mem_boundary valid_state target_state)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A consumer below the caller `n` sees the slot `v`. -/
def Eaten (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : S12.Address) (v : ℕ) : Prop :=
  ∃ (i : ℕ) (r : MosaicRequest) (y b : ℕ), (reqs c)[i]? = some r ∧ ¬ IsCentral r ∧ Under n r.address ∧ (y = 0 ∨ y = 1) ∧
    (v,b) ∈ chartInterface x P c.key.requests m (i,false,y)

theorem Eaten.up {n n' : S12.Address} {v : ℕ} (h : Eaten c x P m n' v) (hu : Under n n') : Eaten c x P m n v :=
  let ⟨i, r, y, b, h1, h2, h3, h4⟩ := h
  ⟨i, r, y, b, h1, h2, hu.trans h3, h4⟩

/-- A slot of the boundary which is not the target and not in `E` is in one of the two lists. -/
theorem fresh_mem {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {E : List ℕ} {v : ℕ} (hv : v ∈ z.disk.boundary)
    (ht : v ≠ z.frame.target) (hE : v ∉ E) : ∃ y b, (y = 0 ∨ y = 1) ∧ (v,b) ∈ ((z.freshSides E)[y]?).getD [] := by
  have key : ∀ s, (∃ b, (v,b) ∈ sideLabels z.frame s) → ∃ y b, (y = 0 ∨ y = 1) ∧ (v,b) ∈ ((z.freshSides E)[y]?).getD [] := by
    rintro s ⟨b, hb⟩
    have hf : (v,b) ∈ (sideLabels z.frame s).filter fun a => a.1 ∉ E := List.mem_filter.2 ⟨hb, by simpa using hE⟩
    cases s
    · exact ⟨0, b, .inl rfl, hf⟩
    · exact ⟨1, b, .inr rfl, hf⟩
  rcases (mem_boundary hz).1 hv with h | h | ⟨s, k, h⟩
  · exact key .left ⟨0, mem_sideLabels.2 (.inl ⟨rfl, h⟩)⟩
  · exact absurd h ht
  · exact key s ⟨_, mem_sideLabels.2 (.inr ⟨k, Nat.add_sub_cancel' (List.getElem?_eq_some_iff.1 h).1.le, h⟩)⟩

/-- A terminal sees all slots of its disk. -/
theorem stop_eats {i : ℕ} {n : S12.Address} {t : MosaicTime} (hi : (reqs c)[i]? = some (.terminal n t)) {z}
    (hz : mosaicState x n (requestStep x P (reqs c) m n t) = some z) (hv : z.Valid) {v : ℕ} (h : v ∈ z.disk.boundary) : Eaten c x P m n v := by
  have ha : (readMosaicPiece x P (reqs c) m i (.terminal n t)).after = some z := hz
  suffices h1 : ∃ y b, (y = 0 ∨ y = 1) ∧ (v,b) ∈ (((readMosaicPiece x P (reqs c) m i (.terminal n t)).inputs)[y]?).getD [] by
    obtain ⟨y, b, hy, hb⟩ := h1
    exact ⟨i, _, y, b, hi, (by rintro ⟨_, _, h⟩; cases h), .refl, hy, by rw [P1647.interface_eq x P hi]; exact hb⟩
  have idx : ∀ {l : List ℕ}, v ∈ l → ∃ b, (v, b) ∈ l.zipIdx := fun h => by
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 h
    exact ⟨b, List.mk_mem_zipIdx_iff_getElem?.2 hb⟩
  unfold MosaicPiece.inputs
  rw [request_eq]
  simp only [ha]
  split_ifs
  · obtain ⟨b, hb⟩ := idx h
    exact ⟨0, b, .inl rfl, hb⟩
  · have left : v ∈ z.frame.active :: z.frame.left.reverse ++ [z.frame.target] → ∃ y b, (y = 0 ∨ y = 1) ∧
        (v,b) ∈ (([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[y]?).getD [] := fun h => by
      obtain ⟨b, hb⟩ := idx h
      exact ⟨0, b, .inl rfl, hb⟩
    rcases (mem_boundary hv).1 h with h | h | ⟨s, k, h⟩
    · exact left (by simp [h])
    · exact left (by simp [h])
    · cases s with
      | left =>
        have := List.mem_of_getElem? h
        exact left (by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse]
          exact .inr (.inl this))
      | right => exact ⟨1, _, .inr rfl, mem_sideLabels.2 (.inr ⟨k, Nat.add_sub_cancel' (List.getElem?_eq_some_iff.1 h).1.le, h⟩)⟩

/-- A jump which holds the root consumes what goes neither to the survivor nor to the child. -/
theorem jump_eats {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) {z e}
    (hb : (readMosaicPiece x P (reqs c) m i r).before = some z) (he : (readMosaicPiece x P (reqs c) m i r).events = [e])
    (hroot : (readMosaicPiece x P (reqs c) m i r).holdsRoot) (hz : z.Valid) {v : ℕ} (hv : v ∈ z.disk.boundary) (ht : v ≠ z.frame.target)
    (h : v ∉ e.after.disk.boundary ++ e.child.boundary) : Eaten c x P m r.address v := by
  obtain ⟨y, b, hy, h1⟩ := fresh_mem hz hv ht h
  suffices h2 : ∃ b, (v,b) ∈ (((readMosaicPiece x P (reqs c) m i r).inputs)[y]?).getD [] by
    obtain ⟨b, h2⟩ := h2
    refine ⟨i, r, y, b, hi, ?_, .refl, hy, by rw [P1647.interface_eq x P hi]; exact h2⟩
    rintro ⟨_, _, rfl⟩; cases hr
  have ring : isRing r = true → ∃ b, (v,b) ∈ (((readMosaicPiece x P (reqs c) m i r).inputs)[y]?).getD [] := fun hg => by
    have e1 : (readMosaicPiece x P (reqs c) m i r).inputs = z.freshSides (e.after.disk.boundary ++ e.child.boundary) := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hg <;>
        (unfold MosaicPiece.inputs; rw [request_eq, hb, he]; exact ite_eq_left hroot)
    exact ⟨b, by rw [e1]; exact h1⟩
  cases r with
  | bridge a ε =>
    have e1 : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).inputs =
        (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, hb, he]; rfl
    refine ⟨0, ?_⟩
    rw [e1]
    rcases hy with rfl | rfl <;> exact List.mem_map.2 ⟨_, h1, rfl⟩
  | face => exact ring rfl
  | chunk => exact ring rfl
  | _ => cases hr

/-- What is used of the sample. -/
structure Fit (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  real : c.Realized x P m
  closed : P1751.Closed c P m x
  live : ∀ n ∈ callers c, 0 < (mosaicTrace x n).length

theorem caller_some (hx : c.Realized x P m) {n : S12.Address} (hn : n ∈ callers c) : ∃ d, mosaicCaller x n = some d := by
  obtain ⟨r, hr, hu⟩ := mem_callers.1 hn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨d, hd⟩ := P1926.caller_valid ((adm_of hx.1).valid i r hi)
  exact (under_some hu hd).imp fun _ h => h.1

/-- The disk behind a jump is a caller of the chart. -/
theorem behind (H : Fit c x P m) {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) {e}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P (reqs c) m i r).first]? = some e) :
    ∃ s d, child r.address s ∈ callers c ∧ mosaicCaller x (child r.address s) = some d ∧ d.disk = e.child := by
  have h1 := H.closed.2 _ (piece_mem hi) (by rw [request_eq]; exact hr)
  rw [request_eq] at h1
  obtain ⟨b, hb, h2⟩ := List.mem_filterMap.1 h1
  split_ifs at h2 with h3
  obtain ⟨h4, h5, h6⟩ := h3
  obtain ⟨s, rfl⟩ : ∃ s, b = child r.address s := by
    have h7 := List.dropLast_append_getLast h4
    rw [h6] at h7
    unfold child
    split_ifs with h8
    · rw [h8, List.nil_append] at h7
      refine ⟨b.getLast h4 - 1, ?_⟩
      have h9 : b.getLast h4 ≠ 0 := fun h => h5 (by rw [← h7, h])
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h9), h7]
    · exact ⟨_, h7.symm⟩
  obtain ⟨d, hd⟩ := caller_some H.real hb
  obtain ⟨l, e', q1, q2, q3⟩ := childStep_child hd
  cases Option.some.inj (q1.symm.trans h2)
  cases Option.some.inj (q2.symm.trans he)
  exact ⟨s, d, hb, hd, q3⟩

/-- **Along the chain of a caller** a slot of its rim stays on the boundary or meets a consumer. -/
theorem chain_eats (H : Fit c x P m) {n : S12.Address} (hn : n ∈ callers c) {d} (hd : mosaicCaller x n = some d)
    (ih : ∀ s, child n s ∈ callers c → ∀ d', mosaicCaller x (child n s) = some d' → ∀ v ∈ d'.disk.boundary, Eaten c x P m (child n s) v)
    {v : ℕ} (hv : v ∈ d.disk.boundary) {t : MosaicTime} {S J : List ℕ} (h : Chained (reqs c) n t S J) :
    Eaten c x P m n v ∨ ∃ z, mosaicState x n (requestStep x P (reqs c) m n t) = some z ∧ v ∈ z.disk.boundary := by
  have A := adm_of H.real.1
  have h0 := H.live n hn
  have hs0 := P874.requestState_zero hd
  have tgt : ∀ {l z l' w}, mosaicState x n l = some z → mosaicState x n l' = some w → w.frame.target ∈ w.disk.boundary ∧ w.frame.target = z.frame.target :=
    fun hz hw => ⟨(mem_boundary (valid_state hd h0 hw)).2 (.inr (.inl rfl)), (target_state hd hs0 hw).trans (target_state hd hs0 hz).symm⟩
  induction h with
  | nil => exact .inr ⟨_, hs0, hv⟩
  | @sweep t u S J i h hi ih' =>
    rcases ih' with h1 | ⟨z, hz, hvz⟩
    · exact .inl h1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.2.1
    have hw : mosaicState x n (requestStep x P (reqs c) m n u) = some w := hw
    by_cases hvw : v ∈ w.disk.boundary
    · exact .inr ⟨w, hw, hvw⟩
    obtain ⟨g1, g2⟩ := tgt hz hw
    obtain ⟨y, b, hy, hb⟩ := fresh_mem (valid_state hd h0 hz) hvz (fun h => hvw (by rw [h, ← g2]; exact g1)) hvw
    exact .inl ⟨i, _, y, b, hi, (by rintro ⟨_, _, h⟩; cases h), .refl, hy, by rw [P1684.sweep_get hi y hz hw]; exact hb⟩
  | @jump S J i r h hi hr ha ih' =>
    subst ha
    rcases ih' with h1 | ⟨z, hz, hvz⟩
    · exact .inl h1
    obtain ⟨z', e, k1, k2, k3, k4, k5⟩ := P1647.jump_read hi hr (A.valid i r hi)
    have e1 : requestStep x P (reqs c) m r.address (.beforeJump i) = (readMosaicPiece x P (reqs c) m i r).first := by simp [requestStep, k1]
    have e2 : requestStep x P (reqs c) m r.address (.afterJump i) = (readMosaicPiece x P (reqs c) m i r).first + 1 := by simp [requestStep, k1]
    rw [e1] at hz
    cases hz.symm.trans k2
    obtain ⟨-, -, -, -, -, hw⟩ := P872.step_data hd k3
    by_cases hva : v ∈ e.after.disk.boundary
    · exact .inr ⟨_, by rw [e2]; exact hw, hva⟩
    left
    by_cases hvc : v ∈ e.child.boundary
    · obtain ⟨s, d', q1, q2, q3⟩ := behind H hi hr k3
      exact (ih s q1 d' q2 v (q3 ▸ hvc)).up (.single ⟨s, rfl⟩)
    obtain ⟨g1, g2⟩ := tgt hz hw
    have hvt : v ≠ z.frame.target := fun h => hva (by rw [h, ← g2]; exact g1)
    have hout : v ∉ e.after.disk.boundary ++ e.child.boundary := fun h => (List.mem_append.1 h).elim hva hvc
    by_cases hg : isRing r = true
    · obtain ⟨j, -, s, l1, l2, l3, l4, l5⟩ := P1883.root_slice H.real (mem_rings.2 ⟨r, hi, hg, rfl⟩)
      obtain ⟨z2, e2, -, p2, p3, p4, p5⟩ := P1647.jump_read l1 l3 (A.valid j s l1)
      rw [firstAt_eq l1, firstAt_eq hi] at l4
      rw [l4, l2] at p2 p3
      cases hz.symm.trans p2
      cases k3.symm.trans p3
      rw [← l2]
      exact jump_eats l1 l3 p4 p5 l5 (valid_state hd h0 hz) hvz hvt hout
    · refine jump_eats hi hr k4 k5 ?_ (valid_state hd h0 hz) hvz hvt hout
      unfold MosaicPiece.holdsRoot
      rw [request_eq]
      cases r <;> trivial

/-- **No slot is lost.** -/
theorem consumed (H : Fit c x P m) (hc : Chains c) : ∀ (k : ℕ) {n : S12.Address}, n ∈ callers c → ((callers c).map List.length).sum < n.length + k →
    ∀ {d}, mosaicCaller x n = some d → ∀ v ∈ d.disk.boundary, Eaten c x P m n v := by
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have := List.single_le_sum (l := (callers c).map List.length) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hn)
    omega
  | succ k ih =>
    intro n hn hk d hd v hv
    obtain ⟨t, ht⟩ := H.closed.1 n hn
    obtain ⟨S, J, i, t, hi, hC⟩ := hc n ⟨_, ht, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
    rcases chain_eats H hn hd (fun s hs d' hd' v hv => ih hs (by rw [child_length]; omega) hd' v hv) hv hC with h | ⟨z, hz, h⟩
    · exact h
    · exact stop_eats hi hz (valid_state hd (H.live n hn) hz) h

/-- **Links from one sample** where every slice of a ring has an inner slot. -/
theorem links_fit (H : Fit c x P m) (hc : Chains c) (hin : ∀ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r → isRing r = true →
    0 < (P880.chunkSlots (readMosaicPiece x P (reqs c) m i r) false).length) : Links c := by
  intro i r hi hr
  left
  have A := adm_of H.real.1
  have hj := (ring_jump hr).1
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (hin i r hi hr)
  have hv' : v ∈ P875.sliceLabels (readMosaicPiece x P (reqs c) m i r) false := hv
  obtain ⟨d, l, z, e, side, runs, hd, hz, he, hs, hl, -, hp, -⟩ := P1343.ring_data hr (A.valid i r hi)
  obtain ⟨z', hz', hpe, -⟩ := P872.step_data hd he
  cases hz.symm.trans hz'
  have hvc : v ∈ e.child.boundary := by
    have h1 := P1685.slice_mem.1 hv'
    rw [hp] at h1
    obtain ⟨k, -, -, a3, a4⟩ := h1
    exact (P1343.label_sits hpe hs a4).2.1 a3
  obtain ⟨s, d', q1, q2, q3⟩ := behind H hi hj (by rw [hl]; exact he)
  obtain ⟨i', r', y, b, b1, b2, b3, b4, b5⟩ := consumed H hc (((callers c).map List.length).sum + 1) q1 (by omega) q2 v (q3 ▸ hvc)
  obtain ⟨⟨w, a⟩, ha, rfl⟩ := List.mem_map.1 hv
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (A.valid i r hi).2.2.1
  refine ⟨s, i', r', y, b1, b2, b3, fun x' P' m' hx' => P1629.common_all H.real (List.getElem?_eq_some_iff.1 hi).1 (List.getElem?_eq_some_iff.1 b1).1
    (.inr rfl) b4 ⟨a, b, w, ?_, b5⟩ hx'⟩
  rw [P1647.interface_eq x P hi]
  have e1 : (readMosaicPiece x P (reqs c) m i r).outputs[1]? = some ((readMosaicPiece x P (reqs c) m i r).panel.interface
      (readMosaicPiece x P (reqs c) m i r).outerStart (readMosaicPiece x P (reqs c) m i r).outerStop false) := by
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.outputs; rw [request_eq]; simp only [hw']; rfl)
  simp only [ite_true, e1, Option.getD_some]
  exact ha

/-! ### The late sample -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The callers of the chart have steps from some size on. -/
theorem live_callers (g : P1374.Base p ω) (hG : ∀ A, P1160.Good (P1160.val (p.limit ω) A)) (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∀ᶠ j in atTop, ∀ n ∈ callers c, 0 < (mosaicTrace (p.finite j ω) n).length := by
  have key : ∀ᶠ j in atTop, ∀ n : {n // n ∈ callers c}, 0 < (mosaicTrace (p.finite j ω) n.1).length := by
    refine eventually_all.2 fun ⟨n, hn⟩ => ?_
    obtain ⟨a, v, hv, hf⟩ := P1926.follow_caller g hn h
    have hlife : 0 < (P1153.life v).toReal := ENNReal.toReal_pos (P1160.node_good hG hv).life_pos.ne' (P1160.node_good hG hv).life_top
    filter_upwards [hf, (P1153.node_parts g.scale hv (g.node a) (g.life a v hv)).2.1.eventually (lt_mem_nhds hlife)] with j h1 h2
    rw [P1374.trace_same h1]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at h2
    simp at h2
  exact key.mono fun j h n hn => h ⟨n, hn⟩

/-- **`P2151.Gap4`.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2151.Gap4 := by
  intro Ω _ _ y hy
  obtain ⟨hk, hm⟩ := P1821.parts hy
  have hp : P1630.Extr y.primary := by
    rcases hk with h | ⟨n, h⟩
    · exact .inl ⟨h, hm⟩
    · exact .inr ⟨n, h, hm⟩
  have pp := hp.prob
  have sf := P599.marks_sfinite
  have mt : Measurable fun ω => (y.primary.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hty := P1514.typical_ae hT hF hk hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hty, P1160.quiet_ae mt (hty.mono fun ω h => h.2),
    Measure.quasiMeasurePreserving_fst.ae (hp.mesh.mono fun ω h => h.2.2.2.2)] with z a1 a2 a3 c bound hz hq _
  have hR : ∀ᶠ j in atTop, c.Realized (y.primary.finite j z.1) (y.primary.scale j) z.2 := (hz : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have hin : ∀ᶠ j in atTop, ∀ i : Fin (reqs c).length, isRing (reqs c)[i] = true →
      0 < (P880.chunkSlots (readMosaicPiece (y.primary.finite j z.1) (y.primary.scale j) (reqs c) z.2 i (reqs c)[i]) false).length := by
    refine eventually_all.2 fun i => ?_
    by_cases hr : isRing (reqs c)[i] = true
    · exact (P1343.ring_grows a1.1 a3 hr (hR.mono fun j hj => (adm_of hj.1).valid i _ (List.getElem?_eq_getElem i.2)) 0).mono fun j h _ => h
    · exact .of_forall fun j h => absurd h hr
  obtain ⟨j, h1, h2, h3, h4⟩ := (hR.and ((P1926.closed_ev a1.1 a1.2 a2 c).and ((live_callers a1.1 a1.2 hR.frequently).and hin))).exists
  refine links_fit ⟨h1, h2 h1, h3⟩ hq.chainsQ (fun i r hi hr => ?_)
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  exact h4 ⟨i, hl⟩ hr

end CriticalFK.P2172
#print axioms CriticalFK.P2172.Gap4_of
