import CriticalFK.P1801Walk
import CriticalFK.P1804

/-! P1883: every slot has a maker (`cover_of`). Induction on the address of the caller, inside along its chain (`chain_cov`): a new slot is an output of the
sweep, or of a slice of the ring; the slices leave no base out (`P865.ring_full`, `P865.central_full`); a bridge makes no slot (`bridge_old`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1883
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P865 (firstAt firstAt_eq request_eq adm_of isRing Adm Chained Occurs rings mem_rings)
open P965 (sideLen innerBefore arc)
open P1800 (labels port_mem)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i k v : ℕ} {n a : S12.Address} {r : MosaicRequest}

/-- The slot `v` is a label of a source interface. -/
def Cov (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (v : ℕ) : Prop :=
  ∃ s ∈ prts c, s.2.1 = true ∧ v ∈ labels x P c.key.requests m s

theorem cov_of {b : ℕ} (hk : k = 0 ∨ k = 1) (h : (v, b) ∈ chartInterface x P c.key.requests m (i, true, k)) : Cov c x P m v :=
  ⟨_, port_mem (port_lt h) true hk, rfl, List.mem_map.2 ⟨_, h, rfl⟩⟩

theorem arc_in {B : List ℕ} {f : ℕ → ℕ} {lo hi o : ℕ} (h1 : lo ≤ o) (h2 : o < hi) (h : B[f o]? = some v) : ∃ b, (v, b) ∈ (arc B f lo hi).zipIdx := by
  have : v ∈ arc B f lo hi := List.mem_map.2 ⟨o, List.mem_range'_1.2 ⟨h1, by omega⟩, by rw [h]; rfl⟩
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 this
  exact ⟨b, List.mk_mem_zipIdx_iff_getElem?.2 hb⟩

/-- A number below `f N` lies in one step of `f`. -/
theorem step_at {f : ℕ → ℕ} (h0 : f 0 = 0) {o : ℕ} : ∀ {N : ℕ}, o < f N → ∃ k < N, f k ≤ o ∧ o < f (k + 1)
  | 0, h => by omega
  | N + 1, h => by
    rcases Nat.lt_or_ge o (f N) with h1 | h1
    · obtain ⟨k, h2, h3⟩ := step_at h0 h1; exact ⟨k, by omega, h3⟩
    · exact ⟨N, Nat.lt_succ_self _, h1, h⟩

theorem back_place {R p : ℕ} (h : p < R) : ∃ o < R, (R - o) % R = p := by
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · exact ⟨0, h, by simp⟩
  · exact ⟨R - p, by omega, by rw [Nat.sub_sub_self h.le, Nat.mod_eq_of_lt h]⟩

/-! ### The central ring -/

theorem root_cov (hx : c.Realized x P m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    (∀ v ∈ pair.1.boundary, Cov c x P m v) ∧ ∀ v ∈ pair.2.boundary, Cov c x P m v := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨-, hb, hr, -⟩ := P874.central_split x hp
  obtain ⟨hl, -, hbase, -⟩ := P865.central_panel hp
  have at_ : ∀ o < palmBlue x, ∃ (j : ℕ) (t u : MosaicTime), (P865.reqs c)[j]? = some (MosaicRequest.central t u) ∧ ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ ≤ o ∧ o < ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ := by
    intro o ho
    obtain ⟨i, rfl⟩ := hbase o ho
    obtain ⟨j, hj, h⟩ := P865.central_full A hp i
    obtain ⟨t, u, hj⟩ := P865.mem_centrals.1 hj
    rw [P865.span_eq hj, Finset.mem_Ico] at h
    exact ⟨j, t, u, hj, h⟩
  have hpos : 0 < palmBlue x := by
    obtain ⟨j, hj, h⟩ := P865.central_full A hp ⟨0, hl⟩
    exact (Nat.zero_le _).trans_lt (P865.central_bound A hj h)
  constructor
  · intro v hv
    obtain ⟨o, ho⟩ := List.mem_iff_getElem?.1 hv
    have h1 := (List.getElem?_eq_some_iff.1 ho).1
    rw [P656.boundary_length, hb] at h1
    obtain ⟨j, t, u, hj, h2, h3⟩ := at_ o h1
    obtain ⟨-, -, h4, -⟩ := P1648.central_read hj (A.valid j _ hj) hp
    obtain ⟨b, h5⟩ := arc_in (f := id) h2 h3 ho
    exact cov_of (.inl rfl) (h4 ▸ h5)
  · intro v hv
    obtain ⟨p, hp'⟩ := List.mem_iff_getElem?.1 hv
    have h1 := (List.getElem?_eq_some_iff.1 hp').1
    rw [P656.boundary_length, hr] at h1
    obtain ⟨o, h2, h3⟩ := back_place h1
    obtain ⟨q, h4, h5, h6⟩ := step_at (f := innerBefore (centralPanel x)) (P1683.before_zero _) (N := palmBlue x) (o := o)
      (by rw [(P1646.Gap5_of.1 x pair hp).2 hpos]; exact h2)
    obtain ⟨j, t, u, hj, h7, h8⟩ := at_ q h4
    obtain ⟨-, -, -, h9, -⟩ := P1648.central_read hj (A.valid j _ hj) hp
    obtain ⟨b, h10⟩ := arc_in (f := fun r => (palmRed x - r) % palmRed x) ((P1648.inner_mono (centralPanel x) h7).trans h5)
      (h6.trans_le (P1648.inner_mono (centralPanel x) h8)) (v := v) (B := pair.2.boundary) (by simp only [h3]; exact hp')
    exact cov_of (.inr rfl) (h9 ▸ h10)

/-! ### The ring of a designated jump -/

theorem ring_cov (hx : c.Realized x P m) (h0 : i ∈ rings (P865.reqs c) n) {z e s runs} (hz : mosaicState x n (firstAt x P m (P865.reqs c) i) = some z)
    (he : (mosaicTrace x n)[firstAt x P m (P865.reqs c) i]? = some e) (hs : e.step = .face s runs) :
    (∀ v ∈ e.child.boundary, Cov c x P m v) ∧ ∀ v ∈ e.after.disk.boundary, v ∉ z.disk.boundary → Cov c x P m v := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨d, hd⟩ := P1118.caller_of_state hz
  obtain ⟨z', hz', hpe, hex, -, hw⟩ := step_data hd he
  cases hz.symm.trans hz'
  have hF := P1172.event_face hpe hs
  have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length]; exact hF.2.1.symm
  have hN := (P1646.Gap5_of.2 x n _ z e s runs hz he hs).2.1
  have slice : ∀ o < runs.length, ∃ j lo hi, lo ≤ o ∧ o < hi ∧ hi ≤ runs.length ∧
      (∃ ρ, ρ ∉ e.after.disk.boundary ∧ chartInterface x P c.key.requests m (j, true, 0) =
        ((((if s = .left then List.range' lo (hi - lo) else List.range' (runs.length - hi) (hi - lo)).map
          fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ e.after.disk.boundary)) ∧
      chartInterface x P c.key.requests m (j, true, 1) = (arc e.child.boundary (fun r => (runs.sum - r) % runs.sum)
        (if s = .left then innerBefore (facePanel x.2.1 z e) lo else runs.sum - innerBefore (facePanel x.2.1 z e) hi)
        (if s = .left then innerBefore (facePanel x.2.1 z e) hi else runs.sum - innerBefore (facePanel x.2.1 z e) lo)).zipIdx := by
    intro o ho
    obtain ⟨j, r, hj, h1, rfl, h3, h4, h5⟩ := P865.ring_full A h0 he hs ho
    have hv := A.valid j r hj
    obtain ⟨z1, e1, s1, runs1, g1, -, g2, g3, g4, g5, g6, -⟩ := P1648.face_read hj h1 hv
    have hf : requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump j) = firstAt x P m (P865.reqs c) i := by
      rw [← h3]; simp [requestStep, (P865.jump_step hj (P865.ring_jump h1).1 hv).1]
    have k1 := g1.1
    have k2 := g1.2
    rw [hf] at k1 k2
    cases hz.symm.trans k1
    cases he.symm.trans k2
    cases hs.symm.trans g2
    obtain ⟨o1, o2⟩ := P1514.ring_outer h1 hv (by rw [← firstAt_eq hj, h3]; exact he) hs
    exact ⟨j, _, _, o1 ▸ h4, o2 ▸ h5, g4, g5, g6⟩
  constructor
  · intro v hv
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hv
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    rw [hR] at h1
    obtain ⟨o, h2, h3⟩ := back_place h1
    have mono := fun {o o'} => P1648.inner_mono (facePanel x.2.1 z e) (o := o) (o' := o')
    obtain ⟨q, h4, h5, h6⟩ := step_at (f := innerBefore (facePanel x.2.1 z e)) (P1683.before_zero _) (N := runs.length)
      (o := if s = .left then o else runs.sum - 1 - o) (by rw [hN]; split_ifs <;> omega)
    obtain ⟨j, lo, hi, h7, h8, -, -, h9⟩ := slice q h4
    have m1 : innerBefore (facePanel x.2.1 z e) lo ≤ innerBefore (facePanel x.2.1 z e) q := mono h7
    have m2 : innerBefore (facePanel x.2.1 z e) (q + 1) ≤ innerBefore (facePanel x.2.1 z e) hi := mono h8
    obtain ⟨b, h10⟩ := arc_in (f := fun r => (runs.sum - r) % runs.sum) (v := v) (B := e.child.boundary) (o := o)
      (lo := if s = .left then innerBefore (facePanel x.2.1 z e) lo else runs.sum - innerBefore (facePanel x.2.1 z e) hi)
      (hi := if s = .left then innerBefore (facePanel x.2.1 z e) hi else runs.sum - innerBefore (facePanel x.2.1 z e) lo)
      (by split_ifs at h5 h6 ⊢ <;> omega) (by split_ifs at h5 h6 ⊢ <;> omega) (by simp only [h3]; exact hp)
    exact cov_of (.inr rfl) (h9 ▸ h10)
  · intro v hv hv'
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hv
    have hwv := valid_state hd (by have := (List.getElem?_eq_some_iff.1 he).1; omega) hw
    have h1 := (P1646.new_slots hex hpe.1.1 hwv.1 hF (P874.valid_pos hpe.1) hp).1 hv'
    obtain ⟨j, lo, hi, h7, h8, h9, ⟨ρ, -, h10⟩, -⟩ := slice (if s = .left then p + 1 else runs.length - 1 - (p + 1)) (by split_ifs <;> omega)
    have : v ∈ (if s = .left then List.range' lo (hi - lo) else List.range' (runs.length - hi) (hi - lo)).map
          fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0 := by
      refine List.mem_map.2 ⟨p + 1, ?_, by simp [hp]⟩
      split_ifs at h7 h8 ⊢ <;> exact List.mem_range'_1.2 ⟨by omega, by omega⟩
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 this
    exact cov_of (.inl rfl) (h10 ▸ List.mem_filter.2 ⟨List.mk_mem_zipIdx_iff_getElem?.2 hb, by simpa using hv⟩)

/-! ### Sweeps and bridges -/

theorem sweep_cov (hx : c.Realized x P m) {t u} (hi : (P865.reqs c)[i]? = some (.sweep n t u)) (hv : Bd x n (requestStep x P (P865.reqs c) m n u) v)
    (hv' : ¬ Bd x n (requestStep x P (P865.reqs c) m n t) v) : Cov c x P m v := by
  have hV := (adm_of hx.1).valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  have s1 : mosaicState x n (requestStep x P (P865.reqs c) m n t) = some z := hz
  have s2 : mosaicState x n (requestStep x P (P865.reqs c) m n u) = some w := hw
  have hlt : requestStep x P (P865.reqs c) m n t < requestStep x P (P865.reqs c) m n u := hV.2.2.2.2.2.1
  have hlen := P1374.state_length (by rw [s2]; rfl : (mosaicState x n (requestStep x P (P865.reqs c) m n u)).isSome)
  have H : Alive x n := P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen))
  have hn : v ∉ z.disk.boundary := fun h => hv' ⟨z, s1, h⟩
  have key : ∀ k, k = 0 ∨ k = 1 → ∀ b, (v, b) ∈ sideLabels w.frame (P1793.sd k) → Cov c x P m v := by
    intro k hk b hb
    refine cov_of (i := i) (b := b) hk ?_
    rw [P1648.port_read hi]
    have ho : (readMosaicPiece x P (P865.reqs c) m i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by
      simp only [MosaicPiece.outputs, request_eq, hz, hw]
    erw [ho]
    have : (v, b) ∈ (sideLabels w.frame (P1793.sd k)).filter fun a => a.1 ∉ z.disk.boundary := List.mem_filter.2 ⟨hb, by simpa using hn⟩
    rcases hk with rfl | rfl <;> exact this
  rcases (bd_iff H).1 hv with ⟨w', h1, h2⟩ | h | ⟨s, g, w', h1, h2⟩
  · cases s2.symm.trans h1
    exact key 0 (.inl rfl) 0 (P1649.mem_sideLabels.2 (.inl ⟨rfl, h2.symm⟩))
  · exact (hv' (((isT_iff H ⟨z, s1⟩ ⟨w, s2⟩).2 h).bd H)).elim
  · cases s2.symm.trans h1
    have h3 := (List.getElem?_eq_some_iff.1 h2).1
    cases s with
    | left => exact key 0 (.inl rfl) _ (P1649.mem_sideLabels.2 (.inr ⟨g, Nat.add_sub_cancel' h3.le, h2⟩))
    | right => exact key 1 (.inr rfl) _ (P1649.mem_sideLabels.2 (.inr ⟨g, Nat.add_sub_cancel' h3.le, h2⟩))

/-- A bridge makes no slot. -/
theorem bridge_old {l : ℕ} {e σ j} (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .bridge σ j) (hv : Bd x n (l + 1) v) : Bd x n l v := by
  have H : Alive x n := P1793.alive_step he
  obtain ⟨d, hd⟩ := H.1
  obtain ⟨z, hz, hpe, -, -, hw⟩ := step_data hd he
  obtain ⟨h1, h2, h3, h4⟩ := bridge_frame hpe hs
  rcases (bd_iff H).1 hv with ⟨w, k1, k2⟩ | h | ⟨s, g, h⟩
  · cases hw.symm.trans k1
    subst k2
    exact On.bd H ⟨z, hz, h4⟩
  · exact ((isT_iff H ⟨z, hz⟩ ⟨_, hw⟩).2 h).bd H
  · refine (h.old H (Nat.le_succ _) ⟨z, hz⟩).1.2 ?_
    rw [P965.low_succ le_rfl, P965.low_self]
    have := h.len
    refine lt_min ?_ this
    rw [sideLen_eq hz]
    rw [sideLen_eq hw] at this
    by_cases hσ : s = σ
    · subst hσ; omega
    · rwa [h3 s hσ] at this

/-! ### Chains -/

theorem ring_of_face {l : ℕ} {e s runs} (A : Adm x P (P865.reqs c) m) (hi : (P865.reqs c)[i]? = some r) (hj : r.isJump = true) (hl : firstAt x P m (P865.reqs c) i = l)
    (he : (mosaicTrace x r.address)[l]? = some e) (hs : e.step = .face s runs) : i ∈ rings (P865.reqs c) r.address := by
  refine mem_rings.2 ⟨r, hi, ?_, rfl⟩
  cases r with
  | bridge a ε =>
    obtain ⟨e', s', j, -, h2, -, h3⟩ := P865.bridge_kind (A.valid i _ hi)
    rw [← firstAt_eq hi, hl] at h3
    cases he.symm.trans h3
    cases hs.symm.trans h2
  | face => rfl
  | chunk => rfl
  | _ => cases hj

/-- **Along a chain** all slots are covered, if those of the rim are. -/
theorem chain_cov (hx : c.Realized x P m) (h0 : ∀ v, Bd x n 0 v → Cov c x P m v) {t S J} (hC : Chained (P865.reqs c) n t S J) :
    (∀ v, Bd x n (requestStep x P (P865.reqs c) m n t) v → Cov c x P m v) ∧
      ∀ k, k ∈ S ∨ k ∈ J → ∀ v, Bd x n (firstAt x P m (P865.reqs c) k) v → Cov c x P m v := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  induction hC with
  | nil => exact ⟨h0, by simp⟩
  | @sweep t u S J i _ hi ih =>
    refine ⟨fun v hv => ?_, fun k hk => ?_⟩
    · by_cases h : Bd x n (requestStep x P (P865.reqs c) m n t) v
      · exact ih.1 v h
      · exact sweep_cov hx hi hv h
    · rw [List.mem_cons, or_assoc] at hk
      rcases hk with rfl | hk
      · rw [firstAt_eq hi]; exact ih.1
      · exact ih.2 k hk
  | @jump S J i r _ hi hj ha ih =>
    subst ha
    obtain ⟨h1, e, -, h2⟩ := P865.jump_step hi hj (A.valid i r hi)
    have e1 : requestStep x P (P865.reqs c) m r.address (.beforeJump i) = firstAt x P m (P865.reqs c) i := by simp [requestStep, h1]
    have e2 : requestStep x P (P865.reqs c) m r.address (.afterJump i) = firstAt x P m (P865.reqs c) i + 1 := by simp [requestStep, h1]
    rw [e1] at ih
    rw [e2]
    refine ⟨fun v hv => ?_, fun k hk => ?_⟩
    · by_cases h : Bd x r.address (firstAt x P m (P865.reqs c) i) v
      · exact ih.1 v h
      cases hs : e.step with
      | bridge σ j => exact (h (bridge_old h2 hs hv)).elim
      | face s runs =>
        obtain ⟨d, hd⟩ := (P1793.alive_step h2).1
        obtain ⟨z, hz, -, -, -, hw⟩ := step_data hd h2
        obtain ⟨w, k1, k2⟩ := hv
        cases hw.symm.trans k1
        exact (ring_cov hx (ring_of_face A hi hj rfl h2 hs) hz h2 hs).2 v k2 fun h' => h ⟨z, hz, h'⟩
    · rw [List.mem_cons, or_left_comm] at hk
      rcases hk with rfl | hk
      · exact ih.1
      · exact ih.2 k hk

/-! ### All callers -/

theorem bd_zero (h : Bd x n 0 v) : v ∈ rim x n := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨d, hd⟩ := P1118.caller_of_state hz
  cases hz.symm.trans (P874.requestState_zero hd)
  rw [P1804.rim_eq hd]; exact h

theorem rim_cov (hC : P865.Chains c) (hx : c.Realized x P m) : ∀ (N : ℕ) (a : S12.Address), a.length ≤ N → a = [] ∨ Occurs (P865.reqs c) a → ∀ v ∈ rim x a, Cov c x P m v := by
  intro N
  induction N with
  | zero =>
    intro a ha _ v hv
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 ha)
    obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim hv
    obtain ⟨pair, hp⟩ := P865.cut_of hd
    obtain ⟨c1, c2, k1, k2, -⟩ := P1648.root_disks hp
    cases hd.symm.trans k1
    exact (root_cov hx hp).1 v (k2 ▸ hm)
  | succ N ih =>
    intro a ha hO v hv
    rcases List.eq_nil_or_concat a with rfl | ⟨b, l, rfl⟩
    · exact ih [] (Nat.zero_le _) hO v hv
    rw [List.concat_eq_append] at *
    obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim hv
    rcases P1805.next_cases b l with ⟨rfl, rfl⟩ | ⟨s, hs⟩
    · obtain ⟨pair, hp⟩ := P865.cut_of hd
      obtain ⟨c1, c2, -, -, k1, k2⟩ := P1648.root_disks hp
      cases hd.symm.trans k1
      exact (root_cov hx hp).2 v (k2 ▸ hm)
    rw [hs] at hd hO hv
    have hO : Occurs (P865.reqs c) (child b s) := hO.resolve_left (P1804.child_nil b s)
    have hb : Occurs (P865.reqs c) b := hO.up (.single ⟨s, rfl⟩)
    have A : Adm x P (P865.reqs c) m := adm_of hx.1
    obtain ⟨_, _, i1, t1, hi1, -⟩ := hC _ hO
    obtain ⟨S, J, hS⟩ := hC b hb
    obtain ⟨e, c0, hc0, he, hde, h1, h2, -⟩ := P1514.birth_data hd
    obtain ⟨j, hj, hjl⟩ := P865.birth_step A hi1 hS (l := birthStep x b s) (h1 ▸ h2)
    obtain ⟨_, _, -, hch⟩ := hS
    have H : Alive x b := P1793.alive_step he
    have h3 := (chain_cov hx (fun v hv => ih b (by simp at ha; omega) (.inr hb) v (bd_zero hv)) hch).2 j (.inr hj)
    rw [hjl] at h3
    obtain ⟨r, hr, hju, rfl⟩ := (P865.chain_ledger A.toFine hch).2.2.2.2.1 j hj
    cases hst : e.step with
    | bridge σ k =>
      obtain ⟨e', he', -, -, h4⟩ := child_rel H ⟨d, hd⟩
      cases he.symm.trans he'
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
      exact h3 v ((((h4 σ k hst).2.2.2 p v).1 ⟨d, hd, hp⟩).2.bd H)
    | face σ runs =>
      obtain ⟨z, hz, -⟩ := step_data hc0 he
      refine (ring_cov hx (ring_of_face A hr hju hjl he hst) (z := z) (e := e) ?_ ?_ hst).1 v (hde ▸ hm)
      · rw [hjl]; exact hz
      · rw [hjl]; exact he

/-- **Every slot has a maker.** -/
theorem cover_of (hN : P1629.Normal c) : Cover c where
  ops := by
    intro x P m hx i r n hi ha hr v hv
    have hO : Occurs (P865.reqs c) n := ha ▸ P1800.occurs_moves hi (P1800.moves_central hr)
    obtain ⟨S, J, hS, h1, h2, h3⟩ := hN.form.chains _ hO
    have rc := fun v hv => rim_cov hN.chains hx _ n le_rfl (.inr hO) v (bd_zero hv)
    rcases P1800.in_chain hN.form hS h1 h2 h3 hi hr ha with ⟨k, hk, e⟩ | ⟨_, t, -, hch, e⟩ <;> rw [e _ _ _ hx] at hv
    · obtain ⟨_, _, -, hch⟩ := hS
      exact (chain_cov hx rc hch).2 k hk v hv
    · exact (chain_cov hx rc hch).1 v hv
  rims := fun x P m hx a ha v hv => rim_cov hN.chains hx _ a le_rfl (P1800.known_cases ha) v hv

end CriticalFK.P1883
#print axioms CriticalFK.P1883.cover_of
