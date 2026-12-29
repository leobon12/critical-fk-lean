import CriticalFK.P2270Ring
import CriticalFK.P2263
import CriticalFK.P2254Step

/-! P2270, part 5: a caller which is not the caller where the labels S were created sees none of them, or it has them on its rim (`RimSeen`). The case distinctions are those of `P2263Reach` and
`P2254Chain`; there the rim is only kept for a piece which starts with its caller. Then `partner_deep`: the partner slot of a requested bridge lies deep inside of the interface which created it. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P1648 (Eater rimB rimB_eq jump_named jump_vl)
open P873 (IsCentral)
open P2254 (lw Wn Ext Runs ext_sweep)
open P2263 (Sure Mine Rimmed)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- A piece at the caller n sees nothing of S, or S stands on the rim of n. -/
def RimSeen (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop := Apart p ω h m S n t ∨ Rimmed p ω h m S n

variable {S : ℕ → List (ℕ × ℕ)} {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem of_rim (E : Sure p ω h m) (W : Eater p ω h m i' r' t') {b : S12.Address} (R : Rimmed p ω h m S b) (hu : Under b r'.address) : RimSeen p ω h m S r'.address t' :=
  .inr (R.down E hu W.get W.cen W.fre .refl)

/-- **Labels on the rim of a root.** -/
theorem root_seen (E : Sure p ω h m) (W : Eater p ω h m i' r' t') (hn : n = [] ∨ n = [0]) (R : Rimmed p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : RimSeen p ω h m S r'.address t' := by
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact of_rim E W R hu
  refine .inl ?_
  filter_upwards [hs, sit_ev (typ_of E.gen.env.set), E.gen.env.adm, trace_pos E.gen.env hN, trace_pos E.gen.env W.named] with j h1 S hA ⟨c, h2, h3⟩ ⟨c', h4, _⟩ y hy v hv hm
  have h5 := h1 v hv
  rw [rimB_eq h2] at h5
  obtain ⟨d, hd, e⟩ := mem_name h2 (P874.requestState_zero h2) h5
  obtain ⟨d', hd', e'⟩ := mem_name h4 hy hm
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  rcases nest S (births_of S (adm_of hA).unique) hN W.named with k | ⟨s, k⟩ | ⟨s, k⟩ | k
  · exact hu (k ▸ .refl)
  · exact hu (.head ⟨s, rfl⟩ k)
  · have := k.length.1
    rw [P873.child_length] at this
    rcases hn with rfl | rfl
    · simp at this
    · have hl := k.length
      simp only [List.length_cons, List.length_nil] at this
      have h0 : r'.address = [] := List.length_eq_zero_iff.1 (by omega)
      rw [h0] at hd'
      exact Set.disjoint_left.mp (roots_disjoint S) hd' hd
  · exact Set.disjoint_left.mp k hd hd'

/-- **Labels which are new at a time t of the caller n and on the boundary at this time**, seen from another caller. -/
theorem outer_seen (E : Sure p ω h m) (hn : Named (mosaicRequests h) n) {i0 : ℕ} (w0 : IsLab (mosaicRequests h) n (.last i0)) {t : MosaicTime} (V : ∀ᶠ j in atTop, vl p ω h m n (.last i0) j = stp p ω h m n t j)
    (W : Eater p ω h m i' r' t') (A : Mine p ω h m S n t) (e1 : r'.address ≠ n)
    (mem : ∀ᶠ j in atTop, ∃ c z w l, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n l = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w ∧
      l ≤ stp p ω h m n t j ∧ ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) : RimSeen p ω h m S r'.address t' := by
  have T := typ_of E.gen.env.set
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of W.get W.cen).up hu
    refine of_rim E W (b := P873.child n s) ?_ hu
    rcases order T hn (u := .last i0) (w := .birth s) w0 hoc with k | k | k
    · exact A.kid E W.get W.cen W.fre hu (.inl (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega))
    · exact A.kid E W.get W.cen W.fre hu (.inr (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega))
    · refine .none ?_
      filter_upwards [mem, k, trace_pos E.gen.env (named_of_occurs hoc), V] with j ⟨c, z, w, l, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩ h9
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h10
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.gen.env.adm, trace_pos E.gen.env W.named] with j ⟨c, z, w, l, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 h4 hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

section jump
variable (E : Sure p ω h m) {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
include E hi hj

/-- **Labels on the rim of the inside of a designated ring.** -/
theorem inner_seen (W : Eater p ω h m i' r' t')
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → Rimmed p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) : RimSeen p ω h m S r'.address t' := by
  have T := typ_of E.gen.env.set
  have hn := jump_named E.gen.env hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E.gen.env hi hj
  -- the labels are taken off by the jump
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, d ∈ At (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
    filter_upwards [mem] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rim E W (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) → Rimmed p ω h m S (P873.child r0.address s) := by
      intro k
      refine .none ?_
      filter_upwards [off, k, trace_pos E.gen.env (named_of_occurs hoc)] with j ⟨c, z, h1, h2, h3⟩ h6 ⟨c', h7, h8⟩
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hm
      obtain rfl := P656.sideNumber_injective h10
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order T hn (u := .first i0) (w := .birth s) w0 hoc with k | k | k
    · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · refine R _ (named_of_occurs hoc) ?_
      filter_upwards [k, V, trace_pos E.gen.env (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
      change _ = birthStep _ _ _ at a
      have h1 : stp p ω h m r0.address (.beforeJump i0) j = birthStep (p.finite j ω) r0.address s := by omega
      obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
      obtain ⟨z, hz, -⟩ := step_data h2 h3
      exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
    · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; omega)
  · refine .inl ?_
    filter_upwards [off, sit_ev T, E.gen.env.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases P1648.new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end jump

/-- **The partner is gone after the jump.** -/
theorem pair_gone {x : PalmSample} {c} (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} {z w e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    {s : F14.Side} {q : ℕ} (hs : e.step = .bridge s q) {v : ℕ} (hv : (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v) (hl : l < l') (hw : mosaicState x n l' = some w) :
    v ∉ w.disk.boundary := fun hm => by
  have hne := ((bridge_eats hc h0 hz he hs).2.2.2 _ _ _ hv).2 ⟨rfl, rfl⟩
  have hb : v ∈ z.disk.boundary := (mem_boundary (valid_state hc h0 hz)).2 (.inr (.inr ⟨_, _, hv⟩))
  obtain ⟨z', hz', hpe, hx, -, h1⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨d, hd, e1⟩ := slot_of hm
  have hd' := (state_anti hc (Nat.succ_le_of_lt hl) h1 hw).2 hd
  obtain ⟨f, hf, hf'⟩ := (P659.event_sub hpe).2
  have old : OldBoundary [v] z.disk := oldBoundary_of_subset hpe.1.1 (by simpa using hb)
  exact hne (List.mem_append_left _ (old_mem (oldBoundary_sub old hf hf') (by simp) ⟨d, hd', e1⟩))

/-! ### The labels of a passage -/

theorem sweep_mine (E : Sure p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) :
    Mine p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u := by
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.gen.env hi
  have W : Wn p ω h m n t u := ⟨.sweep_first hm, .sweep_last hm, G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩
  refine ⟨sweep_anch E.gen.env hi s0, fun s => ⟨-1, .inr rfl, ?_⟩⟩
  by_cases hs : s = s0
  · subst hs
    have Q := P2254.QS.sweep E.gen (G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩) s W
    refine .one (c := fun j => lw p ω h m n s u u j + 1) ⟨P2263.seen_true rfl Q.klo, P2263.seen_true rfl Q.khi, Q.len, Q.top, Q.above, Q.below⟩ ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4), P2263.lw_len]
    simp only [true_and]; rfl
  · refine .none ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)]
    exact fun h => hs h.1

theorem sweep_mem (E : Env p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) :
    ∀ᶠ j in atTop, ∃ c z w l, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n l = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ l ≤ stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
  filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
  refine ⟨c, z, w, _, h1, h3, h4, h5.le, fun v hv => ?_⟩
  rw [newLabels_eq h3 h4] at hv
  obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
  refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
  rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
  · exact .inl h9
  · exact .inr (.inr ⟨s0, k, h9⟩)

/-! ### All sources -/
section all
variable (E : Sure p ω h m) (Z : P1644.Set3 p ω m) (hC : P2262.Clean (p.limit ω)) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
include E hi hj

theorem jump_eater : Eater p ω h m i r (.beforeJump i) :=
  { get := hi, cen := (by rintro ⟨_, _, rfl⟩; cases hj), fre := (by rintro a rfl; cases hj), work := ⟨hi, rfl, .inr (.inl hj)⟩, cut := .before hi rfl hj
    first := (jump_facts E.gen.env hi rfl hj).mono fun j ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.symm
    live := jump_live E.gen.env hi rfl hj }

/-- A partner which is seen on the rim, or not at all. -/
theorem of_seen (H : RimSeen p ω h m S r.address (.beforeJump i)) {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m r.address i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (S j) (v j) (d j)) :
    Deep p.scale S d := by
  rcases H with H | H
  · obtain ⟨j, h1, ⟨c, z, e, q, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := (H.and (V.and hd)).exists
    exact (h1 z h4.1 _ h9.lb ((mem_boundary (valid_state h2 h3 h4.1)).2 (.inr (.inr ⟨_, _, h8⟩)))).elim
  · exact rim_deep E H hi rfl hj V hd

/-- The partner is a label of an interface which was finished before the jump. -/
theorem before_of {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m r.address i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (S j) (v j) (d j)) {i0 : ℕ}
    (w0 : IsLab (mosaicRequests h) r.address (.last i0)) {t : MosaicTime} (hl : ∀ᶠ j in atTop, vl p ω h m r.address (.last i0) j = stp p ω h m r.address t j)
    (mem : ∀ᶠ j in atTop, ∃ c z w l, mosaicCaller (p.finite j ω) r.address = some c ∧ mosaicState (p.finite j ω) r.address l = some z ∧ mosaicState (p.finite j ω) r.address (stp p ω h m r.address t j) = some w ∧
      l ≤ stp p ω h m r.address t j ∧ ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) :
    ∀ᶠ j in atTop, stp p ω h m r.address t j ≤ stp p ω h m r.address (.beforeJump i) j := by
  have W := jump_eater E hi hj
  have ev := (jump_vl E.gen.env hi hj)
  rcases order (typ_of E.gen.env.set) (jump_named E.gen.env hi hj) (u := .last i0) (w := .first i) w0 ⟨r, W.work⟩ with k | k | k
  · filter_upwards [k, hl, ev] with j a b c; omega
  · filter_upwards [k, hl, ev] with j a b c; omega
  · obtain ⟨j, a, b, c, ⟨c', z, e, q, h2, h3, h4, h5, h6, h7, h8⟩, ⟨_, _, w, _, _, _, h9, _, h10⟩, h11⟩ := (k.and (hl.and (ev.and (V.and (mem.and hd))))).exists
    have lt : stp p ω h m r.address (.beforeJump i) j < stp p ω h m r.address t j := by omega
    exact (pair_gone h2 h3 h4.1 h4.2 h5 h8 lt h9 (h10 _ h11.lb).1).elim

include Z hC
/-- **The partner slot of a requested bridge lies deep inside of the interface which created it.** -/
theorem partner_deep {i0 k : ℕ} {r0 : MosaicRequest} (h0 : (mosaicRequests h)[i0]? = some r0) (hr0 : r0.isSweep = true ∨ r0.isChunk = true) (hk : k < 2)
    {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m r.address i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, k)) (v j) (d j)) :
    Deep p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i0, true, k)) d := by
  have W := jump_eater E hi hj
  rcases hr0 with hr0 | hr0
  · obtain ⟨n, t, u, rfl⟩ : ∃ n t u, r0 = .sweep n t u := by cases r0 <;> first | (cases hr0; done) | exact ⟨_, _, _, rfl⟩
    rcases source_eq (m := m) h0 k with ⟨s0, hs⟩ | hs
    swap
    · obtain ⟨j, e, -, h1⟩ := hd.exists
      rw [hs] at h1; cases h1
    simp only [hs] at hd ⊢
    have w0 : P1514.Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨h0, rfl, .inl rfl⟩
    have lab : ∀ᶠ j in atTop, vl p ω h m n (.last i0) j = stp p ω h m n u j := .of_forall fun j => by rw [vl, P1514.val, lastAt_eq h0]; rfl
    by_cases e1 : r.address = n
    · subst e1
      exact sweep_same E Z hC hi rfl hj h0 s0 V hd (before_of E hi hj V hd ⟨_, w0⟩ lab (sweep_mem E.gen.env h0 s0))
    · exact of_seen E hi hj (outer_seen E (named_of_occurs (occurs_of h0 (by rintro ⟨_, _, h⟩; cases h))) ⟨_, w0⟩ lab W (sweep_mine E h0 s0) e1 (sweep_mem E.gen.env h0 s0)) V hd
  by_cases hc : IsCentral r0
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · exact of_seen E hi hj (root_seen E W (.inl rfl) (P2263.blue_long E h0) (P1648.blue_rim E.gen.env h0).2) V hd
    · exact of_seen E hi hj (root_seen E W (.inr rfl) (P2263.red_long E h0) (P1648.red_rim E.gen.env h0).2) V hd
  have hring : isRing r0 = true := by
    cases r0 with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr0
  have hj0 := (ring_jump hring).1
  interval_cases k
  · have w0 : P1514.IsLab (mosaicRequests h) r0.address (.last i0) := ⟨r0, h0, rfl, .inr (.inl hj0)⟩
    have mem := (P1648.outer_mem E.gen.env h0 hring)
    have lab : ∀ᶠ j in atTop, vl p ω h m r0.address (.last i0) j = stp p ω h m r0.address (.afterJump i0) j := by
      filter_upwards [mem, jump_vl E.gen.env h0 hj0] with j ⟨_, _, _, _, _, _, h5, _⟩ b; omega
    have mem' : ∀ᶠ j in atTop, ∃ c z w l, mosaicCaller (p.finite j ω) r0.address = some c ∧ mosaicState (p.finite j ω) r0.address l = some z ∧
        mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some w ∧ l ≤ stp p ω h m r0.address (.afterJump i0) j ∧
        ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0)), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
      filter_upwards [mem] with j ⟨c, z, w, h1, h2, h3, h5, h6⟩; exact ⟨c, z, w, _, h1, h2, h3, by omega, h6⟩
    by_cases e1 : r.address = r0.address
    · exact ring_same E Z hC hi hj h0 hring e1 (e1 ▸ V) hd (by have := before_of E hi hj V hd (e1 ▸ w0) (t := .afterJump i0) (by rw [e1]; exact lab) (by rw [e1]; exact mem'); rwa [e1] at this)
    · exact of_seen E hi hj (outer_seen E (jump_named E.gen.env h0 hj0) w0 lab W (P2263.outer_long E h0 hring) e1 mem') V hd
  · exact of_seen E hi hj (inner_seen E h0 hj0 W (fun n' hn' hb => P2263.inner_long E h0 hring hn' hb) (P1648.inner_mem E.gen.env h0 hring)) V hd
end all

end CriticalFK.P2270
