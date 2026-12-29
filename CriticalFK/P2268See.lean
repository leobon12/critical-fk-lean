import CriticalFK.P2268Root

/-! P2268, part 6: what a passage or a terminal sees of a list S at its first state near the active slot (`Front`): one run or none on one of the two sides, or no label at the slot itself. For slices (`slice_front`, from `P2264.slice_goal`)
and for the labels of a passage (`pass_front`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2264
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- No label on the boundary. -/
theorem front_none {t : MosaicTime} (hl : Live p ω h m n t) (H : Apart p ω h m S n t) : Front p ω h m S n t := by
  refine .inl ?_
  filter_upwards [H, hl] with j a ⟨c, z, h1, h2, h3⟩ d hR
  rw [AtS.iff h3] at hR
  exact a z h3 _ hR.lb ((mem_boundary (valid_state h1 h2 h3)).2 (.inl rfl))

theorem cut_kinds (E : Env p ω h m) {t : MosaicTime} (ht : IsCut h n t) : t = .start ∨ Plain t ∨ ∃ i, t = .afterJump i := by
  cases t with
  | start => exact .inl rfl
  | afterJump i => exact .inr (.inr ⟨i, rfl⟩)
  | stop => obtain ⟨j, hv⟩ := (cut_valid E.set.legal ht).exists; exact (hv.2.1 rfl).elim
  | _ => exact .inr (.inl trivial)

theorem first_or (E : Env p ω h m) {t : MosaicTime} (ht : IsCut h n t) (hb : ∀ i, t ≠ .beforeJump i) : First t := by
  cases t with
  | start => exact .inl rfl
  | mark lo hi k => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | afterJump i => exact .inr (.inr ⟨i, rfl⟩)
  | beforeJump i => exact (hb i rfl).elim
  | stop => obtain ⟨j, hv⟩ := (cut_valid E.set.legal ht).exists; exact (hv.2.1 rfl).elim

theorem first_sweep (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) : First t := by
  obtain ⟨j, hA⟩ := E.adm.exists
  exact first_or E (.sweep_first (List.mem_of_getElem? hi)) fun k => (P966.sweep_ends hA hi k).1

theorem first_term (E : Env p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) : First t := by
  have hc := IsCut.stop (List.mem_of_getElem? hi)
  refine first_or E hc fun k e => ?_
  subst e
  obtain ⟨j, hv, hA, hl⟩ := ((cut_valid E.set.legal hc).and (E.adm.and E.set.legal)).exists
  obtain ⟨r, h1, h2, h3⟩ := designated_request (hv.2.2 k (by simp))
  have hne : i ≠ k := by rintro rfl; cases hi.symm.trans h1; cases h3
  have hs := (adm_of hA).separate i _ k r hi h1 hne
  obtain ⟨q1, q2⟩ := jump_first h3 h1 (hl _ (P1311.piece_mem h1))
  have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n (.beforeJump k))).first = (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n k).getD 0 := rfl
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> first | (cases h3; done) | (have := hs h2; rw [q2, h8, ← h2, q1, Option.getD_some] at this; omega)

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime} (Z : Sure p ω h m) (W : Eater p ω h m i' r' t')
include Z W

theorem slice_front (hT : First t') {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    (one : Once fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) : Front p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  rcases slice_goal Z hi hr hk one W hT with h1 | ⟨rfl, h1⟩ | ⟨-, s, h1, -⟩
  · exact front_none W.live h1
  · exact .inr ⟨_, h1⟩
  · exact .inr ⟨_, h1⟩

/-- **From a rim.** -/
theorem rim_front (hT : First t') (one : Once S) {b : S12.Address} (R : RimC p ω h m S b) (hu : Under b r'.address) : Front p ω h m S r'.address t' := by
  rcases P2264.of_rim Z one W hT R hu with h1 | ⟨rfl, h1⟩ | ⟨-, s, h1, -⟩
  · exact front_none W.live h1
  · exact .inr ⟨_, h1⟩
  · exact .inr ⟨_, h1⟩

/-- **The labels of a passage.** -/
theorem pass_front (hT : First t') {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (hu : Plain u) (s0 : F14.Side)
    (one : Once fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) : Front p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' := by
  have E := Z.gen.env
  have T := typ_of E.set
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have G := sweep_states E hi
  have w0 : P1514.Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have lab : ∀ j, vl p ω h m n (.last i0) j = stp p ω h m n u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
  rcases P2254.seen_long Z.gen hi s0 W.get W.cen W.fre W.work W.first W.cut W.live with h1 | ⟨M, -⟩
  · exact front_none W.live h1
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h3, h4, h5, fun v hv => ?_⟩
    rw [newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : r'.address = n
  · rcases order T hn (u := .last i0) (w := .first i') ⟨_, w0⟩ ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine front_none W.live ?_
      filter_upwards [mem, k, W.first, sit_ev T, E.adm] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S hA y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [lab, vl, P1514.val, firstAt_eq W.get] at h6
      by_cases hii : i' = i0
      · subst hii
        obtain rfl := Option.some.inj (hi.symm.trans W.get)
        exact le_rfl
      · have hs := (adm_of hA).separate i0 _ i' r' hi W.get (Ne.symm hii)
        have hle : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤
            (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last := by
          have hv := S.valid i' r' W.get
          rcases W.work.2.2 with k | k | ⟨t1, k⟩
          · cases r' <;> simp [MosaicRequest.isSweep] at k
            exact hv.2.2.2.2.2.1.le
          · rw [(jump_first k W.get hv).2]; omega
          · cases r' <;> first | (cases k; done) | exact le_rfl
        have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
        have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
        unfold MosaicPiece.Separate at hs
        rw [request_eq, request_eq] at hs
        have cen := W.cen
        have fre := W.fre
        cases r' with
        | central a b => exact (cen ⟨a, b, rfl⟩).elim
        | fresh a => exact (fre a rfl).elim
        | terminal a b => have := hs e1.symm; omega
        | _ => rcases hs e1.symm with k | k | ⟨k, -⟩ <;> first | omega | cases k
    all_goals
      have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m r'.address t' j := W.first.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq W.get, hj]
      have hc' := W.cut
      have hl' := W.live
      rw [e1] at ev hc' hl' ⊢
      have ho : (∀ᶠ j in atTop, stp p ω h m n u j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n t' j := by
        first
        | exact .inl (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
        | exact .inr (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
      refine own_front Z hi s0 hu hc' ?_ hl' ho
      rintro rfl
      rcases ho with k | k <;> obtain ⟨j, a, ⟨_, _, _, _, _, _, _, b⟩⟩ := (k.and G).exists
      · exact Nat.not_lt_zero _ a
      · rw [a] at b; exact Nat.not_lt_zero _ b
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu'⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of W.get W.cen).up hu'
    refine rim_front Z W hT one (b := P873.child n s) ?_ hu'
    rcases order T hn (u := .last i0) (w := .birth s) ⟨_, w0⟩ hoc with k | k | k
    · exact (kid_of Z hi s0 hu W.get W.cen W.fre hu' (.inl (k.mono fun j hj => by rwa [lab] at hj))).1
    · exact (kid_of Z hi s0 hu W.get W.cen W.fre hu' (.inr (k.mono fun j hj => by rwa [lab] at hj))).1
    · refine .none ?_
      filter_upwards [mem, k, trace_pos E (named_of_occurs hoc)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h9⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h9
      rw [lab] at h6
      exact Set.disjoint_left.mp (at_st h1 h6) (k2 hd) ⟨w, h3, hd'⟩
  · refine front_none W.live ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

omit Z W

/-- Every label of a passage has one number. -/
theorem once_new (E : Env p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) : Once fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0 := by
  filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
  rw [newLabels_eq h3 h4]
  exact (P1647.one_side (valid_state h1 h2 h4).2.1 s0).filter _

/-- The last cut of a passage. -/
theorem last_plain (E : Env p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) : Plain u := by
  obtain ⟨j, ⟨_, _, _, _, _, _, _, a⟩, hA⟩ := ((sweep_states E hi).and E.adm).exists
  rcases cut_kinds E (.sweep_last (List.mem_of_getElem? hi)) with rfl | h | ⟨i, rfl⟩
  · exact (Nat.not_lt_zero _ a).elim
  · exact h
  · exact ((P966.sweep_ends hA hi i).2 rfl).elim

end CriticalFK.P2268
#print axioms CriticalFK.P2268.pass_front
#print axioms CriticalFK.P2268.slice_front
#print axioms CriticalFK.P2268.first_term
#print axioms CriticalFK.P2268.last_plain
#print axioms CriticalFK.P2268.once_new
