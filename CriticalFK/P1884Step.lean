import CriticalFK.P1884Cut

/-! P1884: one operation, two realizations in step (`step`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P965 (allEnds endOf sideLen low)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P1804 (st sp st_eq sp_eq)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

theorem walk (hS : Steady c) (A B : Smp c) : SameWalk c A.x A.P A.m B.x B.P B.m := hS.1 _ _ _ _ _ _ A.hx B.hx

theorem Work.known {x : PalmSample} (h : Work c x i r n) : Known c n := ⟨r, List.mem_of_getElem? h.1, h.2.1 ▸ List.prefix_rfl⟩
theorem work_pass (hS : Steady c) (h : Work c A.x i r n) (B : Smp c) : Work c B.x i r n :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 ⟨h'.1, by rw [(walk hS A B).fresh n (Work.known h)]; exact h'.2⟩⟩

theorem time_le (hS : Steady c) (h : (P865.reqs c)[i]? = some r) (h' : (P865.reqs c)[j]? = some r') (ha : r.address = n) (ha' : r'.address = n)
    (hm : moves r = true) (hm' : moves r' = true) : A.T i ≤ A.T j ↔ B.T i ≤ B.T j := P1803.order_eq (walk hS A B) h h' hm hm' ha ha'

theorem time_eq (hS : Steady c) (h : (P865.reqs c)[i]? = some r) (h' : (P865.reqs c)[j]? = some r') (ha : r.address = n) (ha' : r'.address = n)
    (hm : moves r = true) (hm' : moves r' = true) : A.T i = A.T j ↔ B.T i = B.T j := by
  have h1 := time_le (A := A) (B := B) hS h h' ha ha' hm hm'
  have h2 := time_le (A := A) (B := B) hS h' h ha' ha hm' hm
  omega

theorem jump_U (A : Smp c) (h : Op c n i r) (hj : r.isJump = true) : A.U i = A.T i + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := P1683.jump_data A.adm h.1 h.2.1 hj; exact h

theorem act_bd (A : Smp c) (h : Work c A.x i r n) (ha : IsA A.x n (A.T i) v) : Bd A.x n (A.T i) v := by
  rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨a, t, rfl⟩
  · exact ha.bd (Op.states ⟨h.1, h.2.1, .inl h1⟩ A).1
  · exact ha.bd (Op.states ⟨h.1, h.2.1, .inr h1⟩ A).1
  obtain ⟨hi, rfl, -, -⟩ := h
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨z', h1, h2⟩ := A.adm.alive i a t hi
  have h3 : mosaicState A.x a (A.T i) = some z' := by rw [show A.T i = _ from firstAt_eq hi]; exact h1
  have h4 : mosaicState A.x a (A.T i) = some z := hz
  cases h3.symm.trans h4
  refine ⟨z, hz, ?_⟩
  by_cases h0 : A.T i = 0
  · rw [h0] at h3
    obtain ⟨d, hd⟩ : ∃ d, mosaicCaller A.x a = some d := by
      cases h : mosaicCaller A.x a with
      | none => simp [mosaicState, h] at h3
      | some d => exact ⟨d, rfl⟩
    cases h3.symm.trans (P874.requestState_zero hd)
    exact (P1793.frame_zero (by rw [P656.boundary_length]; exact h2)).1 _ (List.mem_append_left _ List.mem_cons_self)
  · have hlen := P1374.state_length (by rw [h3]; rfl : (mosaicState A.x a (A.T i)).isSome)
    have H : Alive A.x a := P1793.alive_step (List.getElem?_eq_getElem ((Nat.pos_of_ne_zero h0).trans_le hlen))
    obtain ⟨w, h5, h6⟩ := IsA.bd H ⟨z, h3, rfl⟩
    cases h3.symm.trans h5; exact h6

/-- **The active slots are ends and twins.** -/
theorem act_tw (hS : Steady c) (hC : Cover c) (h : Work c A.x i r n) (B : Smp c) :
    ∃ e e', End A e ∧ Tw A B e e' ∧ IsA A.x n (A.T i) e ∧ IsA B.x n (B.T i) e' := by
  obtain ⟨j, rj, hj, hT, v, hv⟩ : ∃ j rj, Work c A.x j rj n ∧ A.T j = A.T i ∧ ∃ v, endOf (A.L (j, false, 0)) false = some v := by
    rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨a, t, rfl⟩
    · obtain ⟨j, rj, h2, h3, -, h4⟩ := root A ⟨h.1, h.2.1, .inl h1⟩; exact ⟨j, rj, h2.work, h3, h4 0 (.inl rfl)⟩
    · obtain ⟨j, rj, h2, h3, -, h4⟩ := root A ⟨h.1, h.2.1, .inr h1⟩; exact ⟨j, rj, h2.work, h3, h4 0 (.inl rfl)⟩
    · refine ⟨i, _, h, rfl, ?_⟩
      obtain ⟨hi, rfl, -, hf⟩ := h
      obtain ⟨z, hz, h1, h2⟩ := stop_read A.hx hi (k := 0) (fun h => hf ⟨by rw [h.1]; rfl, h.2⟩) (.inl rfl)
      have h4 := h2 z.frame.active 0 (mem_sideLabels.2 (.inl ⟨rfl, rfl⟩))
      obtain ⟨u, l, hu⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h4)
      exact ⟨u.1, by change (List.map Prod.fst (A.I _)).head? = _; unfold Smp.I; rw [hu]; rfl⟩
  have hA := head_act A hj (.inl rfl) hv
  have hq : (j, false, 0) ∈ prts c := mem_prts A (by intro h; simp [endOf, Smp.L, labels, h] at hv)
  have he : End A v := ⟨_, hq, _, hv⟩
  obtain ⟨v', hv'⟩ := ex_tw B he (hC.ops _ _ _ A.hx i r n h.1 h.2.1 h.2.2.1 v (act_bd A h (hT ▸ hA)))
  have hB := head_act B (work_pass hS hj B) (.inl rfl) (twin_end A.once B.once hv' hv)
  rw [hT] at hA
  rw [(time_eq hS hj.1 h.1 hj.2.1 h.2.1 hj.2.2.1 h.2.2.1).1 hT] at hB
  exact ⟨v, v', he, hv', hA, hB⟩

theorem exists_kind (σ : F14.Side) : ∃ k, (k = 0 ∨ k = 1) ∧ sd k = σ := by cases σ; exacts [⟨0, .inl rfl, rfl⟩, ⟨1, .inr rfl, rfl⟩]

/-- **The same end cuts both sides.** -/
theorem cuts (hS : Steady c) (hC : Cover c) (h : Op c n i r) (A B : Smp c) (σ : F14.Side) :
    (∀ g v, On A.x n (A.T i) σ g v → Bd A.x n (A.U i) v) ∧ (∀ g v, On B.x n (B.T i) σ g v → Bd B.x n (B.U i) v) ∨
    ∃ e e' h h', End A e ∧ Tw A B e e' ∧ On A.x n (A.T i) σ h e ∧ On B.x n (B.T i) σ h' e' ∧
      (∀ g v, On A.x n (A.T i) σ g v → (¬ Bd A.x n (A.U i) v ↔ h ≤ g)) ∧ ∀ g v, On B.x n (B.T i) σ g v → (¬ Bd B.x n (B.U i) v ↔ h' ≤ g) := by
  obtain ⟨j, rj, hj, hT, hji, hh⟩ := root A h
  obtain ⟨k, hk, rfl⟩ := exists_kind σ
  obtain ⟨v, hv⟩ := hh k hk
  have hT' : B.T j = B.T i := (time_eq hS hj.1 h.1 hj.2.1 h.2.1 hj.moves h.moves).1 hT
  have hU : A.U j = A.U i ∧ B.U j = B.U i := by
    rcases hji with rfl | ⟨h1, h2⟩
    · exact ⟨rfl, rfl⟩
    · have a1 := jump_U A hj (ring_jump h2).1; have a2 := jump_U A h (ring_jump h1).1
      have a3 := jump_U B hj (ring_jump h2).1; have a4 := jump_U B h (ring_jump h1).1
      omega
  rw [← hT, ← hT', ← hU.1, ← hU.2]
  have hne : A.I (j, false, k) ≠ [] := by intro h; simp [endOf, Smp.L, labels, h] at hv
  have hq := mem_prts A hne
  have H := (hj.states A).1
  have H' := (hj.states B).1
  have cov : ∀ {v}, Bd A.x n (A.T j) v → ∃ s ∈ prts c, s.2.1 = true ∧ v ∈ A.L s := fun hv => hC.ops _ _ _ A.hx j rj n hj.1 hj.2.1 hj.moves _ hv
  obtain ⟨v', hv'⟩ := ex_tw B ⟨_, hq, _, hv⟩ (cov ((head_act A hj.work hk hv).bd H))
  have hne' : B.I (j, false, k) ≠ [] := by
    have := twin_end A.once B.once hv' hv
    intro h; simp [endOf, labels, h] at this
  obtain ⟨ℓ, hℓ, hA⟩ := cut_at A hj hk hne
  obtain ⟨ℓ', hℓ', hB⟩ := cut_at B hj hk hne'
  have hE : End A ℓ := ⟨_, hq, _, hℓ⟩
  obtain ⟨ℓ1, h1⟩ := ex_tw B hE (cov (by rcases hA with hA | ⟨h, hA, -⟩; exacts [hA.1.bd H, hA.bd H]))
  obtain rfl : ℓ1 = ℓ' := Option.some.inj ((twin_end A.once B.once h1 hℓ).symm.trans hℓ')
  obtain ⟨e, e', q1, q2, q3, q4⟩ := act_tw hS hC hj.work B
  have q := tw_uniq q2 q1 h1
  rcases hA with ⟨a1, a2⟩ | ⟨h, a1, a2⟩ <;> rcases hB with ⟨b1, b2⟩ | ⟨h', b1, b2⟩
  · exact .inl ⟨a2, b2⟩
  · exact (b1.not_a H' (q.1 (a1.val q3) ▸ q4)).elim
  · exact (a1.not_a H (q.2 (b1.val q4) ▸ q3)).elim
  · exact .inr ⟨ℓ, ℓ1, h, h', hE, h1, a1, b1, a2, b2⟩

/-! ### New slots -/

/-- The new slots of a sweep. -/
theorem sweep_new (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) (hv : (v, δ) ∈ A.I (i, true, k)) :
    ¬ Bd A.x n (A.T i) v ∧ Bd A.x n (A.U i) v ∧ ∀ σ g, On A.x n (A.U i) σ g v → σ = sd k ∧ g + δ = sideLen A.x n (A.U i) σ := by
  obtain ⟨hi, rfl, -⟩ := h
  cases r with
  | sweep a t u =>
    obtain ⟨H', z, w, h1, h2, -, -, h3, h4, h5⟩ := P1804.sweep_slot hi (A.valid hi) hk hv
    rw [show A.T i = _ from firstAt_eq hi, show A.U i = _ from lastAt_eq hi]
    refine ⟨fun ⟨z', h6, h7⟩ => h3 (by cases h1.symm.trans h6; exact h7), ⟨w, h2, h4⟩, fun σ g hg => ?_⟩
    obtain ⟨h6, h7⟩ := h5 σ g hg
    have h7 : (g : ℤ) = sideLen A.x (MosaicRequest.sweep a t u).address (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep a t u)).last σ - δ := h7
    exact ⟨h6, by omega⟩
  | _ => cases hr

/-- The new slots of a slice on the side of the caller. -/
theorem ring_new (A : Smp c) (h : Op c n j r) (hr : isRing r = true) (hv : (v, δ) ∈ A.I (j, true, 0)) :
    ∃ e s runs, (mosaicTrace A.x n)[A.T j]? = some e ∧ e.step = .face s runs ∧ ¬ Bd A.x n (A.T j) v ∧ Bd A.x n (A.U j) v ∧
      st A.x A.P A.m (P865.reqs c) j + δ < sp A.x A.P A.m (P865.reqs c) j ∧
      ∀ σ g, On A.x n (A.U j) σ g v → σ = s ∧ if s = .left then g + st A.x A.P A.m (P865.reqs c) j + δ = sideLen A.x n (A.U j) σ + 1
        else g + sp A.x A.P A.m (P865.reqs c) j = sideLen A.x n (A.U j) σ + 1 + δ := by
  have hU := jump_U A h (ring_jump hr).1
  obtain ⟨hj, rfl, -⟩ := h
  obtain ⟨H, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ := P1804.outer_slot hj hr (A.valid hj) hv
  rw [hU]
  refine ⟨e, s, runs, h2, h4, fun ⟨z', h8, h9⟩ => h5 (by cases h1.symm.trans h8; exact h9), ⟨_, h3, h6⟩, ?_, fun σ g hg => ?_⟩
  · obtain ⟨z0, e0, s0, runs0, k1, -, k3, k4, k5, ⟨ρ, -, k7⟩, -⟩ := P1648.face_read hj hr (A.valid hj)
    have hf : A.T j = requestStep A.x A.P (mosaicRequests c.key.requests) A.m r.address (.beforeJump j) := by
      have h9 : designatedStep A.x A.P (mosaicRequests c.key.requests) A.m r.address j = _ := (P865.jump_step hj (ring_jump hr).1 (A.valid hj)).1
      simp only [Smp.T, requestStep, h9, Option.getD_some]
    have he := k1.2
    rw [← hf] at he
    cases h2.symm.trans he
    cases h4.symm.trans k3
    obtain ⟨o1, o2⟩ := P1514.ring_outer hr (A.valid hj) (by rw [← firstAt_eq hj]; exact he) h4
    unfold Smp.I at hv
    rw [k7] at hv
    have h8 := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hv).1)).1
    rw [st_eq hj, sp_eq hj, o1, o2]
    rw [List.length_map] at h8
    dsimp only at h8
    split_ifs at h8 <;> rw [List.length_range'] at h8 <;> omega
  · obtain ⟨h8, h9⟩ := h7 σ g hg
    refine ⟨h8, ?_⟩
    have h9 : (g : ℤ) = if s = .left then (sideLen A.x r.address (A.T j + 1) σ : ℤ) + 1 - st A.x A.P A.m (P865.reqs c) j - δ
      else (sideLen A.x r.address (A.T j + 1) σ : ℤ) + 1 - sp A.x A.P A.m (P865.reqs c) j + δ := h9
    split_ifs at h9 ⊢ <;> omega

/-- The side of a ring does not depend on the realization. -/
theorem side_same (hS : Steady c) (h : Op c n j r) (hr : r.isJump = true) (A B : Smp c) {e e'} (he : (mosaicTrace A.x n)[A.T j]? = some e)
    (he' : (mosaicTrace B.x n)[B.T j]? = some e') : e.step.side = e'.step.side := by
  obtain ⟨hj, rfl, -⟩ := h
  obtain ⟨_, e1, h1, -, h2⟩ := P1800.jump_event A.hx hj hr
  obtain ⟨_, e2, h3, -, h4⟩ := P1800.jump_event B.hx hj hr
  cases h2.symm.trans he
  cases h4.symm.trans he'
  have := (walk hS A B).side j r hj hr
  rw [h1, h3] at this
  exact Option.some.inj this

/-- The ports of the new slots of an operation. -/
def Mk (A : Smp c) (n : S12.Address) (i : ℕ) (r : MosaicRequest) (s : BoundaryPort) : Prop :=
  r.isSweep = true ∧ s.1 = i ∨ isRing r = true ∧ s.2.2 = 0 ∧ ∃ r', (P865.reqs c)[s.1]? = some r' ∧ isRing r' = true ∧ r'.address = n ∧ A.T s.1 = A.T i

theorem mk_pass (hS : Steady c) (h : Op c n i r) (H : Mk A n i r s) (B : Smp c) : Mk B n i r s := by
  rcases H with H | ⟨h1, h2, r', h3, h4, h5, h6⟩
  · exact .inl H
  · exact .inr ⟨h1, h2, r', h3, h4, h5, (time_eq hS h3 h.1 h5 h.2.1 (P1803.moves_of (.inr (ring_jump h4).1)) h.moves).1 h6⟩

theorem mk_new (H : Mk A n i r s) (h : Op c n i r) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : (v, δ) ∈ A.I s) : ¬ Bd A.x n (A.T i) v ∧ Bd A.x n (A.U i) v := by
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  rcases H with ⟨h1, h2⟩ | ⟨h1, h2, r', h3, h4, h5, h6⟩
  · dsimp only at h2; subst h2
    have := sweep_new A h h1 (port_shape hs).2 hv
    exact ⟨this.1, this.2.1⟩
  · dsimp only at h2 h3 h6; subst h2
    have hj : Op c n j r' := ⟨h3, h5, .inr (ring_jump h4).1⟩
    obtain ⟨_, _, _, -, -, h7, h8, -⟩ := ring_new A hj h4 hv
    have a1 := jump_U A hj (ring_jump h4).1; have a2 := jump_U A h (ring_jump h1).1
    rw [← h6, show A.U i = A.U j by omega]; exact ⟨h7, h8⟩

/-- **New slots, in the order of their ports.** The last clause is used with one of the two slots an end. -/
theorem new_order (hS : Steady c) (h : Op c n i r) {σ : F14.Side} {ε ε' δ' g g' g1 g1' : ℕ} {t : BoundaryPort} (Hs : Mk A n i r s) (Ht : Mk A n i r t) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (ht : t ∈ prts c) (hto : t.2.1 = true) (hv : (v, δ) ∈ A.I s) (hv' : (v', δ') ∈ B.I s) (he : (e, ε) ∈ A.I t) (he' : (e', ε') ∈ B.I t)
    (c1 : On A.x n (A.U i) σ g v) (c2 : On B.x n (B.U i) σ g' v') (c3 : On A.x n (A.U i) σ g1 e) (c4 : On B.x n (B.U i) σ g1' e')
    (hN : s = t → (ε < δ ↔ ε' < δ') ∧ (δ < ε ↔ δ' < ε')) : g1 < g → g1' < g' := by
  have Hs' := mk_pass hS h Hs B
  have Ht' := mk_pass hS h Ht B
  obtain ⟨j, o, k⟩ := s
  obtain ⟨j', o', k'⟩ := t
  obtain rfl : o = true := ho
  obtain rfl : o' = true := hto
  have hk := (port_shape hs).2
  have hk' := (port_shape ht).2
  dsimp only at hk hk'
  rcases Hs with ⟨h1, h2⟩ | ⟨h1, h2, r1, h3, h4, h5, h6⟩
  · rcases Ht with ⟨-, h2'⟩ | ⟨h1', -⟩
    swap
    · cases r <;> simp_all [isRing, MosaicRequest.isSweep]
    dsimp only at h2 h2'; subst h2; subst h2'
    have a1 := (sweep_new A h h1 hk hv).2.2 _ _ c1
    have a2 := (sweep_new B h h1 hk hv').2.2 _ _ c2
    have a3 := (sweep_new A h h1 hk' he).2.2 _ _ c3
    have a4 := (sweep_new B h h1 hk' he').2.2 _ _ c4
    obtain rfl : k = k' := by
      have := a1.1.symm.trans a3.1
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp_all [sd]
    have := hN rfl
    omega
  · rcases Ht with ⟨h1', -⟩ | ⟨-, h2', r2, h3', h4', h5', h6'⟩
    · cases r <;> simp_all [isRing, MosaicRequest.isSweep]
    dsimp only at h2 h3 h6 h2' h3' h6'; subst h2; subst h2'
    have hj : Op c n j r1 := ⟨h3, h5, .inr (ring_jump h4).1⟩
    have hj' : Op c n j' r2 := ⟨h3', h5', .inr (ring_jump h4').1⟩
    have t1 : B.T j = B.T i := (time_eq hS h3 h.1 h5 h.2.1 hj.moves h.moves).1 h6
    have t2 : B.T j' = B.T i := (time_eq hS h3' h.1 h5' h.2.1 hj'.moves h.moves).1 h6'
    have a0 := jump_U A h (ring_jump h1).1; have b0 := jump_U B h (ring_jump h1).1
    have a1 := jump_U A hj (ring_jump h4).1; have b1 := jump_U B hj (ring_jump h4).1
    have a2 := jump_U A hj' (ring_jump h4').1; have b2 := jump_U B hj' (ring_jump h4').1
    obtain ⟨e1, s1, runs1, p1, q1, -, -, l1, m1⟩ := ring_new A hj h4 hv
    obtain ⟨e2, s2, runs2, p2, q2, -, -, l2, m2⟩ := ring_new B hj h4 hv'
    obtain ⟨e3, s3, runs3, p3, q3, -, -, l3, m3⟩ := ring_new A hj' h4' he
    obtain ⟨e4, s4, runs4, p4, q4, -, -, l4, m4⟩ := ring_new B hj' h4' he'
    have m1 := m1 _ _ (by rw [show A.U j = A.U i by omega]; exact c1)
    have m2 := m2 _ _ (by rw [show B.U j = B.U i by omega]; exact c2)
    have m3 := m3 _ _ (by rw [show A.U j' = A.U i by omega]; exact c3)
    have m4 := m4 _ _ (by rw [show B.U j' = B.U i by omega]; exact c4)
    rw [show A.U j = A.U i by omega] at m1
    rw [show B.U j = B.U i by omega] at m2
    rw [show A.U j' = A.U i by omega] at m3
    rw [show B.U j' = B.U i by omega] at m4
    rw [← m1.1] at m1; rw [← m2.1] at m2; rw [← m3.1] at m3; rw [← m4.1] at m4
    have m1 := m1.2; have m2 := m2.2; have m3 := m3.2; have m4 := m4.2
    by_cases hjj : j = j'
    · subst hjj
      have := hN rfl
      split_ifs at m1 m2 m3 m4 <;> omega
    · have i1 : j ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h3, h4, h5⟩
      have i2 : j' ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h3', h4', h5'⟩
      have w : (st A.x A.P A.m (P865.reqs c) j' < st A.x A.P A.m (P865.reqs c) j ↔ st B.x B.P B.m (P865.reqs c) j' < st B.x B.P B.m (P865.reqs c) j) ∧
        (st A.x A.P A.m (P865.reqs c) j < st A.x A.P A.m (P865.reqs c) j' ↔ st B.x B.P B.m (P865.reqs c) j < st B.x B.P B.m (P865.reqs c) j') := P1804.same_start (walk hS A B) i1 i2 (h6'.trans h6.symm)
      have w1 := P1883.slice_apart A.adm i1 i2 hjj (h6.trans h6'.symm)
      have w2 := P1883.slice_apart B.adm i1 i2 hjj (t1.trans t2.symm)
      split_ifs at m1 m2 m3 m4 <;> omega

/-- An old slot which stays, stays in both realizations. -/
theorem stay (hS : Steady c) (hC : Cover c) (h : Op c n i r) (S : Sm A B n (A.T i) (B.T i)) (S' : Sm B A n (B.T i) (A.T i)) (hT : Tw A B v v') {σ : F14.Side} {g : ℕ}
    (hg : On A.x n (A.T i) σ g v) (hU : Bd A.x n (A.U i) v) : ∃ g', On B.x n (B.T i) σ g' v' ∧ Bd B.x n (B.U i) v' := by
  obtain ⟨g', hg'⟩ := S.side _ _ hT _ _ hg
  refine ⟨g', hg', ?_⟩
  rcases cuts hS hC h A B σ with ⟨-, h2⟩ | ⟨e, e', h1, h1', he, ht, k1, k2, k3, k4⟩
  · exact h2 _ _ hg'
  · by_contra hn
    have a1 := (k4 _ _ hg').1 hn
    have a2 := (k3 _ _ hg).not.1 (not_not_intro hU)
    rcases a1.eq_or_lt with rfl | a1
    · obtain rfl := hg'.val k2
      obtain rfl := (tw_uniq ht he hT).2 rfl
      exact a2 (hg.uniq (h.states A).1 k1).2.ge
    · have := S'.order _ _ _ _ (tw_end ht he) ht.symm hT.symm _ _ _ _ _ k2 k1 hg' hg a1
      omega

/-- **One operation.** -/
theorem step (hS : Steady c) (hC : Cover c) (h : Op c n i r) (S : Sm A B n (A.T i) (B.T i)) (S' : Sm B A n (B.T i) (A.T i))
    (hact : ∃ e e', End A e ∧ Tw A B e e' ∧ IsA A.x n (A.U i) e ∧ IsA B.x n (B.U i) e') : Sm A B n (A.U i) (B.U i) := by
  obtain ⟨H, hlt, hT, hU⟩ := h.states A
  obtain ⟨H', hlt', hT', hU'⟩ := h.states B
  obtain ⟨α, α', hα, tα, aα, aα'⟩ := hact
  have noA : ∀ {v v' σ g}, Tw A B v v' → On A.x n (A.U i) σ g v → ¬ IsA B.x n (B.U i) v' := fun ht hg h1 =>
    hg.not_a H ((tw_uniq tα hα ht).2 (h1.val aα') ▸ aα)
  have maker : ∀ {v s}, s ∈ prts c → s.2.1 = true → v ∈ A.L s → Bd A.x n (A.U i) v → ¬ Bd A.x n (A.T i) v → Mk A n i r s := fun hs ho hv h1 h2 => made A h h1 h2 hs ho hv
  -- the image of an old slot, and of a new one
  have old : ∀ {v v' σ g}, Tw A B v v' → On A.x n (A.U i) σ g v → Bd A.x n (A.T i) v → ∃ g', On A.x n (A.T i) σ g v ∧ On B.x n (B.T i) σ g' v' ∧ On B.x n (B.U i) σ g' v' := by
    intro v v' σ g ht hg hv
    obtain ⟨h1, h2⟩ := hg.old H hlt.le hT
    have h3 := h2 (h1.1 hv)
    obtain ⟨g', h4, h5⟩ := stay hS hC h S S' ht h3 (hg.bd H)
    obtain ⟨h6, -⟩ := h4.later H' hlt' hU'
    exact ⟨g', h3, h4, h4.new H' hlt'.le hU' ((h6.1 h5).resolve_right (noA ht hg))⟩
  have new : ∀ {v v' σ g}, Tw A B v v' → On A.x n (A.U i) σ g v → ¬ Bd A.x n (A.T i) v → ¬ Bd B.x n (B.T i) v' ∧ ∃ g', On B.x n (B.U i) σ g' v' := by
    intro v v' σ g ht hg hv
    obtain ⟨s, hs, ho, δ, δ', d1, d2, -⟩ := id ht
    have M := maker hs ho (lab d1) (hg.bd H) hv
    have M' := mk_pass hS h M B
    obtain ⟨n1, n2⟩ := mk_new M' h hs ho d2
    refine ⟨n1, ?_⟩
    rcases (bd_iff H').1 n2 with h1 | h1 | ⟨σ', g', h1⟩
    · exact (noA ht hg h1).elim
    · exact (n1 (((isT_iff H' hT' hU').2 h1).bd H')).elim
    · refine ⟨g', ?_⟩
      suffices σ' = σ from this ▸ h1
      obtain ⟨j, o, k⟩ := s
      obtain rfl : o = true := ho
      rcases M with ⟨q1, q2⟩ | ⟨q1, q2, r', q3, q4, q5, q6⟩
      · dsimp only at q2; subst q2
        rw [((sweep_new A h q1 (port_shape hs).2 d1).2.2 _ _ hg).1, ((sweep_new B h q1 (port_shape hs).2 d2).2.2 _ _ h1).1]
      · dsimp only at q2 q3 q6; subst q2
        have hj : Op c n j r' := ⟨q3, q5, .inr (ring_jump q4).1⟩
        have t1 : B.T j = B.T i := (time_eq hS q3 h.1 q5 h.2.1 hj.moves h.moves).1 q6
        have a0 := jump_U A h (ring_jump q1).1; have b0 := jump_U B h (ring_jump q1).1
        have a1 := jump_U A hj (ring_jump q4).1; have b1 := jump_U B hj (ring_jump q4).1
        obtain ⟨e1, s1, runs1, p1, w1, -, -, -, m1⟩ := ring_new A hj q4 d1
        obtain ⟨e2, s2, runs2, p2, w2, -, -, -, m2⟩ := ring_new B hj q4 d2
        have := side_same hS hj (ring_jump q4).1 A B p1 p2
        rw [w1, w2] at this
        rw [(m1 σ g (by rw [show A.U j = A.U i by omega]; exact hg)).1, (m2 σ' g' (by rw [show B.U j = B.U i by omega]; exact h1)).1]
        exact this.symm
  refine ⟨⟨α, α', hα, tα, aα, aα'⟩, fun v v' ht σ g hg => ?_, fun e e' v v' he te tv σ h1 h1' g g' c1 c2 c3 c4 hlt1 => ?_⟩
  · by_cases hv : Bd A.x n (A.T i) v
    · obtain ⟨g', -, -, h1⟩ := old ht hg hv; exact ⟨g', h1⟩
    · exact (new ht hg hv).2
  · have lowA := (c1.old H hlt.le hT).1
    have lowA' := (c3.old H hlt.le hT).1
    by_cases bv : Bd A.x n (A.T i) v
    · obtain ⟨y, b1, b2, b3⟩ := old tv c3 bv
      obtain ⟨-, rfl⟩ := b3.uniq H' c4
      have be : Bd A.x n (A.T i) e := lowA.2 (hlt1.trans (lowA'.1 bv))
      obtain ⟨y', b1', b2', b3'⟩ := old te c1 be
      obtain ⟨-, rfl⟩ := b3'.uniq H' c2
      exact S.order _ _ _ _ he te tv _ _ _ _ _ b1' b2' b1 b2 hlt1
    · by_cases be : Bd A.x n (A.T i) e
      · obtain ⟨y', b1', b2', b3'⟩ := old te c1 be
        obtain ⟨-, rfl⟩ := b3'.uniq H' c2
        have k1 := (c2.old H' hlt'.le hT').1.1 (b2'.bd H')
        have k2 := (c4.old H' hlt'.le hT').1.not.1 (new tv c3 bv).1
        omega
      · obtain ⟨s, hs, ho, δ, δ', d1, d2, hN⟩ := id tv
        obtain ⟨t, ht, hto, ε, ε', f1, f2, -⟩ := id te
        refine new_order hS h (maker hs ho (lab d1) (c3.bd H) bv) (maker ht hto (lab f1) (c1.bd H) be) hs ho ht hto d1 d2 f1 f2 c3 c4 c1 c2 ?_ hlt1
        rintro rfl
        exact near_lt hs he f1 f2 te hN

end CriticalFK.P1884
