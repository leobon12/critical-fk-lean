import CriticalFK.P1884Ops

/-! P1884: from the rim of a caller to its start (`start_sm`). Source and target are ends: the source is the first label of the first operation, the target the last label
of the left port of the terminal. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P1649 P872 P873 P1514 P1801
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low sourceAt targetAt rimLen first_left first_right)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n a : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- `P1649.start_of` for a caller with a target (the trace may be empty). -/
theorem start_target {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c) (ht : (c.target x.2.1).isSome) : ∃ R T S, Start x n R T S := by
  have hv := caller_valid (x := x) (n := n)
  obtain ⟨R, T, S, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := rim_facts hc (hv c hc) ht
  have hnd := P656.boundary_nodup c.disk (hv c hc).1
  have hrim : ∀ {p v}, Rim x n p v ↔ c.disk.boundary[p]? = some v := fun {p v} =>
    ⟨fun ⟨c', hc', h⟩ => by cases hc.symm.trans hc'; exact h, fun h => ⟨c, hc, h⟩⟩
  have hs : ∀ s, sideLen x n 0 s = ((frameAt c.disk.boundary S T).sideList s).length := fun s => by
    simp only [sideLen, h8, Option.map_some, Option.getD_some]
  have hon : ∀ s g v, On x n 0 s g v ↔ ((frameAt c.disk.boundary S T).sideList s)[g]? = some v := fun s g v =>
    ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  have hget : ∀ {p v}, p < R → (c.disk.boundary[p]?.getD 0 = v ↔ c.disk.boundary[p]? = some v) := fun {p v} hp => by
    rw [List.getElem?_eq_getElem (by omega)]; simp
  refine ⟨R, T, S, h4, h5, h1.symm, h2.symm, by rw [h3]; simp [sourceAt, hc], h6, h7, fun g v => ?_, fun g v => ?_, fun v => ?_, fun v => ?_,
    fun h h' => ?_, fun h h' => ?_, fun h => ?_, fun {p} hp => ?_⟩
  · rw [hon, hrim, hs]
    constructor
    · intro h
      have hg := (List.getElem?_eq_some_iff.1 h).1
      rw [first_left (by omega) hg, hR] at h; exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩; rw [first_left (by omega) hg, hR]; exact h
  · rw [hon, hrim, hs]
    constructor
    · intro h
      have hg := (List.getElem?_eq_some_iff.1 h).1
      rw [first_right (by omega) hg, hR] at h; exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩; rw [first_right (by omega) hg, hR]; exact h
  · rw [hrim, ← hget h5, ← P656.frameAt_active _ (t := T) (by omega)]
    exact ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  · rw [hrim, ← hget h4, ← P656.frameAt_target _ (s := S) (by omega)]
    exact ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  · obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 (hrim.1 h)
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 (hrim.1 h')
    exact (List.Nodup.getElem_inj_iff hnd).1 (a2.trans b2.symm)
  · exact Option.some.inj ((hrim.1 h).symm.trans (hrim.1 h'))
  · rw [← hR]; exact (List.getElem?_eq_some_iff.1 (hrim.1 h)).1
  · exact ⟨_, hrim.2 (List.getElem?_eq_getElem (by omega))⟩

/-- The left port of a terminal which is not a fresh disk retained at its birth ends with the target. -/
theorem stop_last (A : Smp c) {t : MosaicTime} (hw : Work c A.x i (.terminal n t) n) :
    ∃ z, mosaicState A.x n (A.T i) = some z ∧ A.L (i, false, 0) = z.frame.active :: z.frame.left.reverse ++ [z.frame.target] := by
  obtain ⟨hi, -, -, hf⟩ := hw
  have hv := A.valid hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  change mosaicState A.x n (requestStep A.x A.P (P865.reqs c) A.m n t) = some z at hz
  refine ⟨z, by rw [show A.T i = _ from firstAt_eq hi]; exact hz, ?_⟩
  have e := stop_ports (x := A.x) (P := A.P) (m := A.m) hi 0 hz
  have h0 : ¬ (requestStep A.x A.P (P865.reqs c) A.m n t = 0 ∧ ((mosaicCaller A.x n).map fun c : FanCaller (ST1.representative A.x.2.1.1.1) => c.fresh).getD false = true) := by
    rintro ⟨h1, h2⟩
    have h3 : t = .start := by
      by_contra h
      have h4 := hv.2.2.2
      rw [request_eq] at h4
      have h5 : 0 < requestStep A.x A.P (P865.reqs c) A.m n t := h4.2 h
      omega
    refine hf ⟨by rw [h3], ?_⟩
    unfold P866.freshAt
    cases hc : mosaicCaller A.x n with
    | none => rw [hc] at h2; simp at h2
    | some d => rw [hc] at h2; simpa using h2
  rw [ite_eq_right h0] at e
  unfold Smp.L labels
  rw [e]
  exact List.zipIdx_map_fst _ _

theorem Work.occ (h : Work c x i r n) : P865.Occurs (P865.reqs c) n :=
  ⟨r, List.mem_of_getElem? h.1, by rintro ⟨t, u, rfl⟩; have := h.2.2.1; simp [moves] at this, h.2.1 ▸ .refl⟩

/-- An operation at the step 0. -/
theorem first_work (hS : Steady c) (h : Work c A.x i r n) : ∃ j rj, Work c A.x j rj n ∧ A.T j = 0 := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · exact ⟨i, r, h, h0⟩
  · obtain ⟨j, rj, hj, h1, -⟩ := op_over hS A h h0
    exact ⟨j, rj, hj.work, by omega⟩

theorem alive_pos (hS : Steady c) (h : Work c A.x i r n) (h0 : 0 < A.T i) : Alive A.x n := by
  obtain ⟨j, rj, hj, -⟩ := op_over hS A h h0; exact (hj.states A).1

/-- The terminal of a caller with an operation. -/
theorem terminal_work (hN : P865.Chains c) (h : Work c A.x i r n) : ∃ i0 t, Work c A.x i0 (.terminal n t) n := by
  obtain ⟨S, J, i0, t, h0, -⟩ := hN n (Work.occ h)
  refine ⟨i0, t, h0, rfl, rfl, fun hf => ?_⟩
  obtain rfl : t = .start := by simpa using hf.1
  have hT : A.T i0 = 0 := by rw [show A.T i0 = _ from firstAt_eq h0]; rfl
  by_cases hi : i = i0
  · subst hi
    cases h.1.symm.trans h0
    exact h.2.2.2 ⟨rfl, hf.2⟩
  have hop : Op c n i r := by
    refine ⟨h.1, h.2.1, ?_⟩
    rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨b, t, rfl⟩
    · exact .inl h1
    · exact .inr h1
    · obtain rfl : b = n := h.2.1
      exact (hi (P865.terminal_unique A.adm h.1 h0)).elim
  have hlt := op_lt A hop
  have hs := A.adm.separate i r i0 _ h.1 h0 hi
  have : A.U i ≤ A.T i0 := by
    rw [show A.T i0 = _ from firstAt_eq h0, show A.U i = _ from lastAt_eq h.1]
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    have h1 := h.2.1; have h2 := hop.2.2
    cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]
  omega

theorem start_ex (hS : Steady c) (hN : P865.Chains c) (h : Work c A.x i r n) : ∃ R T S, Start A.x n R T S := by
  obtain ⟨i0, t, h0⟩ := terminal_work hN h
  rcases Nat.eq_zero_or_pos (A.T i0) with h1 | h1
  swap
  · exact start_of (alive_pos hS h0 h1) caller_valid
  obtain ⟨z, hz, hL⟩ := stop_last A h0
  have hq : (i0, false, 0) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 h0.1).1 false (.inl rfl)
  have hnd := A.once.nodup _ hq
  rw [show labels _ _ _ _ _ = _ from hL] at hnd
  have hne : z.frame.active ≠ z.frame.target := by
    intro h
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (by rw [h]; simp)
  rw [h1] at hz
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller A.x n = some d := by
    cases h : mosaicCaller A.x n with
    | none => simp [mosaicState, h] at hz
    | some d => exact ⟨d, rfl⟩
  refine start_target hd ?_
  by_contra hn
  have hn : d.target A.x.2.1 = none := by simpa using hn
  cases hz.symm.trans (P874.requestState_zero hd)
  obtain ⟨z', g1, g2⟩ := A.adm.alive i0 n t h0.1
  have g3 : mosaicState A.x n (A.T i0) = some z' := by rw [show A.T i0 = _ from firstAt_eq h0.1]; exact g1
  rw [h1, P874.requestState_zero hd] at g3
  cases g3
  have g2 : 0 < d.disk.boundary.length := by rw [P656.boundary_length]; exact g2
  have hs : d.sourceIndex < d.disk.boundary.length := by
    have := (caller_valid d hd).2.2
    rw [P656.boundary_length] at g2 ⊢
    exact this.resolve_right (by omega)
  have ha : d.active ∈ d.disk.boundary := by
    unfold FanCaller.active; rw [List.getElem?_eq_getElem hs]; exact List.getElem_mem hs
  refine hne ?_
  simp only [P874.start, hn, Option.getD_none]
  rw [P656.frameAt_active _ hs, P656.frameAt_target _ (List.idxOf_lt_length_iff.2 ha), List.getElem?_idxOf ha]
  rfl

/-! ### Rims -/

/-- Twins on the rim of `a`, in one direction. -/
def RimS (A B : Smp c) (a : S12.Address) : Prop := ∀ v v', Tw A B v v' → v ∈ rim A.x a →
  v' ∈ rim B.x a ∧ ∀ e e', End A e → Tw A B e e' → e ∈ rim A.x a → rimPos A.x a v < rimPos A.x a e → rimPos B.x a v' < rimPos B.x a e'

theorem rim_cmp (S : RimS A B a) (S' : RimS B A a) (tv : Tw A B v v') (he : End A e) (te : Tw A B e e') {p q p' q' : ℕ}
    (h1 : Rim A.x a p v) (h2 : Rim A.x a q e) (h3 : Rim B.x a p' v') (h4 : Rim B.x a q' e') : (p < q ↔ p' < q') ∧ (q < p ↔ q' < p') := by
  obtain ⟨m1, e1⟩ := P1805.rim_place h1
  obtain ⟨m2, e2⟩ := P1805.rim_place h2
  obtain ⟨m3, e3⟩ := P1805.rim_place h3
  obtain ⟨m4, e4⟩ := P1805.rim_place h4
  have a1 := (S _ _ tv m1).2 _ _ he te m2
  have a2 := (S' _ _ tv.symm m3).2 _ _ (tw_end te he) te.symm m4
  rw [e1, e2, e3, e4] at a1
  rw [e1, e2, e3, e4] at a2
  have a3 : p = q ↔ p' = q' := by
    have u := tw_uniq te he tv
    have val : ∀ {x : PalmSample} {p v w}, Rim x a p v → Rim x a p w → v = w := fun ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => by
      cases hc.symm.trans hc'; exact Option.some.inj (h.symm.trans h')
    constructor
    · rintro rfl
      have h5 := u.1 (val h1 h2)
      rw [h5, e4] at e3; exact_mod_cast e3.symm
    · rintro rfl
      have h5 := u.2 (val h3 h4)
      rw [h5, e2] at e1; exact_mod_cast e1.symm
  omega

theorem left_pos {R T S g : ℕ} (F : Start x n R T S) (h : On x n 0 .left g v) :
    ∃ p, Rim x n p v ∧ g < sideLen x n 0 .left ∧ (p < T ∧ g + p + 1 = T ∨ T < p ∧ g + p + 1 = R + T) := by
  obtain ⟨h1, h2⟩ := (F.left g v).1 h
  refine ⟨_, h2, h1, ?_⟩
  have := F.hT; have := F.len
  rcases lt_or_ge g T with h3 | h3
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem right_pos {R T S g : ℕ} (F : Start x n R T S) (h : On x n 0 .right g v) :
    ∃ p, Rim x n p v ∧ g < sideLen x n 0 .right ∧ (T < p ∧ p = T + 1 + g ∨ p < T ∧ p + R = T + 1 + g) := by
  obtain ⟨h1, h2⟩ := (F.right g v).1 h
  refine ⟨_, h2, h1, ?_⟩
  have := F.hT; have := F.len
  rcases lt_or_ge (T + 1 + g) R with h3 | h3
  · rw [Nat.mod_eq_of_lt h3]; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The target is an end, with its twin.** -/
theorem target_tw (hS : Steady c) (hN : P865.Chains c) (hC : Cover c) (h : Work c A.x i r n) (B : Smp c) {R T S R' T' S' : ℕ} (F : Start A.x n R T S) (F' : Start B.x n R' T' S') :
    ∃ t t', End A t ∧ Tw A B t t' ∧ Rim A.x n T t ∧ Rim B.x n T' t' := by
  obtain ⟨i0, τ, h0⟩ := terminal_work hN h
  have hB := work_pass hS h0 B
  have back : ∀ {A : Smp c} (h0 : Work c A.x i0 (.terminal n τ) n) {R T S} (F : Start A.x n R T S) {z}, mosaicState A.x n (A.T i0) = some z → Rim A.x n T z.frame.target := by
    intro A h0 R T S F z hz
    refine (F.tgt _).1 ?_
    rcases Nat.eq_zero_or_pos (A.T i0) with h1 | h1
    · rw [h1] at hz; exact ⟨z, hz, rfl⟩
    · have H := alive_pos hS h0 h1
      obtain ⟨d, hd⟩ := H.1
      exact (isT_iff H ⟨_, P874.requestState_zero hd⟩ ⟨z, hz⟩).2 ⟨z, hz, rfl⟩
  obtain ⟨z, hz, hL⟩ := stop_last A h0
  obtain ⟨z', hz', hL'⟩ := stop_last B hB
  have hq : (i0, false, 0) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 h0.1).1 false (.inl rfl)
  have last : ∀ {A : Smp c} {z : PeelState (ST1.representative A.x.2.1.1.1)}, A.L (i0, false, 0) = z.frame.active :: z.frame.left.reverse ++ [z.frame.target] →
      endOf (A.L (i0, false, 0)) true = some z.frame.target := fun h => by rw [h]; exact List.getLast?_concat (l := _ :: _)
  have hE : End A z.frame.target := ⟨_, hq, _, last hL⟩
  have hR := back h0 F hz
  obtain ⟨t', ht⟩ := ex_tw B hE (hC.rims _ _ _ A.hx n (Work.known h) _ (P1805.rim_place hR).1)
  have := twin_end A.once B.once ht (last hL)
  obtain rfl := Option.some.inj ((last hL').symm.trans this)
  exact ⟨_, _, hE, ht, hR, back hB F' hz'⟩

/-- **From the rim to the start.** -/
theorem start_sm (hS : Steady c) (hN : P865.Chains c) (hC : Cover c) (h : Work c A.x i r n) (S1 : RimS A B n) (S2 : RimS B A n) : Sm A B n 0 0 := by
  obtain ⟨R, T, S, F⟩ := start_ex hS hN h
  obtain ⟨R', T', S', F'⟩ := start_ex hS hN (work_pass hS h B)
  obtain ⟨t, t', ht, tt, kt, kt'⟩ := target_tw hS hN hC h B F F'
  obtain ⟨j, rj, hj, h0⟩ := first_work hS h
  obtain ⟨a, a', ha, ta, ka, ka'⟩ := act_tw hS hC hj B
  rw [h0] at ka; rw [zero_time hS hj h0 B] at ka'
  have ra := (F.act _).1 ka
  have ra' := (F'.act _).1 ka'
  have f1 := F.hT; have f2 := F.hS; have f3 := F.len; have f4 := F.cyc
  have f1' := F'.hT; have f2' := F'.hS; have f3' := F'.len; have f4' := F'.cyc
  have st := rim_cmp S1 S2 ta ht tt ra kt ra' kt'
  have img : ∀ {v v' p}, Tw A B v v' → Rim A.x n p v → ∃ p', Rim B.x n p' v' := fun tv hp => P1805.place_rim (S1 _ _ tv (P1805.rim_place hp).1).1
  refine ⟨⟨a, a', ha, ta, ka, ka'⟩, fun v v' tv σ g hg => ?_, fun e e' v v' he te tv σ h h' g g' c1 c2 c3 c4 hlt => ?_⟩
  · cases σ with
    | left =>
      obtain ⟨p, h1, h2, h3⟩ := left_pos F hg
      obtain ⟨p', h1'⟩ := img tv h1
      have x1 := rim_cmp S1 S2 tv ht tt h1 kt h1' kt'
      have x2 := rim_cmp S1 S2 tv ha ta h1 ra h1' ra'
      have y1 := F.lt h1; have y2 := F'.lt h1'
      rcases F'.place h1' with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨g', h5, -⟩ | ⟨g', -, h5, h6⟩
      · omega
      · omega
      · exact ⟨g', h5⟩
      · omega
    | right =>
      obtain ⟨p, h1, h2, h3⟩ := right_pos F hg
      obtain ⟨p', h1'⟩ := img tv h1
      have x1 := rim_cmp S1 S2 tv ht tt h1 kt h1' kt'
      have x2 := rim_cmp S1 S2 tv ha ta h1 ra h1' ra'
      have y1 := F.lt h1; have y2 := F'.lt h1'
      rcases F'.place h1' with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨g', -, h5, h6⟩ | ⟨g', h5, -⟩
      · omega
      · omega
      · omega
      · exact ⟨g', h5⟩
  · cases σ with
    | left =>
      obtain ⟨p, h1, h2, h3⟩ := left_pos F c1
      obtain ⟨p', h1', h2', h3'⟩ := left_pos F' c2
      obtain ⟨q, k1, k2, k3⟩ := left_pos F c3
      obtain ⟨q', k1', k2', k3'⟩ := left_pos F' c4
      have x1 := rim_cmp S1 S2 tv ht tt k1 kt k1' kt'
      have x2 := rim_cmp S1 S2 te ht tt h1 kt h1' kt'
      have x3 := rim_cmp S1 S2 tv he te k1 h1 k1' h1'
      have y1 := F.lt h1; have y2 := F'.lt h1'; have y3 := F.lt k1; have y4 := F'.lt k1'
      omega
    | right =>
      obtain ⟨p, h1, h2, h3⟩ := right_pos F c1
      obtain ⟨p', h1', h2', h3'⟩ := right_pos F' c2
      obtain ⟨q, k1, k2, k3⟩ := right_pos F c3
      obtain ⟨q', k1', k2', k3'⟩ := right_pos F' c4
      have x1 := rim_cmp S1 S2 tv ht tt k1 kt k1' kt'
      have x2 := rim_cmp S1 S2 te ht tt h1 kt h1' kt'
      have x3 := rim_cmp S1 S2 tv he te k1 h1 k1' h1'
      have y1 := F.lt h1; have y2 := F'.lt h1'; have y3 := F.lt k1; have y4 := F'.lt k1'
      omega

end CriticalFK.P1884
