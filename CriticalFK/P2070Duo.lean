import CriticalFK.P2070Zero
import CriticalFK.P1884

/-! P2070: a sample A of c and a sample B of c' (after P1884Ops, P1884Step): ends and twins, times of operations, active slots (`act_two`), and the cut of an operation (`cuts_two`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P1801 (prts Work IsEnd Cover find_mem endAt stop_read port_shape ends_mem once)
open P1884 (Smp End Op Work.known op_over last_le op_lt op_apart jump_U act_bd head_act mem_prts root cut_at exists_kind ring_new sweep_new Mk)
open P965 (endOf sideLen)
open P1800 (labels)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c c' : FiniteChartCode} {A : Smp c} {B : Smp c'} {v v' w w' e e' δ k : ℕ} {n n' : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

abbrev Tw2 (A : Smp c) (B : Smp c') (v v' : ℕ) : Prop := Twin2 c A.x A.P A.m c' B.x B.P B.m v v'
abbrev Sm2 (A : Smp c) (B : Smp c') (n n' : S12.Address) (T T' : ℕ) : Prop := SameAt2 c A.x A.P A.m c' B.x B.P B.m n n' T T'
abbrev Rm2 (A : Smp c) (B : Smp c') (a a' : S12.Address) : Prop := Rims2 c A.x A.P A.m c' B.x B.P B.m a a'

theorem walk_two (K : Kin c c') (A : Smp c) (B : Smp c') : P1995.TwinWalk c A.x A.P A.m c' B.x B.P B.m := K.walk _ _ _ _ _ _ A.hx B.hx

theorem tw_end2 (K : Kin c c') (h : Tw2 A B v v') (he : End A v) : End B v' := let ⟨q, hq, l, hl⟩ := he; ⟨q, K_mem K hq, l, twin_end2 K A.hx B.hx h hl⟩

/-- The twin of an end is unique. -/
theorem tw_uniq2 (K : Kin c c') (h : Tw2 A B e e') (he : End A e) (h' : Tw2 A B v v') : v = e ↔ v' = e' := by
  obtain ⟨q, hq, l, hl⟩ := id he
  constructor
  · rintro rfl
    exact Option.some.inj ((twin_end2 K A.hx B.hx h' hl).symm.trans (twin_end2 K A.hx B.hx h hl))
  · rintro rfl
    exact Option.some.inj ((twin_end2 K.symm B.hx A.hx (K.twin_symm h') (twin_end2 K A.hx B.hx h hl)).symm.trans hl)

theorem ex_tw2 (K : Kin c c') (B : Smp c') (he : End A e) (h : ∃ s ∈ prts c, s.2.1 = true ∧ e ∈ A.L s) : ∃ e', Tw2 A B e e' := by
  obtain ⟨q, hq, l, hl⟩ := he
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨e', h4, -⟩ := end_twin2 K A.hx B.hx h1 h2 h3 hq hl
  exact ⟨e', h4⟩

/-- The order of positions in one source port, against an end, passes to the twins. -/
theorem near_lt2 (K : Kin c c') (hs : s ∈ prts c) {δ δ' ε ε' : ℕ} (he : End A e) (h1 : (e, ε) ∈ A.I s) (h1' : (e', ε') ∈ B.I s) (h : Tw2 A B e e')
    (hN : Near2 c A.x A.P A.m c' B.x B.P B.m s δ δ') : (ε < δ ↔ ε' < δ') ∧ (δ < ε ↔ δ' < ε') := by
  obtain ⟨q, hq, l, hl⟩ := he
  have hl' := twin_end2 K A.hx B.hx h hl
  have h3 := hN q l
  unfold endAt at h3
  unfold labels at hl hl'
  rw [hl, hl', Option.bind_some, Option.bind_some, find_mem (A.once.nodup s hs) h1, find_mem (B.once.nodup s (K_mem K hs)) h1'] at h3
  simp only [Option.map_some, Option.some.injEq] at h3
  exact ⟨by rw [← compare_lt_iff_lt, h3, compare_lt_iff_lt], by rw [← compare_gt_iff_gt (a := ε), h3, compare_gt_iff_gt]⟩

/-! ### Times -/

theorem op_two (K : Kin c c') (hM : Mate c c' n n') (h : Op c n i r) : ∃ r', Op c' n' i r' ∧ P1995.SameRequest r r' := by
  obtain ⟨r', k1, k2, -⟩ := form_get K.form h.1
  exact ⟨r', ⟨k1, (mate_inj K.form (mate_address K.form h.1 k1) hM).1 h.2.1, by rw [SR.sweep k2, SR.jump k2]; exact h.2.2⟩, k2⟩

theorem work_two (K : Kin c c') (hM : Mate c c' n n') (h : Work c A.x i r n) (B : Smp c') : ∃ r', Work c' B.x i r' n' := work_mate K A.hx B.hx h hM

theorem time_lt2 (K : Kin c c') (A : Smp c) (B : Smp c') (h : Work c A.x i r n) (h' : Work c A.x j r' n) : A.T i < A.T j ↔ B.T i < B.T j :=
  (order_two (walk_two K A B) h'.1 h.1 h'.2.2.1 h.2.2.1 (h'.2.1.trans h.2.1.symm)).1
theorem time_eq2 (K : Kin c c') (A : Smp c) (B : Smp c') (h : Work c A.x i r n) (h' : Work c A.x j r' n) : A.T i = A.T j ↔ B.T i = B.T j :=
  (order_two (walk_two K A B) h'.1 h.1 h'.2.2.1 h.2.2.1 (h'.2.1.trans h.2.1.symm)).2

theorem zero_time2 (K : Kin c c') (hM : Mate c c' n n') (h : Work c A.x i r n) (h0 : A.T i = 0) (B : Smp c') : B.T i = 0 := by
  by_contra hne
  obtain ⟨r', hB⟩ := work_two K hM h B
  obtain ⟨j, rj', hj', h1, h2⟩ := op_over K.steady' B hB (Nat.pos_of_ne_zero hne)
  obtain ⟨rj, hj, -⟩ := op_two K.symm (mate_symm K.form hM) hj'
  have := (time_lt2 K A B hj.work h).2 (by omega)
  omega

/-- The operation before, the same in both codes. -/
theorem before_two (K : Kin c c') (hM : Mate c c' n n') (h : Work c A.x i r n) (hpos : 0 < A.T i) (B : Smp c') :
    ∃ j rj, Op c n j rj ∧ A.T j < A.T i ∧ A.U j = A.T i ∧ B.U j = B.T i := by
  obtain ⟨j, rj, hj, h1, h2⟩ := op_over K.steady A h (l := A.T i - 1) (by omega)
  have hlt : A.T j < A.T i := by omega
  have hU : A.U j = A.T i := by have := last_le A hj h hlt; omega
  refine ⟨j, rj, hj, hlt, hU, ?_⟩
  obtain ⟨r', hB⟩ := work_two K hM h B
  obtain ⟨rj', hj', sj⟩ := op_two K hM hj
  have hlt' := (time_lt2 K A B hj.work h).1 hlt
  have hle' := last_le B hj' hB hlt'
  by_contra hne
  obtain ⟨j2, rj2', hj2', h3, h4⟩ := op_over K.steady' B hB (l := B.T i - 1) (by omega)
  obtain ⟨rj2, hj2, sj2⟩ := op_two K.symm (mate_symm K.form hM) hj2'
  have hlt2 : B.T j2 < B.T i := by omega
  have hU2 := last_le B hj2' hB hlt2
  have hjj : j ≠ j2 := by rintro rfl; omega
  have hlt3 := (time_lt2 K A B hj2.work h).2 hlt2
  have a1 := op_lt A hj2
  have a2 := op_lt B hj'
  have a3 := op_lt A hj
  have o1 := time_lt2 K A B hj2.work hj.work
  have o3 := time_eq2 K A B hj.work hj2.work
  rcases op_apart A hj hj2 hjj with g | g | ⟨g, g1, g2⟩
  · omega
  · have := o1.1 (by omega)
    rcases op_apart B hj' hj2' hjj with g' | g' | g'
    · omega
    · omega
    · have := g'.1; omega
  · have := o3.1 g
    have := jump_U B hj' ((SR.jump sj).trans g1); have := jump_U B hj2' ((SR.jump sj2).symm.trans g2)
    omega

/-- **The active slots are ends and twins.** -/
theorem act_two (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Work c A.x i r n) (B : Smp c') :
    ∃ e e', End A e ∧ Tw2 A B e e' ∧ IsA A.x n (A.T i) e ∧ IsA B.x n' (B.T i) e' := by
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
  obtain ⟨v', hv'⟩ := ex_tw2 K B he (hC.ops _ _ _ A.hx i r n h.1 h.2.1 h.2.2.1 v (act_bd A h (hT ▸ hA)))
  obtain ⟨rj', hj'⟩ := work_two K hM hj B
  have hB := head_act B hj' (.inl rfl) (twin_end2 K A.hx B.hx hv' hv)
  rw [hT] at hA
  rw [(time_eq2 K A B hj h).1 hT] at hB
  exact ⟨v, v', he, hv', hA, hB⟩

/-- **The same end cuts both sides.** -/
theorem cuts_two (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Op c n i r) (h' : Op c' n' i r') (hr : P1995.SameRequest r r') (A : Smp c) (B : Smp c') (σ : F14.Side) :
    (∀ g v, On A.x n (A.T i) σ g v → Bd A.x n (A.U i) v) ∧ (∀ g v, On B.x n' (B.T i) σ g v → Bd B.x n' (B.U i) v) ∨
    ∃ e e' h h', End A e ∧ Tw2 A B e e' ∧ On A.x n (A.T i) σ h e ∧ On B.x n' (B.T i) σ h' e' ∧
      (∀ g v, On A.x n (A.T i) σ g v → (¬ Bd A.x n (A.U i) v ↔ h ≤ g)) ∧ ∀ g v, On B.x n' (B.T i) σ g v → (¬ Bd B.x n' (B.U i) v ↔ h' ≤ g) := by
  obtain ⟨j, rj, hj, hT, hji, hh⟩ := root A h
  obtain ⟨rj', hj', sj⟩ := op_two K hM hj
  obtain ⟨k, hk, rfl⟩ := exists_kind σ
  obtain ⟨v, hv⟩ := hh k hk
  have hT' : B.T j = B.T i := (time_eq2 K A B hj.work h.work).1 hT
  have hU : A.U j = A.U i ∧ B.U j = B.U i := by
    rcases hji with rfl | ⟨h1, h2⟩
    · exact ⟨rfl, rfl⟩
    · have a1 := jump_U A hj (ring_jump h2).1; have a2 := jump_U A h (ring_jump h1).1
      have a3 := jump_U B hj' (ring_jump (ring_same sj h2)).1; have a4 := jump_U B h' (ring_jump (ring_same hr h1)).1
      omega
  rw [← hT, ← hT', ← hU.1, ← hU.2]
  have hne : A.I (j, false, k) ≠ [] := by intro h; simp [endOf, Smp.L, labels, h] at hv
  have hq := mem_prts A hne
  have H := (hj.states A).1
  have H' := (hj'.states B).1
  have cov : ∀ {v}, Bd A.x n (A.T j) v → ∃ s ∈ prts c, s.2.1 = true ∧ v ∈ A.L s := fun hv => hC.ops _ _ _ A.hx j rj n hj.1 hj.2.1 hj.moves _ hv
  obtain ⟨v', hv'⟩ := ex_tw2 K B ⟨_, hq, _, hv⟩ (cov ((head_act A hj.work hk hv).bd H))
  have hne' : B.I (j, false, k) ≠ [] := by
    have := twin_end2 K A.hx B.hx hv' hv
    intro h; simp [endOf, labels, h] at this
  obtain ⟨ℓ, hℓ, hA⟩ := cut_at A hj hk hne
  obtain ⟨ℓ', hℓ', hB⟩ := cut_at B hj' hk hne'
  have hE : End A ℓ := ⟨_, hq, _, hℓ⟩
  obtain ⟨ℓ1, h1⟩ := ex_tw2 K B hE (cov (by rcases hA with hA | ⟨h, hA, -⟩; exacts [hA.1.bd H, hA.bd H]))
  obtain rfl : ℓ1 = ℓ' := Option.some.inj ((twin_end2 K A.hx B.hx h1 hℓ).symm.trans hℓ')
  obtain ⟨e, e', q1, q2, q3, q4⟩ := act_two K hC hM hj.work B
  have q := tw_uniq2 K q2 q1 h1
  rcases hA with ⟨a1, a2⟩ | ⟨h, a1, a2⟩ <;> rcases hB with ⟨b1, b2⟩ | ⟨h', b1, b2⟩
  · exact .inl ⟨a2, b2⟩
  · exact (b1.not_a H' (q.1 (a1.val q3) ▸ q4)).elim
  · exact (a1.not_a H (q.2 (b1.val q4) ▸ q3)).elim
  · exact .inr ⟨ℓ, ℓ1, h, h', hE, h1, a1, b1, a2, b2⟩

/-- The side of a ring is the same in both codes. -/
theorem side_op (K : Kin c c') (h : Op c n j r) (h' : Op c' n' j r') (hr : r.isJump = true) (hr' : r'.isJump = true) (A : Smp c) (B : Smp c')
    {e : PeelEvent (ST1.representative A.x.2.1.1.1)} {e' : PeelEvent (ST1.representative B.x.2.1.1.1)}
    (he : (mosaicTrace A.x n)[A.T j]? = some e) (he' : (mosaicTrace B.x n')[B.T j]? = some e') : e.step.side = e'.step.side := by
  obtain ⟨hj, rfl, -⟩ := h
  obtain ⟨hj', rfl, -⟩ := h'
  exact side_two (walk_two K A B) A.hx B.hx hj hj' hr hr' he he'

theorem mk_two (K : Kin c c') (hM : Mate c c' n n') (h : Op c n i r) (hr : P1995.SameRequest r r') (H : Mk A n i r s) (B : Smp c') : Mk B n' i r' s := by
  rcases H with H | ⟨h1, h2, r1, h3, h4, h5, h6⟩
  · exact .inl ⟨(SR.sweep hr).trans H.1, H.2⟩
  · have hj : Op c n s.1 r1 := ⟨h3, h5, .inr (ring_jump h4).1⟩
    obtain ⟨r1', hj', s1⟩ := op_two K hM hj
    exact .inr ⟨ring_same hr h1, h2, r1', hj'.1, ring_same s1 h4, hj'.2.1, (time_eq2 K A B hj.work h.work).1 h6⟩

end CriticalFK.P2070
