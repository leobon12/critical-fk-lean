import CriticalFK.P2070Duo

/-! P2070: one operation of both codes in step (`step_two`), and all operations (`ops_two`). After P1884Step, P1884Ops. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P1801 (prts Work IsEnd Cover port_shape)
open P1884 (Smp End Op op_over last_le op_lt op_apart jump_U ring_new sweep_new Mk mk_new made lab unlab)
open P965 (endOf sideLen)
open P1793 (sd)
open P1804 (st sp)
open P865 (firstAt isRing ring_jump)

variable {c c' : FiniteChartCode} {A : Smp c} {B : Smp c'} {v v' w w' e e' δ k : ℕ} {n n' : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

/-- **New slots, in the order of their ports.** -/
theorem new_order2 (K : Kin c c') (hM : Mate c c' n n') (h : Op c n i r) (h' : Op c' n' i r') (hr : P1995.SameRequest r r') {σ : F14.Side} {ε ε' δ' g g' g1 g1' : ℕ} {t : BoundaryPort}
    (Hs : Mk A n i r s) (Ht : Mk A n i r t) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (ht : t ∈ prts c) (hto : t.2.1 = true) (hv : (v, δ) ∈ A.I s) (hv' : (v', δ') ∈ B.I s) (he : (e, ε) ∈ A.I t) (he' : (e', ε') ∈ B.I t)
    (c1 : On A.x n (A.U i) σ g v) (c2 : On B.x n' (B.U i) σ g' v') (c3 : On A.x n (A.U i) σ g1 e) (c4 : On B.x n' (B.U i) σ g1' e')
    (hN : s = t → (ε < δ ↔ ε' < δ') ∧ (δ < ε ↔ δ' < ε')) : g1 < g → g1' < g' := by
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
    have h1' : r'.isSweep = true := (SR.sweep hr).trans h1
    have a1 := (sweep_new A h h1 hk hv).2.2 _ _ c1
    have a2 := (sweep_new B h' h1' hk hv').2.2 _ _ c2
    have a3 := (sweep_new A h h1 hk' he).2.2 _ _ c3
    have a4 := (sweep_new B h' h1' hk' he').2.2 _ _ c4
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
    obtain ⟨r1', lj, s1⟩ := op_two K hM hj
    obtain ⟨r2', lj', s2⟩ := op_two K hM hj'
    have l4 := ring_same s1 h4
    have l4' := ring_same s2 h4'
    have t1 : B.T j = B.T i := (time_eq2 K A B hj.work h.work).1 h6
    have t2 : B.T j' = B.T i := (time_eq2 K A B hj'.work h.work).1 h6'
    have a0 := jump_U A h (ring_jump h1).1; have b0 := jump_U B h' (ring_jump (ring_same hr h1)).1
    have a1 := jump_U A hj (ring_jump h4).1; have b1 := jump_U B lj (ring_jump l4).1
    have a2 := jump_U A hj' (ring_jump h4').1; have b2 := jump_U B lj' (ring_jump l4').1
    obtain ⟨e1, s1, runs1, p1, q1, -, -, l1, m1⟩ := ring_new A hj h4 hv
    obtain ⟨e2, s2, runs2, p2, q2, -, -, l2, m2⟩ := ring_new B lj l4 hv'
    obtain ⟨e3, s3, runs3, p3, q3, -, -, l3, m3⟩ := ring_new A hj' h4' he
    obtain ⟨e4, s4, runs4, p4, q4, -, -, l4, m4⟩ := ring_new B lj' l4' he'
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
      have w := start_two (walk_two K A B) i1 i2 (h6'.trans h6.symm)
      have w1 := P1883.slice_apart A.adm i1 i2 hjj (h6.trans h6'.symm)
      have w2 := P1883.slice_apart B.adm (ring_mate K hM i1) (ring_mate K hM i2) hjj (t1.trans t2.symm)
      split_ifs at m1 m2 m3 m4 <;> omega

/-- An old slot which stays, stays in both codes. -/
theorem stay_two (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Op c n i r) (h' : Op c' n' i r') (hr : P1995.SameRequest r r') (S : Sm2 A B n n' (A.T i) (B.T i)) (S' : Sm2 B A n' n (B.T i) (A.T i))
    (hT : Tw2 A B v v') {σ : F14.Side} {g : ℕ}
    (hg : On A.x n (A.T i) σ g v) (hU : Bd A.x n (A.U i) v) : ∃ g', On B.x n' (B.T i) σ g' v' ∧ Bd B.x n' (B.U i) v' := by
  obtain ⟨g', hg'⟩ := S.side _ _ hT _ _ hg
  refine ⟨g', hg', ?_⟩
  rcases cuts_two K hC hM h h' hr A B σ with ⟨-, h2⟩ | ⟨e, e', h1, h1', he, ht, k1, k2, k3, k4⟩
  · exact h2 _ _ hg'
  · by_contra hn
    have a1 := (k4 _ _ hg').1 hn
    have a2 := (k3 _ _ hg).not.1 (not_not_intro hU)
    rcases a1.eq_or_lt with rfl | a1
    · obtain rfl := hg'.val k2
      obtain rfl := (tw_uniq2 K ht he hT).2 rfl
      exact a2 (hg.uniq (h.states A).1 k1).2.ge
    · have := S'.order _ _ _ _ (tw_end2 K ht he) (K.twin_symm ht) (K.twin_symm hT) _ _ _ _ _ k2 k1 hg' hg a1
      omega

/-- **One operation.** -/
theorem step_two (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Op c n i r) (h' : Op c' n' i r') (hr : P1995.SameRequest r r')
    (S : Sm2 A B n n' (A.T i) (B.T i)) (S' : Sm2 B A n' n (B.T i) (A.T i))
    (hact : ∃ e e', End A e ∧ Tw2 A B e e' ∧ IsA A.x n (A.U i) e ∧ IsA B.x n' (B.U i) e') : Sm2 A B n n' (A.U i) (B.U i) := by
  obtain ⟨H, hlt, hT, hU⟩ := h.states A
  obtain ⟨H', hlt', hT', hU'⟩ := h'.states B
  obtain ⟨α, α', hα, tα, aα, aα'⟩ := hact
  have noA : ∀ {v v' σ g}, Tw2 A B v v' → On A.x n (A.U i) σ g v → ¬ IsA B.x n' (B.U i) v' := fun ht hg h1 =>
    hg.not_a H ((tw_uniq2 K tα hα ht).2 (h1.val aα') ▸ aα)
  have maker : ∀ {v s}, s ∈ prts c → s.2.1 = true → v ∈ A.L s → Bd A.x n (A.U i) v → ¬ Bd A.x n (A.T i) v → Mk A n i r s := fun hs ho hv h1 h2 => made A h h1 h2 hs ho hv
  -- the image of an old slot, and of a new one
  have old : ∀ {v v' σ g}, Tw2 A B v v' → On A.x n (A.U i) σ g v → Bd A.x n (A.T i) v → ∃ g', On A.x n (A.T i) σ g v ∧ On B.x n' (B.T i) σ g' v' ∧ On B.x n' (B.U i) σ g' v' := by
    intro v v' σ g ht hg hv
    obtain ⟨h1, h2⟩ := hg.old H hlt.le hT
    have h3 := h2 (h1.1 hv)
    obtain ⟨g', h4, h5⟩ := stay_two K hC hM h h' hr S S' ht h3 (hg.bd H)
    obtain ⟨h6, -⟩ := h4.later H' hlt' hU'
    exact ⟨g', h3, h4, h4.new H' hlt'.le hU' ((h6.1 h5).resolve_right (noA ht hg))⟩
  have new : ∀ {v v' σ g}, Tw2 A B v v' → On A.x n (A.U i) σ g v → ¬ Bd A.x n (A.T i) v → ¬ Bd B.x n' (B.T i) v' ∧ ∃ g', On B.x n' (B.U i) σ g' v' := by
    intro v v' σ g ht hg hv
    obtain ⟨s, hs, ho, δ, δ', d1, d2, -⟩ := id ht
    have M := maker hs ho (lab d1) (hg.bd H) hv
    have M' := mk_two K hM h hr M B
    obtain ⟨n1, n2⟩ := mk_new M' h' (K_mem K hs) ho d2
    refine ⟨n1, ?_⟩
    rcases (bd_iff H').1 n2 with h1 | h1 | ⟨σ', g', h1⟩
    · exact (noA ht hg h1).elim
    · exact (n1 (((isT_iff H' hT' hU').2 h1).bd H')).elim
    · refine ⟨g', ?_⟩
      suffices σ' = σ from this ▸ h1
      obtain ⟨j, o, k⟩ := s
      obtain rfl : o = true := ho
      rcases M with ⟨q1, q2⟩ | ⟨q1, q2, r1, q3, q4, q5, q6⟩
      · dsimp only at q2; subst q2
        rw [((sweep_new A h q1 (port_shape hs).2 d1).2.2 _ _ hg).1, ((sweep_new B h' ((SR.sweep hr).trans q1) (port_shape hs).2 d2).2.2 _ _ h1).1]
      · dsimp only at q2 q3 q6; subst q2
        have hj : Op c n j r1 := ⟨q3, q5, .inr (ring_jump q4).1⟩
        obtain ⟨r1', hj', sj⟩ := op_two K hM hj
        have q4' := ring_same sj q4
        have t1 : B.T j = B.T i := (time_eq2 K A B hj.work h.work).1 q6
        have a0 := jump_U A h (ring_jump q1).1; have b0 := jump_U B h' (ring_jump (ring_same hr q1)).1
        have a1 := jump_U A hj (ring_jump q4).1; have b1 := jump_U B hj' (ring_jump q4').1
        obtain ⟨e1, s1, runs1, p1, w1, -, -, -, m1⟩ := ring_new A hj q4 d1
        obtain ⟨e2, s2, runs2, p2, w2, -, -, -, m2⟩ := ring_new B hj' q4' d2
        have := side_op K hj hj' (ring_jump q4).1 (ring_jump q4').1 A B p1 p2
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
        refine new_order2 K hM h h' hr (maker hs ho (lab d1) (c3.bd H) bv) (maker ht hto (lab f1) (c1.bd H) be) hs ho ht hto d1 d2 f1 f2 c3 c4 c1 c2 ?_ hlt1
        rintro rfl
        exact near_lt2 K hs he f1 f2 te hN

/-- **All operations.** -/
theorem ops_two (K : Kin c c') (hC : Cover c) (hC' : Cover c') (hM : Mate c c' n n') (S : Sm2 A B n n' 0 0) (S' : Sm2 B A n' n 0 0) (h : Work c A.x i r n) :
    Sm2 A B n n' (A.T i) (B.T i) ∧ Sm2 B A n' n (B.T i) (A.T i) := by
  induction hN : A.T i using Nat.strong_induction_on generalizing i r with
  | _ N ih =>
  subst hN
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [zero_time2 K hM h h0 B, h0]; exact ⟨S, S'⟩
  · obtain ⟨j, rj, hj, h1, h2, h3⟩ := before_two K hM h h0 B
    obtain ⟨S1, S2⟩ := ih _ h1 hj.work rfl
    obtain ⟨rj', hj', sj⟩ := op_two K hM hj
    obtain ⟨r', hB⟩ := work_two K hM h B
    have hM' := mate_symm K.form hM
    rw [← h2, ← h3]
    refine ⟨step_two K hC hM hj hj' sj S1 S2 ?_, step_two K.symm hC' hM' hj' hj (sameRequest_symm sj) S2 S1 ?_⟩
    · rw [h2, h3]; exact act_two K hC hM h B
    · rw [h2, h3]; exact act_two K.symm hC' hM' hB A

end CriticalFK.P2070
#print axioms CriticalFK.P2070.ops_two
