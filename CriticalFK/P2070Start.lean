import CriticalFK.P2070Slice

/-! P2070: from the rim of a caller to its start in both codes (`start_two_sm`), and the first finite piece `rootStep`. After P1884Start. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P1649 P872 P873 P1514
open P866 hiding sideLen sourceAt
open P1801 (prts Work IsEnd Cover)
open P1884 (Smp End Op Work.known terminal_work alive_pos stop_last start_ex first_work left_pos right_pos)
open P965 (endOf sideLen)
open P1800 (port_mem)
open P865 (firstAt isRing ring_jump)

variable {c c' : FiniteChartCode} {A : Smp c} {B : Smp c'} {v v' w w' e e' δ k : ℕ} {n n' a a' : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

theorem rim_cmp2 (K : Kin c c') (S : Rm2 A B a a') (S' : Rm2 B A a' a) (tv : Tw2 A B v v') (he : End A e) (te : Tw2 A B e e') {p q p' q' : ℕ}
    (h1 : Rim A.x a p v) (h2 : Rim A.x a q e) (h3 : Rim B.x a' p' v') (h4 : Rim B.x a' q' e') : (p < q ↔ p' < q') ∧ (q < p ↔ q' < p') := by
  obtain ⟨m1, e1⟩ := P1805.rim_place h1
  obtain ⟨m2, e2⟩ := P1805.rim_place h2
  obtain ⟨m3, e3⟩ := P1805.rim_place h3
  obtain ⟨m4, e4⟩ := P1805.rim_place h4
  have a1 := (S _ _ tv m1).2 _ _ he te m2
  have a2 := (S' _ _ (K.twin_symm tv) m3).2 _ _ (tw_end2 K te he) (K.twin_symm te) m4
  rw [e1, e2, e3, e4] at a1
  rw [e1, e2, e3, e4] at a2
  have a3 : p = q ↔ p' = q' := by
    have u := tw_uniq2 K te he tv
    have val : ∀ {x : PalmSample} {a : S12.Address} {p v w}, Rim x a p v → Rim x a p w → v = w := fun ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => by
      cases hc.symm.trans hc'; exact Option.some.inj (h.symm.trans h')
    constructor
    · rintro rfl
      have h5 := u.1 (val h1 h2)
      rw [h5, e4] at e3; exact_mod_cast e3.symm
    · rintro rfl
      have h5 := u.2 (val h3 h4)
      rw [h5, e2] at e1; exact_mod_cast e1.symm
  omega

/-- The terminal of the mate. -/
theorem terminal_two (K : Kin c c') (hM : Mate c c' n n') {τ} (h : Work c A.x i (.terminal n τ) n) (B : Smp c') : ∃ τ', Work c' B.x i (.terminal n' τ') n' := by
  obtain ⟨r', hB⟩ := work_two K hM h B
  obtain ⟨r1, k1, k2, -⟩ := form_get K.form h.1
  obtain rfl : r1 = r' := Option.some.inj (k1.symm.trans hB.1)
  cases r1 with
  | terminal b t => obtain rfl : b = n' := hB.2.1; exact ⟨t, hB⟩
  | _ => exact k2.elim

/-- **The target is an end, with its twin.** -/
theorem target_two (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Work c A.x i r n) (B : Smp c') {R T S R' T' S' : ℕ} (F : Start A.x n R T S) (F' : Start B.x n' R' T' S') :
    ∃ t t', End A t ∧ Tw2 A B t t' ∧ Rim A.x n T t ∧ Rim B.x n' T' t' := by
  obtain ⟨i0, τ, h0⟩ := terminal_work K.normal.chains h
  obtain ⟨τ', hB⟩ := terminal_two K hM h0 B
  have back : ∀ {c : FiniteChartCode} (_ : Steady c) {A : Smp c} {n τ} (h0 : Work c A.x i0 (.terminal n τ) n) {R T S} (F : Start A.x n R T S) {z}, mosaicState A.x n (A.T i0) = some z → Rim A.x n T z.frame.target := by
    intro c hS A n τ h0 R T S F z hz
    refine (F.tgt _).1 ?_
    rcases Nat.eq_zero_or_pos (A.T i0) with h1 | h1
    · rw [h1] at hz; exact ⟨z, hz, rfl⟩
    · have H := alive_pos hS h0 h1
      obtain ⟨d, hd⟩ := H.1
      exact (isT_iff H ⟨_, P874.requestState_zero hd⟩ ⟨z, hz⟩).2 ⟨z, hz, rfl⟩
  obtain ⟨z, hz, hL⟩ := stop_last A h0
  obtain ⟨z', hz', hL'⟩ := stop_last B hB
  have hq : (i0, false, 0) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 h0.1).1 false (.inl rfl)
  have last : ∀ {c : FiniteChartCode} {A : Smp c} {z : PeelState (ST1.representative A.x.2.1.1.1)}, A.L (i0, false, 0) = z.frame.active :: z.frame.left.reverse ++ [z.frame.target] →
      endOf (A.L (i0, false, 0)) true = some z.frame.target := fun h => by rw [h]; exact List.getLast?_concat (l := _ :: _)
  have hE : End A z.frame.target := ⟨_, hq, _, last hL⟩
  have hR := back K.steady h0 F hz
  obtain ⟨t', ht⟩ := ex_tw2 K B hE (hC.rims _ _ _ A.hx n (Work.known h) _ (P1805.rim_place hR).1)
  have := twin_end2 K A.hx B.hx ht (last hL)
  obtain rfl := Option.some.inj ((last hL').symm.trans this)
  exact ⟨_, _, hE, ht, hR, back K.steady' hB F' hz'⟩

/-- **From the rim to the start.** -/
theorem start_two_sm (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Work c A.x i r n) (S1 : Rm2 A B n n') (S2 : Rm2 B A n' n) : Sm2 A B n n' 0 0 := by
  obtain ⟨R, T, S, F⟩ := start_ex K.steady K.normal.chains h
  obtain ⟨r', hB⟩ := work_two K hM h B
  obtain ⟨R', T', S', F'⟩ := start_ex K.steady' K.normal'.chains hB
  obtain ⟨t, t', ht, tt, kt, kt'⟩ := target_two K hC hM h B F F'
  obtain ⟨j, rj, hj, h0⟩ := first_work K.steady h
  obtain ⟨a, a', ha, ta, ka, ka'⟩ := act_two K hC hM hj B
  rw [h0] at ka; rw [zero_time2 K hM hj h0 B] at ka'
  have ra := (F.act _).1 ka
  have ra' := (F'.act _).1 ka'
  have f1 := F.hT; have f2 := F.hS; have f3 := F.len; have f4 := F.cyc
  have f1' := F'.hT; have f2' := F'.hS; have f3' := F'.len; have f4' := F'.cyc
  have st := rim_cmp2 K S1 S2 ta ht tt ra kt ra' kt'
  have img : ∀ {v v' p}, Tw2 A B v v' → Rim A.x n p v → ∃ p', Rim B.x n' p' v' := fun tv hp => P1805.place_rim (S1 _ _ tv (P1805.rim_place hp).1).1
  refine ⟨⟨a, a', ha, ta, ka, ka'⟩, fun v v' tv σ g hg => ?_, fun e e' v v' he te tv σ h h' g g' c1 c2 c3 c4 hlt => ?_⟩
  · cases σ with
    | left =>
      obtain ⟨p, h1, h2, h3⟩ := left_pos F hg
      obtain ⟨p', h1'⟩ := img tv h1
      have x1 := rim_cmp2 K S1 S2 tv ht tt h1 kt h1' kt'
      have x2 := rim_cmp2 K S1 S2 tv ha ta h1 ra h1' ra'
      have y1 := F.lt h1; have y2 := F'.lt h1'
      rcases F'.place h1' with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨g', h5, -⟩ | ⟨g', -, h5, h6⟩
      · omega
      · omega
      · exact ⟨g', h5⟩
      · omega
    | right =>
      obtain ⟨p, h1, h2, h3⟩ := right_pos F hg
      obtain ⟨p', h1'⟩ := img tv h1
      have x1 := rim_cmp2 K S1 S2 tv ht tt h1 kt h1' kt'
      have x2 := rim_cmp2 K S1 S2 tv ha ta h1 ra h1' ra'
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
      have x1 := rim_cmp2 K S1 S2 tv ht tt k1 kt k1' kt'
      have x2 := rim_cmp2 K S1 S2 te ht tt h1 kt h1' kt'
      have x3 := rim_cmp2 K S1 S2 tv he te k1 h1 k1' h1'
      have y1 := F.lt h1; have y2 := F'.lt h1'; have y3 := F.lt k1; have y4 := F'.lt k1'
      omega
    | right =>
      obtain ⟨p, h1, h2, h3⟩ := right_pos F c1
      obtain ⟨p', h1', h2', h3'⟩ := right_pos F' c2
      obtain ⟨q, k1, k2, k3⟩ := right_pos F c3
      obtain ⟨q', k1', k2', k3'⟩ := right_pos F' c4
      have x1 := rim_cmp2 K S1 S2 tv ht tt k1 kt k1' kt'
      have x2 := rim_cmp2 K S1 S2 te ht tt h1 kt h1' kt'
      have x3 := rim_cmp2 K S1 S2 tv he te k1 h1 k1' h1'
      have y1 := F.lt h1; have y2 := F'.lt h1'; have y3 := F.lt k1; have y4 := F'.lt k1'
      omega

/-- A sample as a bundle. -/
def smp (h : ∀ x P m, c.Realized x P m → P1801.OnceAll c x P m) {x P m} (hx : c.Realized x P m) : Smp c := ⟨x, P, m, hx, h _ _ _ hx⟩

/-- **The rims of the roots, and from the rim to the first step.** -/
theorem rootStep : RootStep := by
  intro c c' K hC hC' x P m x' P' m' hx hx'
  let A : Smp c := smp K.once hx
  let B : Smp c' := smp K.once' hx'
  refine ⟨fun hK => ?_, fun hK hK' => rim_red2 K hC hC' hK hK' A B, fun n n' i r hM hw S1 S2 => start_two_sm (A := A) (B := B) K hC hM hw S1 S2⟩
  obtain ⟨a', hM⟩ := mate_of K.form hK
  obtain rfl := mate_nil K hM
  exact rim_blue2 K hC hC' hK (mate_symm K.form hM).known A B

end CriticalFK.P2070
#print axioms CriticalFK.P2070.rootStep
