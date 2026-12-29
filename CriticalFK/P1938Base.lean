import CriticalFK.P1885Plan

/-! P1938: `P1885.Gap7`, two neighbours of a source which a sweep makes, both ends. This file: one sample. The labels of the source are the new active slot and the slots of its side
from the least length up (`new_iff`); so one of the two is the slot below the active slot or the slot above the last label, and an end of a consumer (`pair_cases`). A consumer of
the same caller: `own_place`; otherwise the slot goes to the rim of a child (`split`), and `kid_spot` gives its place there. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1938
open I01 S08 P866 P1649 P872 P873 P1514 P1801 P1884 P1885
open P965 (endOf sideLen low)
open P1800 (labels)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {v w x y e δ a b k g : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest}

/-! ### The labels of a sweep -/

/-- The source of a sweep: the active slot and the slots of the side `k` which are new. -/
theorem new_iff (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) :
    (v, δ) ∈ A.I (i, true, k) ↔ ¬ Bd A.x n (A.T i) v ∧ (δ = 0 ∧ IsA A.x n (A.U i) v ∨ ∃ g, g + δ = sideLen A.x n (A.U i) (sd k) ∧ On A.x n (A.U i) (sd k) g v) := by
  obtain ⟨-, -, ⟨z, hz⟩, w, hw⟩ := h.states A
  obtain ⟨hi, rfl, -⟩ := h
  cases r with
  | sweep n t u =>
    have e1 : A.T i = _ := firstAt_eq hi
    have e2 : A.U i = _ := lastAt_eq hi
    have hz' : (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep n t u)).before = some z := by rw [e1] at hz; exact hz
    have hw' : (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep n t u)).after = some w := by rw [e2] at hw; exact hw
    have ho : (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by
      simp only [MosaicPiece.outputs, request_eq, hz', hw']
    have hI : A.I (i, true, k) = (sideLabels w.frame (sd k)).filter (fun a => a.1 ∉ z.disk.boundary) := by
      unfold Smp.I
      rw [P1648.port_read hi]
      simp only [ite_true, ho]
      rcases hk with rfl | rfl <;> rfl
    have hz : mosaicState A.x n (A.T i) = some z := hz
    have hw : mosaicState A.x n (A.U i) = some w := hw
    have b1 : Bd A.x n (A.T i) v ↔ v ∈ z.disk.boundary := ⟨fun ⟨z', h1, h2⟩ => by cases hz.symm.trans h1; exact h2, fun h => ⟨z, hz, h⟩⟩
    have b2 : IsA A.x n (A.U i) v ↔ v = w.frame.active := ⟨fun ⟨z', h1, h2⟩ => by cases hw.symm.trans h1; exact h2.symm, fun h => ⟨w, hw, h.symm⟩⟩
    have b3 : ∀ g, On A.x n (A.U i) (sd k) g v ↔ (w.frame.sideList (sd k))[g]? = some v := fun g =>
      ⟨fun ⟨z', h1, h2⟩ => by cases hw.symm.trans h1; exact h2, fun h => ⟨w, hw, h⟩⟩
    change _ ↔ ¬ Bd A.x n (A.T i) v ∧ (δ = 0 ∧ IsA A.x n (A.U i) v ∨ ∃ g, g + δ = sideLen A.x n (A.U i) (sd k) ∧ On A.x n (A.U i) (sd k) g v)
    rw [hI, List.mem_filter, P1649.mem_sideLabels, b1, b2, P1649.sideLen_eq hw]
    simp only [b3, decide_eq_true_eq]
    tauto
  | _ => cases hr

/-- The first label has the least position. -/
theorem head_least (A : Smp c) {s : BoundaryPort} (hs : s ∈ prts c) (ho : s.2.1 = true) (h : endOf (A.L s) false = some v) (h1 : (v, a) ∈ A.I s) (h2 : (w, b) ∈ A.I s) : a ≤ b := by
  have S := A.once.sorted s hs ho
  have N := A.once.nodup s hs
  change (A.I s).Pairwise _ at S
  change ((A.I s).map Prod.fst).Nodup at N
  have h : ((A.I s).map Prod.fst).head? = some v := h
  cases hI : A.I s with
  | nil => rw [hI] at h1; cases h1
  | cons z I =>
    rw [hI] at h1 h2 S h N
    have hz : z.1 = v := by simpa using h
    obtain rfl : (v, a) = z := once N h1 List.mem_cons_self hz.symm
    rcases List.mem_cons.1 h2 with h3 | h3
    · cases h3; exact le_rfl
    · exact ((List.pairwise_cons.1 S).1 _ h3).le

theorem last_most (A : Smp c) {s : BoundaryPort} (hs : s ∈ prts c) (ho : s.2.1 = true) (h : endOf (A.L s) true = some v) (h1 : (v, a) ∈ A.I s) (h2 : (w, b) ∈ A.I s) : b ≤ a := by
  have S := A.once.sorted s hs ho
  have N := A.once.nodup s hs
  by_cases hw : w = v
  · subst hw; exact (congrArg Prod.snd (once N h1 h2 rfl)).ge
  · obtain ⟨d, h3, h4⟩ := last_pos S h h2 hw
    have := congrArg Prod.snd (once N h1 h3 rfl)
    dsimp only at this; omega

/-- **Two neighbours of the source of a sweep, one an end of this source, the other an end**: the slot below the active slot, or the slot above the last label, is an end of a consumer. -/
theorem pair_cases (A : Smp c) (J : Joint c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) (hs : (i, true, k) ∈ prts c)
    (hA : ∀ σ v, On A.x n (A.T i) σ (sideLen A.x n (A.U i) σ) v → ¬ IsA A.x n (A.U i) v) (hL : low A.x n (A.T i) (A.U i) (sd k) + 1 ≠ sideLen A.x n (A.U i) (sd k))
    (hN : Nxt c A.x A.P A.m (i, true, k) x y) (hx : IsEnd c A.x A.P A.m x) (hy : IsEnd c A.x A.P A.m y) (hE : SEnd c A.x A.P A.m x ∨ SEnd c A.x A.P A.m y) :
    (∃ g, On A.x n (A.U i) (sd k) g y ∧ g + 1 = sideLen A.x n (A.U i) (sd k) ∧ ¬ Bd A.x n (A.T i) y ∧ ∃ b, CEnd c A.x A.P A.m b y) ∨
    ∃ g, On A.x n (A.U i) (sd k) g x ∧ g = low A.x n (A.T i) (A.U i) (sd k) + 1 ∧ ¬ Bd A.x n (A.T i) x ∧ ∃ b, CEnd c A.x A.P A.m b x := by
  obtain ⟨a, b, h1, h2, hab, hno⟩ := hN
  have h1 : (x, a) ∈ A.I (i, true, k) := h1
  have h2 : (y, b) ∈ A.I (i, true, k) := h2
  have hno : ∀ u d, (u, d) ∈ A.I (i, true, k) → ¬ (a < d ∧ d < b) := hno
  obtain ⟨H, hlt, hT, w, hw⟩ := h.states A
  have hlow := low_le (x := A.x) (n := n) hlt.le le_rfl (sd k)
  have new : ∀ {g v}, On A.x n (A.U i) (sd k) g v → (¬ Bd A.x n (A.T i) v ↔ low A.x n (A.T i) (A.U i) (sd k) ≤ g) := fun hg => by rw [(hg.old H hlt.le hT).1.not, not_lt]
  -- the slot at a height
  have slot : ∀ g, low A.x n (A.T i) (A.U i) (sd k) ≤ g → g < sideLen A.x n (A.U i) (sd k) → ∃ v, (v, sideLen A.x n (A.U i) (sd k) - g) ∈ A.I (i, true, k) := fun g h3 h4 => by
    obtain ⟨v, hv⟩ := on_exists h4
    exact ⟨v, (new_iff A h hr hk).2 ⟨(new hv).2 h3, .inr ⟨g, by omega, hv⟩⟩⟩
  have act : (w.frame.active, 0) ∈ A.I (i, true, k) := by
    have ha : IsA A.x n (A.U i) w.frame.active := ⟨w, hw, rfl⟩
    refine (new_iff A h hr hk).2 ⟨fun hb => ?_, .inl ⟨rfl, ha⟩⟩
    obtain ⟨σ, hσ⟩ := ha.old H hlt hb
    exact hA _ _ hσ ha
  obtain ⟨n2, ⟨hb0, -⟩ | ⟨g, hg, oy⟩⟩ := (new_iff A h hr hk).1 h2
  · omega
  have lg := (new oy).1 n2
  have hb : b = a + 1 := by
    by_contra hne
    obtain ⟨v, hv⟩ := slot (sideLen A.x n (A.U i) (sd k) - a - 1) (by omega) (by omega)
    exact hno _ _ hv (by omega)
  subst hb
  have lastlow : endOf (A.L (i, true, k)) true = some y → g = low A.x n (A.T i) (A.U i) (sd k) := fun hl => by
    obtain ⟨v, hv⟩ := slot _ le_rfl (lg.trans_lt oy.len)
    have := last_most A hs rfl hl h2 hv
    have := oy.len
    omega
  have firsta : endOf (A.L (i, true, k)) false = some x → a = 0 := fun hl => by
    have := head_least A hs rfl hl h1 act; omega
  have fx : SEnd c A.x A.P A.m x → a = 0 := fun hE => by
    obtain ⟨l, hl⟩ := J.own _ _ _ A.hx _ hs rfl x (lab h1) hE
    cases l with
    | false => exact firsta hl
    | true => have := last_most A hs rfl hl h1 h2; omega
  have fy : SEnd c A.x A.P A.m y → g = low A.x n (A.T i) (A.U i) (sd k) := fun hE => by
    obtain ⟨l, hl⟩ := J.own _ _ _ A.hx _ hs rfl y (lab h2) hE
    cases l with
    | false => have := head_least A hs rfl hl h2 h1; omega
    | true => exact lastlow hl
  rcases hE with hE | hE
  · have ha := fx hE
    subst ha
    refine .inl ⟨g, oy, by omega, n2, ?_⟩
    rcases isEnd_cases hy with h3 | h3
    · have := fy h3; omega
    · exact h3
  · have hg' := fy hE
    have ha : a ≠ 0 := fun ha => by omega
    obtain ⟨n1, ⟨h0, -⟩ | ⟨g', hg1, ox⟩⟩ := (new_iff A h hr hk).1 h1
    · omega
    refine .inr ⟨g', ox, by omega, n1, ?_⟩
    rcases isEnd_cases hx with h3 | h3
    · exact (ha (fx h3)).elim
    · exact h3

/-! ### Callers -/

/-- After an operation another one begins, or the terminal. -/
theorem next_op (hS : Steady c) (hN : P865.Chains c) (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) : ∃ i0 r0, Work c A.x i0 r0 n ∧ A.T i0 = A.U i := by
  obtain ⟨i0, t, h0⟩ := terminal_work hN (h.work (x := A.x))
  have hle : A.U i ≤ A.T i0 := by
    have hne : i ≠ i0 := by rintro rfl; cases h.1.symm.trans h0.1; cases hr
    obtain ⟨hi, ha, -, -⟩ := id h0
    obtain ⟨h1, h2, h3⟩ := id h
    have hs := A.adm.separate i r i0 _ h1 hi hne
    rw [show A.T i0 = _ from firstAt_eq hi, show A.U i = _ from lastAt_eq h1]
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]
  rcases hle.eq_or_lt with h1 | h1
  · exact ⟨i0, _, h0, h1.symm⟩
  obtain ⟨j, rj, hj, h2, h3⟩ := op_over hS A h0 h1
  refine ⟨j, rj, hj.work, ?_⟩
  have hij : i ≠ j := by rintro rfl; omega
  have := op_lt A h
  rcases op_apart A h hj hij with h4 | h4 | ⟨-, h4, -⟩
  · omega
  · omega
  · cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]

theorem term_occ {t : MosaicTime} (hi : (P865.reqs c)[i]? = some (MosaicRequest.terminal n t)) : Occurs (P865.reqs c) n :=
  ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), Relation.ReflTransGen.refl⟩

/-- An end of a consumer lives on its caller. -/
theorem liv_of (hS : Steady c) (hN : P865.Chains c) (he : Plc A n e) : Liv c A.x A.P A.m n e ∧ Occurs (P865.reqs c) n := by
  have old : ∀ {i r}, Work c A.x i r n → (Alive A.x n → Bd A.x n (A.T i) e) → (A.T i = 0 → ∀ {R T S}, Start A.x n R T S → ∃ p, Rim A.x n p e) → Liv c A.x A.P A.m n e := by
    intro i r h h1 h2
    rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
    · obtain ⟨R, T, S, F⟩ := start_ex hS hN h
      obtain ⟨p, hp⟩ := h2 h0 F
      exact .inl (P1805.rim_place hp).1
    · exact .inr ⟨_, _, h, h1 (alive_pos hS h h0)⟩
  cases he with
  | act h hA => exact ⟨.inr ⟨_, _, h, act_bd A h hA⟩, Work.occ h⟩
  | low h hr hk h1 h2 => exact ⟨.inr ⟨_, _, h.work, h1.bd (h.states A).1⟩, h.occ⟩
  | paired h hk h1 => exact ⟨.inr ⟨_, _, h.work, h1.bd (h.states A).1⟩, h.occ⟩
  | target h h1 => exact ⟨old h (fun H => h1.bd H) fun h0 _ _ _ F => ⟨_, (F.tgt _).1 (h0 ▸ h1)⟩, Work.occ h⟩
  | bottom h h1 => exact ⟨old h (fun H => h1.bd H) fun h0 _ _ _ F => ⟨_, ((F.right _ _).1 (h0 ▸ h1)).2⟩, Work.occ h⟩
  | first hi hf h1 h2 => exact ⟨.inl (P1805.rim_place h2).1, term_occ hi⟩
  | last hi hf h1 h2 => exact ⟨.inl (P1805.rim_place h2).1, term_occ hi⟩

/-- An operation at which a new slot stands comes later. -/
theorem later_work (A : Smp c) (h : Op c n i r) (h' : Work c A.x j r' n) (hT : ¬ Bd A.x n (A.T i) e) (hU : Bd A.x n (A.U i) e) (hj : Bd A.x n (A.T j) e) : A.U i ≤ A.T j := by
  obtain ⟨H, hlt, -⟩ := h.states A
  refine last_le A h h' ?_
  by_contra hle
  exact hT (Bd.mid H (not_lt.1 hle) hlt.le hj hU)

/-- **An end of a consumer of the same caller**, new on the side `k`: its height is a length or a least length, or a length plus 1 (paired slot), or 0. -/
theorem own_place (h : Op c n i r) (hk : k = 0 ∨ k = 1) (ho : On A.x n (A.U i) (sd k) g e) (hT : ¬ Bd A.x n (A.T i) e)
    (he : Plc A n e) :
    (∃ j rj, Work c A.x j rj n ∧ g = sideLen A.x n (A.T j) (sd k)) ∨ (∃ j rj, Op c n j rj ∧ g = low A.x n (A.T j) (A.U j) (sd k)) ∨
    (∃ j rj, Op c n j rj ∧ g = sideLen A.x n (A.U j) (sd k) + 1 ∧ Ty c A.x A.P A.m e (decide (k = 0))) ∨ g = 0 := by
  obtain ⟨H, hlt, sT, sU⟩ := h.states A
  have hU := ho.bd H
  have back : ∀ {j rj σ g'}, Work c A.x j rj n → On A.x n (A.T j) σ g' e → σ = sd k ∧ g' = g := fun hj h1 => by
    have h2 := later_work A h hj hT hU (h1.bd H)
    obtain ⟨h3, h4⟩ := h1.old H h2 sU
    obtain ⟨h5, h6⟩ := (h4 (h3.1 hU)).uniq H ho
    exact ⟨h5, h6⟩
  have kk : ∀ {k'}, k' = 0 ∨ k' = 1 → sd k' = sd k → k' = k := fun h1 h2 => by
    rcases h1 with rfl | rfl <;> rcases hk with rfl | rfl <;> first | rfl | exact absurd h2 (by simp [sd])
  have norim : ¬ e ∈ rim A.x n := off_new H hlt.le sT hU hT n List.prefix_rfl
  cases he with
  | @act j rj hj hA =>
    have h1 := later_work A h hj hT hU (act_bd A hj hA)
    rcases h1.eq_or_lt with h2 | h2
    · exact (ho.not_a H (h2 ▸ hA)).elim
    · obtain ⟨σ, h3⟩ := hA.old H h2 hU
      obtain ⟨rfl, h4⟩ := ho.uniq H h3
      exact .inl ⟨j, rj, hj, h4⟩
  | @low j rj k' hj hr' hk' h1 h2 =>
    obtain ⟨h3, h4⟩ := back hj.work h1
    exact .inr (.inl ⟨j, rj, hj, by rw [← h4, h3]⟩)
  | @paired j ε k' hj hk' h1 h2 h3 =>
    obtain ⟨h4, h5⟩ := back hj.work h1
    obtain rfl := kk hk' h4
    exact .inr (.inr (.inl ⟨j, _, hj, h5.symm, .paired hj.1 hk' h2 h3⟩))
  | @target j t hj h1 h2 =>
    obtain ⟨z, hz, h1'⟩ := id h1
    exact (ho.not_t H ((isT_iff H ⟨z, hz⟩ sU).1 h1)).elim
  | @bottom j t hj h1 => exact .inr (.inr (.inr (back hj h1).2.symm))
  | first hi hf h1 h2 => exact (norim (P1805.rim_place h2).1).elim
  | last hi hf h1 h2 => exact (norim (P1805.rim_place h2).1).elim

/-- **The caller of the consumer**: the same one, or one below a child to which the slot goes. -/
theorem split (hS : Steady c) (hN : P865.Chains c) (J : Joint c) (h : Op c n i r) (hr : r.isSweep = true) (hs : (i, true, k) ∈ prts c) (hv : e ∈ A.L (i, true, k)) (hT : ¬ Bd A.x n (A.T i) e)
    (hU : Bd A.x n (A.U i) e) {b : S12.Address} (he : Plc A b e) : b = n ∨ ∃ u, Under (child n u) b ∧ e ∈ rim A.x (child n u) := by
  obtain ⟨H, hlt, sT, sU⟩ := h.states A
  obtain ⟨i0, r0, h0, h1⟩ := next_op hS hN A h hr
  have l1 : Liv c A.x A.P A.m n e := .inr ⟨i0, r0, h0, by
    change Bd A.x n (A.T i0) e
    rw [h1]; exact hU⟩
  obtain ⟨l2, o2⟩ := liv_of hS hN he
  have o1 := h.occ
  rcases J.line _ _ _ A.hx n b e (.inl o1) o2 l1 l2 with h2 | h2
  · rcases under_strict h2 with h3 | ⟨u, h3⟩
    · exact .inl h3.symm
    · exact .inr ⟨u, h3, J.down _ _ _ A.hx _ hs rfl e hv e hv n u b o2 h3 l1 l2⟩
  · rcases under_strict h2 with h3 | ⟨u, h3⟩
    · exact .inl h3
    · have h4 := J.down _ _ _ A.hx _ hs rfl e hv e hv b u n o1 h3 l2 l1
      have h5 : child b u <+: n := by rw [← h3.length.2]; exact List.take_prefix _ _
      exact (off_new H hlt.le sT hU hT _ h5 h4).elim

/-- **The place of the slot on the rim of the child**, which is born at the bridge number `j`. -/
theorem kid_spot (h : Op c n i r) (hr : r.isSweep = true) {σ : F14.Side} (ho : On A.x n (A.U i) σ g e) {u : ℕ} (hj : Op c n j r') (hr' : r'.isJump = true)
    (hB : A.T j = birthStep A.x n u) (hv : e ∈ rim A.x (child n u)) :
    ∃ ev p κ, (mosaicTrace A.x n)[A.T j]? = some ev ∧ ev.step = .bridge σ κ ∧ Rim A.x (child n u) p e ∧ P965.rimLen A.x (child n u) = κ ∧ p < κ ∧
      κ + 2 + sideLen A.x n (A.U j) σ = sideLen A.x n (A.T j) σ ∧ (σ = .left → p + g + 1 = sideLen A.x n (A.T j) σ) ∧ (σ = .right → p + sideLen A.x n (A.U j) σ + 2 = g) := by
  obtain ⟨H, hlt, sT, sU⟩ := h.states A
  have hU := ho.bd H
  obtain ⟨d, hd, -⟩ := P1804.caller_of_rim hv
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  obtain ⟨ev, h1, h2, h3, h4⟩ := child_rel H ⟨d, hd⟩
  rw [← hB] at h1 h2 h4
  have hUj := jump_U A hj hr'
  have hle : A.U i ≤ A.T j := by
    have hne : i ≠ j := by rintro rfl; cases h.1.symm.trans hj.1; cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]
    rcases op_apart A h hj hne with h5 | h5 | ⟨-, h5, -⟩
    · exact h5
    · exact ((h2 e hp.lies).2 (A.U i) (by omega) hU).elim
    · cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]
  cases hs : ev.step with
  | face τ runs => exact (h3 τ runs hs _ _ hp.lies hU).elim
  | bridge τ κ =>
    obtain ⟨k1, k2, k3, k4⟩ := h4 τ κ hs
    obtain ⟨k5, k6⟩ := (k4 p e).1 hp
    obtain ⟨k7, k8⟩ := k6.old H hle sU
    obtain ⟨rfl, k9⟩ := ho.uniq H (k8 (k7.1 hU))
    rw [← hUj] at k2
    refine ⟨ev, p, κ, h1, hs, hp, ?_, k5, by omega, fun hσ => ?_, fun hσ => ?_⟩
    · rw [P965.rimLen, hd]; simp [k3 d hd]
    · rw [ite_eq_left hσ] at k9; omega
    · rw [ite_eq_right (by rw [hσ]; simp)] at k9; omega

/-- **The child at every sample**, if it is born at a bridge of the side `σ` at one sample. -/
theorem kid_data (hS : Steady c) {u : ℕ} (hj : Op c n j r') (hr' : r'.isJump = true) (B : Smp c) (hB : (∃ d, mosaicCaller B.x (child n u) = some d) ∧ B.T j = birthStep B.x n u)
    {σ : F14.Side} {ev κ} (h1 : (mosaicTrace A.x n)[A.T j]? = some ev) (h2 : ev.step = .bridge σ κ) :
    ∃ z ev κ d, mosaicState B.x n (B.T j) = some z ∧ (mosaicTrace B.x n)[B.T j]? = some ev ∧ ev.step = .bridge σ κ ∧ mosaicCaller B.x n = some d ∧
      mosaicCaller B.x (child n u) = some (detachedCaller B.x.2.1 d ev) ∧ P965.rimLen B.x (child n u) = κ ∧ κ + 2 + sideLen B.x n (B.U j) σ = sideLen B.x n (B.T j) σ := by
  obtain ⟨H, -, ⟨z, hz⟩, -⟩ := hj.states B
  obtain ⟨⟨d, hd⟩, hT⟩ := hB
  obtain ⟨d0, e0, k1, k2, rfl⟩ := P1647.birth_full hd
  obtain ⟨e1, l1, -, -, l4⟩ := child_rel H ⟨_, hd⟩
  cases k2.symm.trans l1
  rw [← hT] at k2 l4
  have hside := side_same hS hj hr' A B h1 k2
  rw [h2] at hside
  rcases P865.jump_kind B.adm hj.1 hr' hj.2.1 k2 with ⟨⟨τ, κ', h3⟩, -⟩ | ⟨-, h3, -⟩
  · rw [h3] at hside
    obtain rfl : σ = τ := hside
    obtain ⟨m1, m2, m3, -⟩ := l4 _ _ h3
    refine ⟨z, e0, κ', d0, hz, k2, h3, k1, hd, by rw [P965.rimLen, hd]; simp [m3 _ hd], ?_⟩
    rw [jump_U B hj hr', m2]; omega
  · rcases P865.jump_kind A.adm hj.1 hr' hj.2.1 h1 with ⟨-, h4, -⟩ | ⟨⟨_, _, h4⟩, -⟩
    · rw [h3] at h4; cases h4
    · rw [h2] at h4; cases h4

end CriticalFK.P1938
