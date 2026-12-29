import CriticalFK.P2254Chain
import CriticalFK.P2261Tops

/-! P2259, part 1 (one sample): the labels which a passage created, at a later requested jump. Either no label is there, or the jump is one of the same caller and not before the end of the passage, or the labels lie on the rim of the caller of the jump (`sees`).
The active slot before the jump carries a label only if the passage ends at the jump (`active_off`). The slot with which a negative jump is paired never carries a label whose number is small against the scale (`paired_far`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2259
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)
open P2261 (New fresh_top jump_pos)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- The labels which the passage (n,t,u) created on the side s0. -/
abbrev made (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime) (s0 : F14.Side) (j : ℕ) : List (ℕ × ℕ) :=
  newLabels (p.finite j ω) (p.scale j) h m n t u s0

section source
variable (E : Gen p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
  {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true)
include E hi hi' hj'

/-- **Where a jump sees the labels of a passage** (the proof is that of `P2254.seen_long`; here it is kept which case holds). -/
theorem sees : Apart p ω h m (made p ω h m n t u s0) r'.address (.beforeJump i') ∨
    (r'.address = n ∧ ((∀ᶠ j in atTop, stp p ω h m n u j < stp p ω h m n (.beforeJump i') j) ∨ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.beforeJump i') j)) ∨
      Rimmed p ω h m (made p ω h m n t u s0) r'.address := by
  have T := typ_of E.env.set
  have h0 : ¬ IsCentral r' := by rintro ⟨_, _, rfl⟩; cases hj'
  have hf : ∀ a, r' ≠ .fresh a := by rintro a rfl; cases hj'
  have hw : P1514.Works (mosaicRequests h) r'.address i' r' := ⟨hi', rfl, .inr (.inl hj')⟩
  have ht' : ∀ᶠ j in atTop, stp p ω h m r'.address (.beforeJump i') j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first :=
    (jump_facts E.env hi' rfl hj').mono fun j ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.symm
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hn' : Named (mosaicRequests h) r'.address := named_of_occurs (occurs_of hi' h0)
  have G := sweep_states E.env hi
  have w0 : P1514.Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have lab : ∀ j, vl p ω h m n (.last i0) j = stp p ω h m n u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (made p ω h m n t u s0 j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h3, h4, h5, fun v hv => ?_⟩
    rw [made, newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : r'.address = n
  · have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m r'.address (.beforeJump i') j := ht'.mono fun j hj => by
      rw [vl, P1514.val, firstAt_eq hi', hj]
    rcases order T hn (u := .last i0) (w := .first i') ⟨_, w0⟩ ⟨r', e1 ▸ hw⟩ with k | k | k
    · refine .inr (.inl ⟨e1, .inl ?_⟩)
      rw [e1] at ev
      filter_upwards [k, ev] with j a b
      rwa [lab, b] at a
    · refine .inr (.inl ⟨e1, .inr ?_⟩)
      rw [e1] at ev
      filter_upwards [k, ev] with j a b
      rwa [lab, b] at a
    · refine .inl ?_
      filter_upwards [mem, k, ht', sit_ev T, E.env.adm] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S hA y hy v hv hm
      refine (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [lab, vl, P1514.val, firstAt_eq hi'] at h6
      have hii : i0 ≠ i' := by
        rintro rfl
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        cases hj'
      have hs := (adm_of hA).separate i0 _ i' r' hi hi' hii
      have hle : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤
          (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last := by
        rw [(jump_first hj' hi' (S.valid i' r' hi')).2]; omega
      have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
      have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
      unfold MosaicPiece.Separate at hs
      rw [request_eq, request_eq] at hs
      cases r' with
      | bridge a b =>
        rcases hs e1.symm with k | k | ⟨k, -⟩
        · omega
        · omega
        · cases k
      | face a b =>
        rcases hs e1.symm with k | k | ⟨k, -⟩
        · omega
        · omega
        · cases k
      | chunk a b c d =>
        rcases hs e1.symm with k | k | ⟨k, -⟩
        · omega
        · omega
        · cases k
      | _ => cases hj'
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hi' h0).up hu
    have R : Rimmed p ω h m (made p ω h m n t u s0) (P873.child n s) := by
      rcases order T hn (u := .last i0) (w := .birth s) ⟨_, w0⟩ hoc with k | k | k
      · exact (sweep_mine E hi s0).kid E hi' h0 hf hu (.inl (k.mono fun j hj => by rwa [lab] at hj))
      · exact (sweep_mine E hi s0).kid E hi' h0 hf hu (.inr (k.mono fun j hj => by rwa [lab] at hj))
      · refine .none ?_
        filter_upwards [mem, k, trace_pos E.env (named_of_occurs hoc)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩
        refine ⟨c', h7, h8, fun d hd hm => ?_⟩
        obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
        rw [← nameDarts_eq h7, k1] at hd
        obtain ⟨d', hd', h9⟩ := slot_of (h5 _ hm).1
        obtain rfl := P656.sideNumber_injective h9
        rw [lab] at h6
        exact Set.disjoint_left.mp (at_st h1 h6) (k2 hd) ⟨w, h3, hd'⟩
    exact .inr (.inr (R.down E hu hi' h0 hf .refl))
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.env.adm, trace_pos E.env hn'] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

omit E hi hi' hj' in
/-- A label on the rim, still there later: it was on the boundary at the start. -/
theorem rim_start {S : ℕ → List (ℕ × ℕ)} (R : Rimmed p ω h m S n) (t' : MosaicTime) : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some z →
    ∃ c z0, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n 0 = some z0 ∧ Rim (p.finite j ω) n c.disk.boundary z0 ∧
      ∀ v ∈ Lb (S j), v ∈ z.disk.boundary → v ∈ z0.disk.boundary := by
  filter_upwards [R.rim.live] with j ⟨c, h1, h2, h3⟩ z hz
  obtain ⟨z0, R0, e⟩ := rim_of h1 h2
  exact ⟨c, z0, h1, h2, R0.state, R0, fun v hv hm => old_later h1 (Nat.zero_le _) R0.state hz (e ▸ h3) hm hv⟩

/-- **The active slot before a jump** carries a label of the passage only if the passage ends at the jump. -/
theorem active_off (N : New p ω h m) : (r'.address = n ∧ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.beforeJump i') j) ∨
    ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z → z.frame.active ∉ Lb (made p ω h m n t u s0 j) := by
  have T := typ_of E.env.set
  have pos : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z → z.frame.active ∈ z.disk.boundary := by
    filter_upwards [jump_facts E.env hi' rfl hj'] with j ⟨c, _, _, h1, h2, _⟩ z hz
    exact (mem_boundary (valid_state h1 h2 hz)).2 (.inl rfl)
  rcases sees E hi s0 hi' hj' with A | ⟨e, k | k⟩ | R
  · refine .inr ?_
    filter_upwards [A, pos] with j h1 h2 z hz hm
    exact h1 z hz _ hm (h2 z hz)
  · refine .inr ?_
    subst e
    have cu : IsCut h r'.address u := .sweep_last (List.mem_of_getElem? hi)
    filter_upwards [k, fresh_top E.env hi' rfl hj' N cu, sweep_states E.env hi] with j h1 h2 ⟨c, y, w, h3, h4, h5, h6, h7⟩ z hz hm
    refine h2 h1 w z h6 hz ((mem_boundary (valid_state h3 h4 h6)).2 ?_)
    rw [made, newLabels_eq h5 h6] at hm
    obtain ⟨⟨v, d⟩, k1, k2⟩ := List.mem_map.1 hm
    dsimp only at k2
    rw [← k2]
    rcases mem_sideLabels.1 (List.mem_filter.1 k1).1 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  · exact .inl ⟨e, k⟩
  · refine .inr ?_
    filter_upwards [rim_start R (.beforeJump i'), pos, fresh_top E.env hi' rfl hj' N .start, jump_pos E.env hi' rfl hj'] with j h1 h2 h3 h4 z hz hm
    obtain ⟨c, z0, k1, k2, k3, -, k5⟩ := h1 z hz
    exact h3 h4 z0 z k3 hz (k5 _ hm (h2 z hz))
end source

/-- A reading which is infinitely often at most d in absolute value, where d is small against the scale, is constant. -/
theorem fixed_small {P : ℕ → ℝ} {y : ℕ → ℤ} (hy : Tame P y) {d : ℕ → ℕ} (hd : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 0)) (hP : Tendsto P atTop atTop) (h : ∃ᶠ j in atTop, |y j| ≤ d j) : Fixed y := by
  rcases hy with h1 | ⟨c, hc, h1⟩
  · exact h1
  exfalso
  have h2 := (h1.abs.sub hd).eventually (lt_mem_nhds (show 0 < |c| - 0 by rw [sub_zero]; exact abs_pos.2 hc))
  obtain ⟨j, k1, k2, k3⟩ := (h.and_eventually (h2.and (hP.eventually_gt_atTop 0))).exists
  rw [abs_div, abs_of_pos k3, ← sub_div] at k2
  have k4 : (0 : ℝ) < |(y j : ℝ)| - d j := by
    have := mul_pos k2 k3
    rwa [div_mul_cancel₀ _ k3.ne'] at this
  have k5 : |(y j : ℝ)| ≤ d j := by exact_mod_cast k1
  linarith

/-- The target of a caller is a reading. -/
theorem seen_tgt (E : Gen p ω h m) {n₁ : S12.Address} (H : Parent p ω h m n₁ n) : K0 p ω h m n fun j => targetAt (p.finite j ω) n := by
  obtain ⟨q, hq⟩ := tgt_eq E H.here.2
  have C := cls0 E n
  exact C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.site.ready).zsmul q))) (hq.mono fun j hj => hj.symm)

/-- **On the rim of a child** a label with a small number is at no height which a later jump reaches. -/
theorem rim_far (E : Gen p ω h m) {S : ℕ → List (ℕ × ℕ)} (R : Rimmed p ω h m S n) {b a : MosaicTime} (ha : IsCut h n a) (s : F14.Side) {d : ℕ → ℕ}
    (hd : Tendsto (fun j => (d j : ℝ) / p.scale j) atTop (𝓝 0)) : ∀ᶠ j in atTop, ∀ z v, mosaicState (p.finite j ω) n (stp p ω h m n b j) = some z →
      (z.frame.sideList s)[sideLen (p.finite j ω) n (stp p ω h m n a j) s + 1]? = some v → (v, d j) ∉ S j := by
  obtain ⟨τ, hτ, L, h1, h2⟩ := R.runs
  by_contra hfr
  -- infinitely often the label is on the rim, near an end of one arc
  have key : ∃ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n a j) s + 1 < sideLen (p.finite j ω) n 0 s ∧
      ∃ x ∈ L, ∃ ε : Fin 2, ∃ o : Fin 2, |lw p ω h m n s a a j + (if s = .left then -1 else 1) * targetAt (p.finite j ω) n -
        ((if s = .left then -1 else 1) * ((if o = 0 then x.1 j else x.2.1 j - 1) - (if s = .left then 1 else -1) * (if ε = 0 then 0 else rimLen (p.finite j ω) n)) - 2)| ≤ d j := by
    refine ((not_eventually.1 hfr).and_eventually (h2.and (rim_start R b))).mono ?_
    rintro j ⟨k1, k2, k3⟩
    simp only [not_forall, not_not] at k1
    obtain ⟨z, v, hz, hv, hS⟩ := k1
    obtain ⟨c, z0, c1, c2, c3, R0, c5⟩ := k3 z hz
    have hm := c5 v (List.mem_map.2 ⟨_, hS, rfl⟩) ((mem_boundary (valid_state c1 c2 hz)).2 (.inr (.inr ⟨s, _, hv⟩)))
    have k4 := side_old c1 c2 (Nat.zero_le _) c3 hz hv
    have k5 := k4.2 (k4.1.1 hm)
    have k6 := (List.getElem?_eq_some_iff.1 k5).1
    refine ⟨by rw [sideLen_eq c3]; exact k6, ?_⟩
    -- the place on the rim
    have k7 : Ext z0.frame s (S j) (sideLen (p.finite j ω) n (stp p ω h m n a j) s + 2) (d j) :=
      .inr ⟨sideLen (p.finite j ω) n (stp p ω h m n a j) s + 1, v, d j, by push_cast; ring, rfl, k5, hS⟩
    have near : ∀ {q : ℤ}, Rel c.disk.boundary (S j) q (d j) → ∃ x ∈ L, ∃ o : Fin 2, |q - (if o = 0 then x.1 j else x.2.1 j - 1)| ≤ d j := by
      intro q hq
      obtain ⟨x, x1, x2, x3, x4⟩ := (k2 q (d j)).1 ⟨c, c1, hq⟩
      have get : ∀ q', x.1 j ≤ q' → q' < x.2.1 j → 0 ≤ x.2.2 j + τ * q' := fun q' y1 y2 => by
        obtain ⟨_, _, _, _, e, _, y3, -⟩ := (k2 q' (x.2.2 j + τ * q')).2 ⟨x, x1, y1, y2, rfl⟩
        rw [← y3]; exact Int.natCast_nonneg _
      rcases hτ with rfl | rfl
      · refine ⟨x, x1, 0, ?_⟩
        have := get _ le_rfl (by omega)
        rw [ite_eq_left rfl, abs_le]; constructor <;> omega
      · refine ⟨x, x1, 1, ?_⟩
        have := get (x.2.1 j - 1) (by omega) (by omega)
        rw [ite_eq_right (by decide), abs_le]; constructor <;> omega
    have e0 : lw p ω h m n s a a j = sideLen (p.finite j ω) n (stp p ω h m n a j) s := lw_len s j
    cases s with
    | right =>
      rcases (ext_start R0 _ _).1.1 k7 with ⟨⟨k8, -⟩, -⟩ | ⟨⟨k8, -⟩, -⟩
      · obtain ⟨x, x1, o, x2⟩ := near k8
        refine ⟨x, x1, 0, o, le_of_eq_of_le (congrArg abs ?_) x2⟩
        rw [e0]; simp only [reduceCtorEq, ite_false, ite_true]; ring
      · obtain ⟨x, x1, o, x2⟩ := near k8
        refine ⟨x, x1, 1, o, le_of_eq_of_le (congrArg abs ?_) x2⟩
        rw [e0]; simp only [reduceCtorEq, ite_false, one_ne_zero]; ring
    | left =>
      rcases (ext_start R0 _ _).2.1 k7 with ⟨⟨k8, -⟩, -⟩ | ⟨⟨k8, -⟩, -⟩
      · obtain ⟨x, x1, o, x2⟩ := near k8
        refine ⟨x, x1, 0, o, le_of_eq_of_le ?_ x2⟩
        rw [← abs_neg]; congr 1
        rw [e0]; simp only [ite_true]; ring
      · obtain ⟨x, x1, o, x2⟩ := near k8
        refine ⟨x, x1, 1, o, le_of_eq_of_le ?_ x2⟩
        rw [← abs_neg]; congr 1
        rw [e0]; simp only [ite_true, one_ne_zero, ite_false]; ring
  -- one arc and one end infinitely often
  have fin : ∃ x ∈ L, ∃ ε : Fin 2, ∃ o : Fin 2, ∃ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n a j) s + 1 < sideLen (p.finite j ω) n 0 s ∧
      |lw p ω h m n s a a j + (if s = .left then -1 else 1) * targetAt (p.finite j ω) n -
        ((if s = .left then -1 else 1) * ((if o = 0 then x.1 j else x.2.1 j - 1) - (if s = .left then 1 else -1) * (if ε = 0 then 0 else rimLen (p.finite j ω) n)) - 2)| ≤ d j := by
    by_contra hn
    push Not at hn
    refine key ?_
    have hL : ∀ᶠ j in atTop, ∀ x ∈ L.toFinset, ∀ ε : Fin 2, ∀ o : Fin 2, sideLen (p.finite j ω) n (stp p ω h m n a j) s + 1 < sideLen (p.finite j ω) n 0 s →
        (d j : ℤ) < |lw p ω h m n s a a j + (if s = .left then -1 else 1) * targetAt (p.finite j ω) n -
          ((if s = .left then -1 else 1) * ((if o = 0 then x.1 j else x.2.1 j - 1) - (if s = .left then 1 else -1) * (if ε = 0 then 0 else rimLen (p.finite j ω) n)) - 2)| :=
      (Finset.eventually_all _).2 fun x hx => eventually_all.2 fun ε => eventually_all.2 fun o => hn x (List.mem_toFinset.1 hx) ε o
    filter_upwards [hL] with j k1
    rintro ⟨k2, x, hx, ε, o, k3⟩
    exact absurd (k1 x (List.mem_toFinset.2 hx) ε o k2) (not_lt.2 k3)
  obtain ⟨x, hx, ε, o, hfr'⟩ := fin
  obtain ⟨n₁, H, q⟩ := h1 x hx
  have C₁ := cls0 E n₁
  have C := cls0 E n
  have W : Wn p ω h m n a a := .one ha
  have kN := H.rim E.site.ready
  have kA : K0 p ω h m n₁ fun j => (if s = .left then -1 else 1) * ((if o = 0 then x.1 j else x.2.1 j - 1) - (if s = .left then 1 else -1) * (if ε = 0 then 0 else rimLen (p.finite j ω) n)) - 2 := by
    have k1 : K0 p ω h m n₁ fun j => if o = 0 then x.1 j else x.2.1 j - 1 := by
      by_cases ho : o = 0
      · simp only [ho, ite_true]; exact q.klo
      · simp only [ho, ite_false]; exact C₁.addc q.khi (-1)
    have k2 : K0 p ω h m n₁ fun j => if ε = 0 then 0 else rimLen (p.finite j ω) n := by
      by_cases ho : ε = 0
      · simp only [ho, ite_true]; exact C₁.const 0
      · simp only [ho, ite_false]; exact kN
    exact C₁.addc (Seen.zsmul (C₁.sub k1 (Seen.zsmul k2 _)) _) (-2)
  have tm := E.tame n _ (C.sub (C.add (.low (s := s) W.fst W.lst) (Seen.zsmul (seen_tgt E H) (if s = .left then -1 else 1))) (up_of H kA))
  have fx := fixed_small tm hd E.scale (hfr'.mono fun j hj => hj.2)
  obtain ⟨j, k1, k2⟩ := (hfr'.and_eventually (low_near E H kA W _ fx)).exists
  rw [lw_len, lw_len] at k2
  have k3 : (sideLen (p.finite j ω) n (stp p ω h m n .start j) s : ℤ) = sideLen (p.finite j ω) n 0 s := rfl
  omega

/-- **The paired slot** carries no label with a small number. -/
theorem paired_far (E : Gen p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) (s : F14.Side) {d : ℕ → ℕ} (hd : Tendsto (fun j => (d j : ℝ) / p.scale j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ z v, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z →
      (z.frame.sideList s)[sideLen (p.finite j ω) r'.address (stp p ω h m r'.address (.afterJump i') j) s + 1]? = some v → (v, d j) ∉ made p ω h m n t u s0 j := by
  have ca : IsCut h r'.address (.afterJump i') := .after hi' rfl hj'
  rcases sees E hi s0 hi' hj' with A | ⟨e, k⟩ | R
  · filter_upwards [A, jump_facts E.env hi' rfl hj'] with j h1 ⟨c, _, _, h2, h3, _⟩ z v hz hv hm
    exact h1 z hz v (List.mem_map.2 ⟨_, hm, rfl⟩) ((mem_boundary (valid_state h2 h3 hz)).2 (.inr (.inr ⟨s, _, hv⟩)))
  · subst e
    have cu : IsCut h r'.address u := .sweep_last (List.mem_of_getElem? hi)
    have G := sweep_states E.env hi
    have hle : ∀ᶠ j in atTop, stp p ω h m r'.address u j ≤ stp p ω h m r'.address (.beforeJump i') j := k.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le
    have cl := lows_clear (s := s) E (G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩) (.one cu) (.one ca)
    -- the number is the difference of two lengths of the side
    have num : ∀ᶠ j in atTop, ∀ z v, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z →
        (z.frame.sideList s)[sideLen (p.finite j ω) r'.address (stp p ω h m r'.address (.afterJump i') j) s + 1]? = some v → (v, d j) ∈ made p ω h m r'.address t u s0 j →
          lw p ω h m r'.address s u u j - lw p ω h m r'.address s (.afterJump i') (.afterJump i') j = d j + 1 ∧ (0 : ℤ) < d j + 1 := by
      filter_upwards [G, hle] with j ⟨c, y, w, h1, h2, h3, h4, h5⟩ h6 z v hz hv hm
      obtain ⟨g1, g2, -, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (S := made p ω h m r'.address t u s0 j) (newLabels_eq h3 h4)
      have k1 := (side_later h1 h2 h6 h4 hz g1 s _ (d j)).1 ⟨_, v, _, rfl, rfl, hv, hm⟩
      obtain ⟨rfl, -, k3, k4⟩ := (g2 s _ _).1 k1.1
      rw [lw_len, lw_len]
      push_cast at k4
      constructor <;> omega
    rcases cl with h1 | ⟨c, hc, h1⟩
    · filter_upwards [num, h1] with j k1 k2 z v hz hv hm
      have := k1 z v hz hv hm
      omega
    · have z0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop E.scale
      have h2 := (h1.sub (hd.add z0)).eventually (lt_mem_nhds (show 0 < c - (0 + 0) by simpa using hc))
      filter_upwards [num, h2] with j k1 k2 z v hz hv hm
      rw [(k1 z v hz hv hm).1] at k2
      push_cast at k2
      rw [add_div, sub_self] at k2
      exact lt_irrefl _ k2
  · exact rim_far E R ca s hd

end CriticalFK.P2259
