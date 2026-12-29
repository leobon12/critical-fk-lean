import CriticalFK.P2113Link

/-! P2113: `Match`, `RimUp` and `RingsMatch` for two linked runs at good points. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1153 P1374 P1513

/-- What is used of one point of one surface. -/
structure Pt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) : Prop where
  site : P1680.Site p z.1 h z.2
  set3 : P1644.Set3 p z.1 z.2
  rings : P1681.Site p z.1 h z.2
  /-- the side of a designated jump is settled -/
  sides : ∀ {i : ℕ} {r : MosaicRequest}, (mosaicRequests h)[i]? = some r → r.isJump = true → ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ e, evt ((run p z h).stage j) i = some e → e.step.side = s
  /-- so is which caller is cut off there -/
  kids : ∀ {i : ℕ} {r : MosaicRequest} {n : S12.Address}, (mosaicRequests h)[i]? = some r → r.isJump = true → Here p z.1 n →
    (∀ᶠ j in atTop, (∃ w e, BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e) ∧ P866.Born ((run p z h).stage j).code (p.finite j z.1) (p.scale j) z.2 i n) ∨
      ∀ᶠ j in atTop, (¬ ∃ w e, BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e) ∧ ¬ P866.Born ((run p z h).stage j).code (p.finite j z.1) (p.scale j) z.2 i n

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- The steps of a cut have a limit time. -/
theorem cut_seq (S : Pt p z h) {n a v t} (hv : (p.limit z.1).tree a = .inr v) (hf : P873.Follows p z.1 n a) (hn : Here p z.1 n) (ht : IsCut h n t) :
    ∃ f x, P1644.Cut p z.1 a v f x ∧ ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t = f j ∧ f j ≤ (mosaicTrace (p.finite j z.1) n).length :=
  P1644.cut_all S.set3 hv hf hn (S.site.adm.mono fun _ hj => hj.2.1) ht

theorem low_seq {n a t u} (hn : Here p z.1 n) (hf : P873.Follows p z.1 n a) {f f' : ℕ → ℕ} (e : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t = f j ∧ f j ≤ (mosaicTrace (p.finite j z.1) n).length)
    (e' : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n u = f' j ∧ f' j ≤ (mosaicTrace (p.finite j z.1) n).length) (s : F14.Side) :
    ∀ᶠ j in atTop, (run p z h).low n t u s j = (P1644.mn p z.1 a f f' (P1644.num s) j : ℤ) := by
  filter_upwards [hn, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
  change ((P965.low (p.finite j z.1) n (Stp ((run p z h).stage j) n t) (Stp ((run p z h).stage j) n u) s : ℕ) : ℤ) = _
  rw [r1.1, r2.1, P1644.low_mn r0 r r2.2 s]

/-- A window in the right order has a positive minimum. -/
theorem low_pos (S : Pt p z h) {n t u} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) :
    ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u → 0 < (run p z h).low n t u s j := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, C, e⟩ := cut_seq S hv hf hn ht
  obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn hu
  by_cases hlt : ∃ᶠ j in atTop, f' j < f j
  · filter_upwards [P1513.order_persist g hv C'.fin C.fin hlt, e, e'] with j h1 h2 h3 h4
    rw [h2.1, h3.1] at h4
    omega
  · have W : P1644.Win p z.1 a v f f' x y := ⟨C, C', (not_frequently.1 hlt).mono fun j hj => not_lt.1 hj⟩
    obtain ⟨b, hb, h2⟩ := P1644.mn_limit g hv (S.set3.fine a v hv) W (P1644.num s)
    filter_upwards [low_seq hn hf e e' s, h2.eventually (lt_mem_nhds hb), g.scale.eventually_gt_atTop 0] with j r1 r3 r4 _
    rw [r1]
    exact_mod_cast (div_pos_iff_of_pos_right r4).1 r3

theorem low_wrong {A : Run} {n t u s j} (H : Stp (A.stage j) n u < Stp (A.stage j) n t) : A.low n t u s j = 0 := by
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = 0
  refine Int.natCast_eq_zero.2 (Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_)))
  rintro k ⟨i, h1, h2, -⟩
  have H : requestStep _ _ _ _ _ _ < requestStep _ _ _ _ _ _ := H
  exact absurd (h1.trans h2) (not_le.2 H)

/-- If the source is 0 from some size on, the caller is not fresh. -/
theorem not_fresh (S : Pt p z h) {n} (hn : Here p z.1 n) (h0 : ∀ᶠ j in atTop, sourceAt (p.finite j z.1) n = 0) : ∀ᶠ j in atTop, P866.freshAt (p.finite j z.1) n = some false := by
  have C := S.site.ready.conv
  obtain ⟨a, v, hv, hf⟩ := follow S.site.ready.base n hn
  have K := S.site.keyed a
  have hfr := P964.fresh_fin C K
  by_cases hs : (P964.limT (p.limit z.1) a).1 = 0
  · filter_upwards [hf, hfr] with j h1 h2
    unfold P866.freshAt
    rw [h1, h2]; simp [hs]
  exfalso
  have l1 : Tendsto (fun j => (P964.finT (p.finite j z.1) a).1) atTop (𝓝 (P964.limT (p.limit z.1) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  obtain ⟨l, hl, hR⟩ := rim_limit S.site.ready hn
  have top : Tendsto (fun j => (rimLen (p.finite j z.1) n : ℝ)) atTop atTop := top_of S.site.ready.base.scale hl hR
  have l3 : Tendsto (fun j => 1 / (rimLen (p.finite j z.1) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  refine hs (tendsto_nhds_unique l1 (squeeze_zero_norm' ?_ l3))
  filter_upwards [hf, P964.fin_val C a, P964.fin_seed C K, h0] with j h1 ⟨c, hc, h3, h4⟩ h5 h6
  rw [h4] at h5
  have h7 := P964.source_near (P964.clear_mosaic n (h1.trans hc)) h3 h5
  rw [sourceAt_eq (h1.trans hc)] at h6
  have h6 : c.sourceIndex = 0 := by exact_mod_cast h6
  rw [h6, Nat.cast_zero, zero_div, zero_sub, abs_neg] at h7
  rw [Real.norm_eq_abs, rimLen_eq (h1.trans hc), h4, Int.cast_natCast]
  exact h7

theorem source_of_not_fresh {x : PalmSample} {n} (H : P866.freshAt x n = some false) : sourceAt x n = 0 := by
  unfold P866.freshAt at H
  obtain ⟨c, hc, h1⟩ := Option.map_eq_some_iff.1 H
  rw [sourceAt_eq hc]
  rcases (P964.clear_mosaic n hc).shape with ⟨h3, -⟩ | ⟨-, h4⟩
  · rw [h1] at h3; cases h3
  · exact_mod_cast h4

theorem side_low {A : Run} (n s j) : A.low n .start .start s j = sideLen (A.X j) n 0 s := by
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = _
  rw [show requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n .start = 0 from rfl, low_self]

/-- The step of a cut at one place: the minimum over one point. -/
theorem point_low {A : Run} (n t s j) : A.low n t t s j = sideLen (A.X j) n (Stp (A.stage j) n t) s := by
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = _
  rw [low_self]; rfl

theorem bridge_rim (S : Pt p z h) {i r n n'} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hb : (run p z h).Bridge i n n') :
    ∀ᶠ j in atTop, (run p z h).rim n' j = (run p z h).low n (P1983.beg i r) (P1983.beg i r) .left j + (run p z h).low n (P1983.beg i r) (P1983.beg i r) .right j -
      (run p z h).low n (P1983.en i r) (P1983.en i r) .left j - (run p z h).low n (P1983.en i r) (P1983.en i r) .right j - 2 := by
  obtain ⟨⟨r', h1, -, hj⟩, hb⟩ := hb
  cases hr.symm.trans h1
  have b1 : P1983.beg i r = .beforeJump i := by cases r <;> first | rfl | cases hj
  have b2 : P1983.en i r = .afterJump i := by cases r <;> first | rfl | cases hj
  have hb : ∀ᶠ j in atTop, ∃ z' e s k, BornAt (p.finite j z.1) (p.scale j) h z.2 n n' i z' e ∧ e.step = .bridge s k := hb
  have hd := born_designated S.site.ready (h := h) (n := n) (n' := n') (i := i) (hb.mono fun j ⟨z, e, s, k, h1, _⟩ => ⟨z, e, h1⟩)
  filter_upwards [hd, hb] with j h1 ⟨w, e, s, k, ⟨⟨hz, he⟩, c, _, hc⟩, hs⟩
  have h2 := P1680.bridge_length hz he hs
  have h3 := (step_lengths hz he).1 s k hs
  have h4 := after_eq h1
  simp only [point_low, b1, b2]
  have e1 : Stp ((run p z h).stage j) n (.afterJump i) = Stp ((run p z h).stage j) n (.beforeJump i) + 1 := h4
  rw [e1]
  change rimLen (p.finite j z.1) n' = _
  rw [rimLen_eq hc, P505.detachedCaller_disk, h3]
  have h2 : (sideLen ((run p z h).X j) n (Stp ((run p z h).stage j) n (.beforeJump i)) .left : ℤ) + sideLen ((run p z h).X j) n (Stp ((run p z h).stage j) n (.beforeJump i)) .right = _ := h2
  change _ = (sideLen ((run p z h).X j) n (Stp ((run p z h).stage j) n (.beforeJump i)) .left : ℤ) + sideLen ((run p z h).X j) n (Stp ((run p z h).stage j) n (.beforeJump i)) .right - sideLen (p.finite j z.1) n _ .left - sideLen (p.finite j z.1) n _ .right - 2
  rw [h2]
  change _ = (sideLen (p.finite j z.1) n (Stp ((run p z h).stage j) n (.beforeJump i) + 1) .left : ℤ) + sideLen (p.finite j z.1) n (Stp ((run p z h).stage j) n (.beforeJump i) + 1) .right + k + 2 -
    sideLen (p.finite j z.1) n (Stp ((run p z h).stage j) n (.beforeJump i) + 1) .left - sideLen (p.finite j z.1) n (Stp ((run p z h).stage j) n (.beforeJump i) + 1) .right - 2
  ring
end one

section two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}

theorem start_only {n n' t t'} (hf : SameForm (mosaicRequests h) (mosaicRequests h')) (H : ¬ Opened h h' n n') (T : TwinCut h h' n n' t t') : t = .start ∧ t' = .start := by
  have key : ∀ {i r r'}, (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' → r.address = n → r'.address = n' → P866.moves r = true →
      (P1983.beg i r = .start ∧ P1983.beg i r' = .start) ∧ P1983.en i r = .start ∧ P1983.en i r' = .start := by
    intro i r r' a b c d e
    have hs := (hf.form _ _ _ a b).1
    have hx : P866.explores r = false := by
      by_contra hx
      have hx : P866.explores r = true := by simpa using hx
      exact H ⟨i, r, r', a, b, c, d, hx, (same_explores hs).trans hx⟩
    cases r with
    | terminal a t =>
      cases t <;> first | cases hx | skip
      cases r' with
      | terminal a' t' =>
        cases t' <;> first | exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | exact hs.elim
      | _ => exact hs.elim
    | central | fresh => cases e
    | _ => cases hx
  cases T with
  | start => exact ⟨rfl, rfl⟩
  | first a b c d e f => exact (key a b c d e).1
  | last a b c d e f => exact (key a b c d e).2

theorem bridge_name {A B : Run} (hf : SameForm (mosaicRequests A.h) (mosaicRequests B.h)) {i n n' k k'} (a : A.Bridge i n k) (b : B.Bridge i n' k') : Name A.h B.h n n' := by
  obtain ⟨⟨r, h1, h2, -⟩, -⟩ := a
  obtain ⟨⟨r', h1', h2', -⟩, -⟩ := b
  have hl := (hf.form _ _ _ h1 h1').2.2
  exact .inr ⟨i, r.address.length, r, r', h1, h1', le_rfl, hl.ge, by rw [List.take_length, h2], by rw [← hl, List.take_length, h2']⟩

theorem match_of (S : Pt p z h) (S' : Pt p' z' h') (L : Link (run p z h) (run p' z' h')) : Match (run p z h) (run p' z' h') (Name h h') where
  zero := by
    intro n n' t t' u u' s hn a b h0
    filter_upwards [h0, low_pos S (L.caller hn).1 a.cut b.cut s, L.order a b] with j h1 h2 h3
    refine low_wrong (not_le.1 fun h4 => ?_)
    have := h2 (h3.2 h4)
    omega
  same := by
    intro n n' t t' u u' v v' w w' s hn a b c d he
    by_cases ho : Opened h h' n n'
    · filter_upwards [he, L.lows s hn ho a b c d, L.order a b, L.order c d, low_pos S (L.caller hn).1 a.cut b.cut s, low_pos S (L.caller hn).1 c.cut d.cut s] with j h1 h2 h3 h4 h5 h6
      by_cases k1 : Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u <;> by_cases k2 : Stp ((run p z h).stage j) n v ≤ Stp ((run p z h).stage j) n w
      · exact (h2 k1 k2).1 h1
      · have := h5 k1; rw [h1, low_wrong (not_le.1 k2)] at this; exact absurd this (lt_irrefl _)
      · have := h6 k2; rw [← h1, low_wrong (not_le.1 k1)] at this; exact absurd this (lt_irrefl _)
      · rw [low_wrong (not_le.1 fun h => k1 (h3.2 h)), low_wrong (not_le.1 fun h => k2 (h4.2 h))]
    · obtain ⟨rfl, rfl⟩ := start_only L.form ho a
      obtain ⟨rfl, rfl⟩ := start_only L.form ho b
      obtain ⟨rfl, rfl⟩ := start_only L.form ho c
      obtain ⟨rfl, rfl⟩ := start_only L.form ho d
      exact .of_forall fun _ => rfl
  source := by
    intro n n' hn h0
    filter_upwards [not_fresh S (L.caller hn).1 h0, L.fresh hn] with j h1 h2
    exact source_of_not_fresh (h2.symm.trans h1)
  rimA hn := (rim_ev S.site.ready (L.caller hn).1).mono fun j hj => by simp only [side_low]; exact hj.1
  rimB hn := (rim_ev S'.site.ready (L.caller hn).2).mono fun j hj => by simp only [side_low]; exact hj.1
  up := bridge_name L.form
  one a b := (P1680.Parent.unique S.site.ready S.site.adm (parent_of a) (parent_of b))
  one' a b := (P1680.Parent.unique S'.site.ready S'.site.adm (parent_of a) (parent_of b))

theorem rim_up (S : Pt p z h) (S' : Pt p' z' h') (L : Link (run p z h) (run p' z' h')) : RimUp (run p z h) (run p' z' h') := by
  intro i n₁ n₁' n n' a b
  obtain ⟨⟨r, h1, h2, h3⟩, -⟩ := id a
  obtain ⟨⟨r', h1', h2', h3'⟩, -⟩ := id b
  have m : ∀ {r : MosaicRequest}, r.isJump = true → P866.moves r = true := fun {r} h => by cases r <;> first | rfl | cases h
  have b1 : TwinCut h h' n₁ n₁' (P1983.beg i r) (P1983.beg i r') := .first h1 h1' h2 h2' (m h3) (m h3')
  have b2 : TwinCut h h' n₁ n₁' (P1983.en i r) (P1983.en i r') := .last h1 h1' h2 h2' (m h3) (m h3')
  exact ((((((Both.low .left b1 b1).add (.low .right b1 b1)).sub (.low .left b2 b2)).sub (.low .right b2 b2))).sub (.const _ _ 2)).congr
    ((bridge_rim S h1 h2 a).mono fun j hj => hj.symm) ((bridge_rim S' h1' h2' b).mono fun j hj => hj.symm)

/-- The ring numbers of two slices of one ring which begin alike. -/
theorem ring_same {S : Stage} (hA : Adms S) {i i' : ℕ} {r r' : MosaicRequest} (hr : S.req i = some r) (hr' : S.req i' = some r') (hc : P1681.Cuts r) (hc' : P1681.Cuts r') (ha : r.address = r'.address)
    (hm : P866.moves r = P866.moves r') (hf : S.first i = S.first i') {t t' : MosaicTime} (h0 : P1681.ringNum S.x S.P S.h S.m false i t = P1681.ringNum S.x S.P S.h S.m false i' t') (b : Bool) :
    P1681.ringNum S.x S.P S.h S.m b i t = P1681.ringNum S.x S.P S.h S.m b i' t' := by
  cases b with
  | false => exact h0
  | true =>
    rcases hc with ⟨a, c, rfl⟩ | ⟨n, ε, a, c, rfl⟩ <;> rcases hc' with ⟨a', c', rfl⟩ | ⟨n', ε', a', c', rfl⟩
    · have hr : (mosaicRequests S.h)[i]? = _ := hr
      have hr' : (mosaicRequests S.h)[i']? = _ := hr'
      simp only [P1681.ringNum, Bool.false_eq_true, ite_false, ite_true, hr, hr'] at h0 ⊢
      rw [h0]
    · cases hm
    · cases hm
    · obtain rfl : n = n' := ha
      rw [(first_eq hA hr).1, (first_eq hA hr').1] at hf
      have hf : requestStep S.x S.P (mosaicRequests S.h) S.m n (.beforeJump i) = requestStep S.x S.P (mosaicRequests S.h) S.m n (.beforeJump i') := hf
      have hr : (mosaicRequests S.h)[i]? = _ := hr
      have hr' : (mosaicRequests S.h)[i']? = _ := hr'
      simp only [P1681.ringNum, Bool.false_eq_true, ite_false, ite_true, hr, hr'] at h0 ⊢
      rw [h0, hf]

theorem slice_ring {A : Run} {j i r} (hA : Adms (A.stage j)) (hr : (mosaicRequests A.h)[i]? = some r) (hc : P1681.Cuts r) (e : Bool) : ((A.stage j).slice i e : ℤ) = A.ring false i e j := by
  rw [slice_eq (S := A.stage j) hA hr (cuts_chunk hc).1 (cuts_chunk hc).2]
  unfold Run.ring Run.cut
  rw [hr]
  rcases hc with ⟨a, c, rfl⟩ | ⟨n, ε, a, c, rfl⟩ <;> rfl

theorem rings_match (S : Pt p z h) (L : Link (run p z h) (run p' z' h')) : RingsMatch p z.1 h z.2 (run p' z' h') := by
  intro b i i' e e' r r' h1 h2 h3 h4 hax he
  obtain ⟨s, k1, f1, -⟩ := partner L h1
  obtain ⟨s', k2, f2, -⟩ := partner L h2
  have ha : r.address = r'.address ∧ P866.moves r = P866.moves r' ∧ ∀ j, Adms ((run p z h).stage j) → ((run p z h).stage j).first i = ((run p z h).stage j).first i' := by
    rcases id h3 with ⟨a, c, rfl⟩ | ⟨n, ε, a, c, rfl⟩ <;> rcases id h4 with ⟨a', c', rfl⟩ | ⟨n', ε', a', c', rfl⟩
    · exact ⟨rfl, rfl, fun j _ => (P2111.central_first (S := (run p z h).stage j) h1).trans (P2111.central_first (S := (run p z h).stage j) h2).symm⟩
    · simp [markAxis] at hax
    · simp [markAxis] at hax
    · simp only [markAxis, Prod.mk.injEq, true_and] at hax
      obtain ⟨rfl, rfl, hrk⟩ := hax
      refine ⟨rfl, rfl, fun j hj => ?_⟩
      rw [(first_eq (S := (run p z h).stage j) hj h1).1, (first_eq (S := (run p z h).stage j) hj h2).1]
      have h1 : (mosaicRequests ((run p z h).stage j).h)[i]? = _ := h1
      have h2 : (mosaicRequests ((run p z h).stage j).h)[i']? = _ := h2
      have hrk : (((run p z h).stage j).m.2[i]?.getD 0) = (((run p z h).stage j).m.2[i']?.getD 0) := hrk
      simp only [P1983.beg, Stp, requestStep, designatedStep, MosaicRequest.address, h1, h2, hrk]
  have c1 := same_cuts f1 h3
  have c2 := same_cuts f2 h4
  filter_upwards [L.adm, L.adm', he, L.slices e e' h1 h2 k1 k2 h3 h4 ha.2.1 ha.1, L.slices e' e h2 h1 k2 k1 h4 h3 ha.2.1.symm ha.1.symm] with j q1 q2 q3 q4 q5
  have q3 : (run p z h).ring false i e j = (run p z h).ring false i' e' j := q3
  have hf := ha.2.2 j q1
  obtain ⟨o1, o2⟩ := q4 hf
  obtain ⟨-, o3⟩ := q5 hf.symm
  rw [← slice_ring q1 h1 h3, ← slice_ring q1 h2 h4, Nat.cast_inj] at q3
  have hB : ((run p' z' h').stage j).slice i e = ((run p' z' h').stage j).slice i' e' := le_antisymm (o2.1 q3.le) (o3.1 q3.ge)
  have hB' : ((run p' z' h').ring false i e j) = (run p' z' h').ring false i' e' j := by rw [← slice_ring q2 k1 c1, ← slice_ring q2 k2 c2, hB]
  have ad : s.address = s'.address := by
    have h3 := (L.form.names i i' r r' s s' h1 h2 k1 k2 _ le_rfl _ le_rfl).2
    rw [List.take_length, List.take_length, ← (L.form.form _ _ _ h1 k1).2.2, ← (L.form.form _ _ _ h2 k2).2.2, List.take_length, List.take_length] at h3
    exact h3 ha.1
  have := ring_same (S := (run p' z' h').stage j) q2 k1 k2 c1 c2 ad (by rw [same_moves f1, same_moves f2, ha.2.1]) o1 (t := (run p' z' h').cut i e) (t' := (run p' z' h').cut i' e') (Nat.cast_injective (R := ℤ) hB') b
  exact congrArg Nat.cast this

end two
end CriticalFK.P2113
