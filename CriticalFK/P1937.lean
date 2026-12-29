import CriticalFK.P1937Pair

/-! P1937: **`P1885.Gap6`**, two ends of different callers, at one good sample. A difference of two least lengths of the upper caller is 0 or tends to infinity, so the neighbour stands at the
first (last) slot of the rim of the child (`near`), or far from both ends (`far`), and `P1885.Falls` decides both. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1937
open I01 S08 P799 P965 P1645 P1647 P872 P873 P1338
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op)
open P1801 (OnceAll Work)
open P866 (Steady)
open P865 (firstAt firstAt_eq request_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq birthStep)
open P1885

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n a b : S12.Address} {u i i0 : ℕ} {r r0 : MosaicRequest}

/-- First and last step of an operation are cuts of its caller. -/
theorem cuts_of (Z : Site p ω m c) (h : Op c n i r) : ∃ t u, IsCut c.key.requests n t ∧ IsCut c.key.requests n u ∧
    ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, (Z.smp hj).T i = stp p ω c.key.requests m n t j ∧ (Z.smp hj).U i = stp p ω c.key.requests m n u j := by
  obtain ⟨hi, ha, h1 | h1⟩ := id h
  · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h1
    rename_i a t u
    obtain rfl : a = n := ha
    exact ⟨t, u, .sweep_first (List.mem_of_getElem? hi), .sweep_last (List.mem_of_getElem? hi), .of_forall fun j hj => ⟨firstAt_eq hi, lastAt_eq hi⟩⟩
  · refine ⟨.beforeJump i, .afterJump i, .before hi ha h1, .after hi ha h1, ?_⟩
    filter_upwards [jump_facts Z.good.env hi ha h1] with j hf hj
    obtain ⟨d, z, e, -, -, h2, -, -, -, h3⟩ := hf
    have e1 : (Z.smp hj).T i = stp p ω c.key.requests m n (.beforeJump i) j := (firstAt_eq hi).trans h3
    have e2 : (Z.smp hj).U i = (Z.smp hj).T i + 1 := P1884.jump_U _ h h1
    have e3 : stp p ω c.key.requests m n (.afterJump i) j = stp p ω c.key.requests m n (.beforeJump i) j + 1 := after_eq h2
    exact ⟨e1, by rw [e2, e1, e3]⟩

/-- The child `u` of `a` is born at the bridge `i0`, at every realization. -/
structure Born (c : FiniteChartCode) (a : S12.Address) (u i0 : ℕ) (r0 : MosaicRequest) : Prop where
  op : Op c a i0 r0
  jump : r0.isJump = true
  born : ∀ B : Smp c, (∃ d, mosaicCaller B.x (child a u) = some d) ∧ B.T i0 = birthStep B.x a u

/-- The slots which stand at the first (last) place of the rim. -/
theorem near (F : Falls p ω m c) (Z : Site p ω m c) (hu : Under (child a u) b) (dir : Bool) : ∀ᶠ j in atTop, ∀ (hj : c.Realized (p.finite j ω) (p.scale j) m) σ k t q,
    Kid (Z.smp hj) a u i0 r0 σ k → CEnd c (p.finite j ω) (p.scale j) m b t → Rim (p.finite j ω) (child a u) q t → (if dir = true then q = 0 else q + 1 = k) →
      Ty c (p.finite j ω) (p.scale j) m t (!dir) := by
  by_contra hne
  let W : ℕ → ℕ → Prop := fun j t => CEnd c (p.finite j ω) (p.scale j) m b t ∧ (∃ q, Rim (p.finite j ω) (child a u) q t ∧ if dir = true then q = 0 else (q : ℤ) + 1 = rimLen (p.finite j ω) (child a u)) ∧
    ¬ Ty c (p.finite j ω) (p.scale j) m t (!dir)
  have hQ : ∃ᶠ j in atTop, ∃ t, W j t := (not_eventually.1 hne).mono fun j hj => by
    push Not at hj
    obtain ⟨hj, σ, k, t, q, K, h1, h2, h3, h4⟩ := hj
    refine ⟨t, h1, ⟨q, h2, ?_⟩, h4⟩
    have : rimLen (p.finite j ω) (child a u) = k := K.len
    split_ifs at h3 ⊢ <;> omega
  have he : ∀ j, ∃ e, (∃ t, W j t) → W j e := fun j => by
    by_cases h : ∃ t, W j t
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose e he using he
  cases dir with
  | true =>
    obtain ⟨j, h1, h2⟩ := (F.low _ b _ e hu hQ (.of_forall fun j hj => (he j hj).1) 0 (.of_forall fun j hj => by
      obtain ⟨-, ⟨q, h1, h2⟩, -⟩ := he j hj
      obtain rfl : q = 0 := h2
      exact h1)).exists
    exact (he j h1).2.2 h2
  | false =>
    obtain ⟨j, h1, h2⟩ := (F.high _ b _ e hu hQ (.of_forall fun j hj => (he j hj).1) 0 (.of_forall fun j hj => by
      obtain ⟨-, ⟨q, h1, h2⟩, -⟩ := he j hj
      have h2 : (q : ℤ) + 1 = rimLen (p.finite j ω) (child a u) := h2
      exact ⟨q, h1, by push_cast; omega⟩)).exists
    exact (he j h1).2.2 h2

/-- The slots whose place is a difference of least lengths. -/
theorem far (F : Falls p ω m c) (Z : Site p ω m c) (hu : Under (child a u) b) (hB : Born c a u i0 r0) (h : Op c a i r) (o dir : Bool) :
    ∀ᶠ j in atTop, ∀ (hj : c.Realized (p.finite j ω) (p.scale j) m) σ k t q, Kid (Z.smp hj) a u i0 r0 σ k → CEnd c (p.finite j ω) (p.scale j) m b t →
      Rim (p.finite j ω) (child a u) q t → (if dir = true then σ = .left ∧ q + Lv (Z.smp hj) a i .left o = sideLen (p.finite j ω) a ((Z.smp hj).T i0) .left
        else σ = .right ∧ q + sideLen (p.finite j ω) a ((Z.smp hj).U i0) .right + 3 = Lv (Z.smp hj) a i .right o) → Ty c (p.finite j ω) (p.scale j) m t (!dir) := by
  by_contra hne
  have Hr := Z.real
  have hn : Here p ω a := Hr.mono fun j hj => (hB.op.states (Z.smp hj)).1.1
  obtain ⟨t0, u0, ht0, hu0, C0⟩ := cuts_of Z hB.op
  obtain ⟨t1, u1, ht1, hu1, C1⟩ := cuts_of Z h
  let τ : F14.Side := if dir = true then .left else .right
  let t2 : MosaicTime := if o = true then u1 else t1
  have ht2 : IsCut c.key.requests a t2 := by dsimp only [t2]; split_ifs <;> assumption
  -- the three least lengths
  let X : ℕ → ℤ := lowAt (fun j => p.finite j ω) p.scale c.key.requests m a t0 t0 τ
  let Y : ℕ → ℤ := lowAt (fun j => p.finite j ω) p.scale c.key.requests m a t1 t2 τ
  let V : ℕ → ℤ := lowAt (fun j => p.finite j ω) p.scale c.key.requests m a u0 u0 τ
  have sXY : Sp X Y := Z.good.lows_sp hn ht0 ht0 ht1 ht2 τ
  have sYV : Sp Y V := Z.good.lows_sp hn ht1 ht2 hu0 hu0 τ
  let W : ℕ → ℕ → Prop := fun j t => CEnd c (p.finite j ω) (p.scale j) m b t ∧ ¬ Ty c (p.finite j ω) (p.scale j) m t (!dir) ∧
    ∃ (hj : c.Realized (p.finite j ω) (p.scale j) m) (k q : ℕ), Kid (Z.smp hj) a u i0 r0 τ k ∧ Rim (p.finite j ω) (child a u) q t ∧ q < k ∧
      if dir = true then (q : ℤ) + Y j = X j else (q : ℤ) + V j + 3 = Y j
  have hQ : ∃ᶠ j in atTop, ∃ t, W j t := by
    refine ((not_eventually.1 hne).and_eventually (C0.and C1)).mono fun j ⟨hj, c0, c1⟩ => ?_
    push Not at hj
    obtain ⟨hj, σ, k, t, q, K, h1, h2, h3, h4⟩ := hj
    obtain ⟨a1, a2⟩ := c0 hj
    obtain ⟨a3, a4⟩ := c1 hj
    have hσ : σ = τ := by dsimp only [τ]; split_ifs at h3 ⊢ <;> exact h3.1
    subst hσ
    refine ⟨t, h1, h4, hj, k, q, K, h2, ((K.slots _ _).1 h2).1, ?_⟩
    have eX : X j = sideLen (p.finite j ω) a ((Z.smp hj).T i0) τ := by change ((low _ _ _ _ _ : ℕ) : ℤ) = _; rw [low_self, a1]
    have eV : V j = sideLen (p.finite j ω) a ((Z.smp hj).U i0) τ := by change ((low _ _ _ _ _ : ℕ) : ℤ) = _; rw [low_self, a2]
    have eY : Y j = Lv (Z.smp hj) a i τ o := by
      change ((low _ _ _ _ _ : ℕ) : ℤ) = _
      unfold Lv
      cases o
      · rw [ite_eq_right (by simp)]
        change ((low _ _ _ (stp p ω c.key.requests m a t1 j) _ : ℕ) : ℤ) = _
        rw [low_self, a3]; rfl
      · rw [ite_eq_left rfl, a3, a4]; rfl
    rw [eX, eV, eY]
    cases dir
    · have := h3.2; change (q : ℤ) + _ + 3 = _; exact_mod_cast this
    · have := h3.2; change (q : ℤ) + _ = _; exact_mod_cast this
  -- the side of the bridge is always the same
  obtain ⟨j', t', -, -, hj', k', q', K', -⟩ := hQ.exists
  have hK : ∀ᶠ j in atTop, V j + rimLen (p.finite j ω) (child a u) + 2 = X j := by
    filter_upwards [Hr, C0] with j hj c0
    obtain ⟨a1, a2⟩ := c0 hj
    obtain ⟨σ, k, K⟩ := kid_of hB.op hB.jump K'.flat (hB.born (Z.smp hj)).2 (hB.born (Z.smp hj)).1
    obtain ⟨e, e1, e2⟩ := K.ev
    obtain ⟨e', e1', e2'⟩ := K'.ev
    obtain rfl : σ = τ := by have := P1884.side_same Z.steady hB.op hB.jump _ _ e1 e1'; rwa [e2, e2'] at this
    have eX : X j = sideLen (p.finite j ω) a ((Z.smp hj).T i0) τ := by change ((low _ _ _ _ _ : ℕ) : ℤ) = _; rw [low_self, a1]
    have eV : V j = sideLen (p.finite j ω) a ((Z.smp hj).U i0) τ := by change ((low _ _ _ _ _ : ℕ) : ℤ) = _; rw [low_self, a2]
    have h1 : rimLen (p.finite j ω) (child a u) = k := K.len
    have h2 : sideLen (p.finite j ω) a ((Z.smp hj).U i0) τ + k + 2 = sideLen (p.finite j ω) a ((Z.smp hj).T i0) τ := K.after
    rw [eX, eV, h1]; exact_mod_cast h2
  -- what is read at the mother is read above the child
  have hP : ∀ᶠ j in atTop, ∃ z e s k, BornAt (p.finite j ω) (p.scale j) c.key.requests m a (child a u) i0 z e ∧ e.step = .bridge s k := by
    filter_upwards [Hr, jump_facts Z.good.env hB.op.1 hB.op.2.1 hB.jump] with j hj hf
    obtain ⟨_, _, _, -, -, -, -, -, -, h3⟩ := hf
    obtain ⟨σ, k, K⟩ := kid_of hB.op hB.jump K'.flat (hB.born (Z.smp hj)).2 (hB.born (Z.smp hj)).1
    obtain ⟨d, hd⟩ := K.ex
    obtain ⟨c1, e, h4, h5, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h4 h5
    obtain ⟨e', e1, e2⟩ := K.ev
    have h6 : (Z.smp hj).T i0 = stp p ω c.key.requests m a (.beforeJump i0) j := (firstAt_eq hB.op.1).trans h3
    rw [K.time] at e1 h6
    cases h5.symm.trans e1
    have h7 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a (.beforeJump i0) = birthStep (p.finite j ω) a u := h6.symm
    exact ⟨z, e, σ, k, ⟨⟨by rw [h7]; exact hz, by rw [h7]; exact h5⟩, c1, h4, hd⟩, e2⟩
  have up : ∀ {y}, KK p ω c.key.requests m a y → KK p ω c.key.requests m (child a u) y ∧ Above p ω c.key.requests m (child a u) y := fun hy =>
    ⟨.up hB.op.1 hB.op.2.1 hB.jump hy hP, .up Z.good.three.ready ⟨i0, r0, hB.op.1, hB.op.2.1, hB.jump, hP⟩ hy⟩
  have kX : KK p ω c.key.requests m a X := .low ht0 ht0
  have kY : KK p ω c.key.requests m a Y := .low ht1 ht2
  have kV : KK p ω c.key.requests m a V := .low hu0 hu0
  have he : ∀ j, ∃ e, (∃ t, W j t) → W j e := fun j => by
    by_cases h : ∃ t, W j t
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose e he using he
  have hle : ∀ j, W j (e j) → ∃ k q : ℕ, rimLen (p.finite j ω) (child a u) = k ∧ q < k ∧ if dir = true then (q : ℤ) + Y j = X j else (q : ℤ) + V j + 3 = Y j :=
    fun j ⟨_, _, _, k, q, K, _, h1, h2⟩ => ⟨k, q, K.len, h1, h2⟩
  -- in both cases the place is between 0 and the length
  have b1 : ∃ᶠ j in atTop, Y j ≤ X j ∧ V j < Y j := (hQ.and_eventually hK).mono fun j ⟨h1, h2⟩ => by
    obtain ⟨k, q, h3, h4, h5⟩ := hle j (he j h1)
    cases dir
    · have h5 : (q : ℤ) + V j + 3 = Y j := h5; omega
    · have h5 : (q : ℤ) + Y j = X j := h5; omega
  have l2 : Tendsto (fun j => Y j - V j) atTop atTop := by
    rcases sYV with h | h | h
    · obtain ⟨j, h1, h2⟩ := (b1.and_eventually h).exists; omega
    · exact h
    · obtain ⟨j, h1, h2⟩ := (b1.and_eventually (h.eventually_ge_atTop 0)).exists; omega
  have cE : ∀ᶠ j in atTop, (∃ t, W j t) → CEnd c (p.finite j ω) (p.scale j) m b (e j) := .of_forall fun j hj => (he j hj).1
  rcases sXY with h1 | h1 | h1
  · -- the place is the first or the last one
    obtain ⟨j, h2, h3, h4, h5, hj⟩ := (hQ.and_eventually (h1.and (hK.and ((near (i0 := i0) (r0 := r0) F Z hu dir).and Hr)))).exists
    obtain ⟨c1, c2, hj, k, q, K, c3, c4, c5⟩ := he j h2
    have c6 : rimLen (p.finite j ω) (child a u) = k := K.len
    refine c2 (h5 hj _ _ _ _ K c1 c3 ?_)
    cases dir
    · have c5 : (q : ℤ) + V j + 3 = Y j := c5
      change q + 1 = k; omega
    · have c5 : (q : ℤ) + Y j = X j := c5
      change q = 0; omega
  · -- the place is far from both ends
    cases dir with
    | true =>
      obtain ⟨k1, k2⟩ := up (kX.sub kY)
      refine F.deep _ b _ e hu hQ cE _ k1 k2 (.of_forall fun j hj => ?_) h1 ?_
      · obtain ⟨-, -, -, k, q, -, c3, -, c5⟩ := he j hj
        have c5 : (q : ℤ) + Y j = X j := c5
        exact ⟨q, c3, by omega⟩
      · refine (tendsto_atTop_add_const_right _ (-2) l2).congr' (hK.mono fun j hj => ?_)
        dsimp only; omega
    | false =>
      obtain ⟨k1, k2⟩ := up ((kY.sub kV).sub (.const _ 3))
      refine F.deep _ b _ e hu hQ cE _ k1 k2 (.of_forall fun j hj => ?_) (tendsto_atTop_add_const_right _ (-3) l2) ?_
      · obtain ⟨-, -, -, k, q, -, c3, -, c5⟩ := he j hj
        have c5 : (q : ℤ) + V j + 3 = Y j := c5
        exact ⟨q, c3, by omega⟩
      · refine (tendsto_atTop_add_const_right _ 1 h1).congr' (hK.mono fun j hj => ?_)
        dsimp only; omega
  · obtain ⟨j, h2, h3⟩ := (b1.and_eventually (h1.eventually_gt_atTop 0)).exists; omega

/-- **An end of `a` and an end of a caller below the child `u` of `a`.** -/
theorem main (F : Falls p ω m c) (Z : Site p ω m c) (hu : Under (child a u) b) (dir : Bool) : ∀ᶠ j in atTop, ∀ s ∈ P1801.prts c, s.2.1 = true → ∀ z t,
    (if dir = true then Suc c (p.finite j ω) (p.scale j) m s z t else Suc c (p.finite j ω) (p.scale j) m s t z) → CEnd c (p.finite j ω) (p.scale j) m a z →
      CEnd c (p.finite j ω) (p.scale j) m b t → Ty c (p.finite j ω) (p.scale j) m z dir ∨ Ty c (p.finite j ω) (p.scale j) m t (!dir) := by
  have hN := P1629.Normal.chains Z.normal
  by_cases hb : Occurs (P865.reqs c) b
  swap
  · exact .of_forall fun j s _ _ z t _ _ h => (hb (occ_of h)).elim
  obtain ⟨j0, hj0⟩ := Z.real.exists
  have hk := hb.up hu
  obtain ⟨i0, r0, h1, h2, h3⟩ := P1884.born_op Z.steady hN hk (hk.up (.single ⟨u, rfl⟩)) (Z.smp hj0)
  have hB : Born c a u i0 r0 := ⟨h1, h2, h3⟩
  have Hf : ∀ o, ∀ᶠ j in atTop, ∀ i r, (P865.reqs c)[i]? = some r → Op c a i r →
      ∀ (hj : c.Realized (p.finite j ω) (p.scale j) m) σ k t q, Kid (Z.smp hj) a u i0 r0 σ k → CEnd c (p.finite j ω) (p.scale j) m b t →
      Rim (p.finite j ω) (child a u) q t → (if dir = true then σ = .left ∧ q + Lv (Z.smp hj) a i .left o = sideLen (p.finite j ω) a ((Z.smp hj).T i0) .left
        else σ = .right ∧ q + sideLen (p.finite j ω) a ((Z.smp hj).U i0) .right + 3 = Lv (Z.smp hj) a i .right o) → Ty c (p.finite j ω) (p.scale j) m t (!dir) :=
    fun o => all_reqs fun i r _ => eventually_imp_distrib_left.2 fun h => far F Z hu hB h o dir
  filter_upwards [Z.real, place_ev Z, near (i0 := i0) (r0 := r0) F Z hu dir, Hf true, Hf false] with j hj g1 g2 g3 g4 s hs ho z t hzt hz ht
  obtain ⟨σ, k, K, h | ⟨q, k1, k2⟩ | ⟨q, i, r, o, k0, k1, k2⟩⟩ := pair_of (A := Z.smp hj) Z.steady hN Z.keep hs ho hzt (g1 hj _ _ hz) (g1 hj _ _ ht) hb hu h1 h2 (h3 _).1 (h3 _).2
  · exact .inl h
  · exact .inr (g2 hj _ _ _ _ K ht k1 k2)
  · cases o
    · exact .inr (g4 i r k0.1 k0 hj _ _ _ _ K ht k1 k2)
    · exact .inr (g3 i r k0.1 k0 hj _ _ _ _ K ht k1 k2)

/-- **`P1885.Gap6`: two ends of different callers.** -/
theorem Gap6_of : CriticalFK.P1885.Gap6 := by
  intro Ω _ p ω m c Z F s hs ho a b hab
  have hN := P1629.Normal.chains Z.normal
  by_cases h1 : Under a b
  · obtain ⟨u, hu⟩ := (P1514.under_strict h1).resolve_left hab
    filter_upwards [main F Z hu true] with j H v w hvw hv hw
    exact H s hs ho v w hvw hv hw
  by_cases h2 : Under b a
  · obtain ⟨u, hu⟩ := (P1514.under_strict h2).resolve_left (Ne.symm hab)
    filter_upwards [main F Z hu false] with j H v w hvw hv hw
    exact (H s hs ho w v hvw hw hv).symm
  filter_upwards [Z.real, place_ev Z] with j hj g1 v w hvw hv hw
  exact ((Z.joint.tree _ _ _ hj s hs ho v w hvw a b (occ_of hv) (occ_of hw) (liv_of (A := Z.smp hj) Z.steady hN (g1 hj _ _ hv))
    (liv_of (A := Z.smp hj) Z.steady hN (g1 hj _ _ hw))).elim h1 h2).elim

end CriticalFK.P1937
#print axioms CriticalFK.P1937.Gap6_of
