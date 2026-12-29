import CriticalFK.P1683Cover
import CriticalFK.P1514
import CriticalFK.P1630Plan

/-! P1683: late stages of a typical sample are clean; the target. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1683
open S08 I01 P1153 P1374 P1160 P865 P1514 P873

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

theorem ends_ne (g : Base p ω) {a v} (hv : (p.limit ω).tree a = .inr v) {f f' s s'} (h : P1374.End p ω a v f s)
    (h' : P1374.End p ω a v f' s') (hs : s ≠ s') : ∀ᶠ j in atTop, f j ≠ f' j := by
  rcases lt_or_gt_of_ne hs with h1 | h1
  · exact (lt_end g hv h h' h1).mono fun j h => h.ne
  · exact (lt_end g hv h' h h1).mono fun j h => h.ne'

/-- Two jumps of the limit are not at neighbouring steps. -/
theorem jumps_far (g : Base p ω) {a v} (hv : (p.limit ω).tree a = .inr v) {I I' τ τ'} (h : G (path v) τ ≠ 0 ∧ At p ω a v I τ)
    (h' : G (path v) τ' ≠ 0 ∧ At p ω a v I' τ') : ∀ᶠ j in atTop, I' j + 1 ≠ I j := by
  have e : P1374.End p ω a v I τ := .inr ⟨h.1, I, 0, zero_le_one, h.2, .of_forall fun _ => rfl⟩
  have e' : P1374.End p ω a v (fun j => I' j + 1) τ' := .inr ⟨h'.1, I', 1, le_rfl, h'.2, .of_forall fun _ => rfl⟩
  by_cases hs : τ' = τ
  · subst hs
    filter_upwards [h.2.same g hv h'.2] with j hj; omega
  · exact ends_ne g hv e' e hs

theorem designated_jump {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n k l} (hd : designatedStep x P q m n k = some l) :
    ∃ r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n := by
  unfold designatedStep at hd
  cases hk : q[k]? with
  | none => simp [hk] at hd
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [hk] at hd
    cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.address]

theorem clean_ev (H : Typ p ω m h) : ∀ᶠ j in atTop, Clean (p.finite j ω) (p.scale j) (mosaicRequests h) m := by
  let q := mosaicRequests h
  have g := H.base
  have ev : ∀ {Q : ℕ → S12.Address → ℕ → Prop}, (∀ n s, Occurs q (child n s) → ∀ᶠ j in atTop, Q j n s) →
      ∀ᶠ j in atTop, ∀ n s, Occurs q (child n s) → Q j n s := by
    intro Q hQ
    have : ∀ᶠ j in atTop, ∀ n ∈ {n | Named q n}, ∀ s ∈ {s | Occurs q (child n s)}, Q j n s :=
      (named_finite q).eventually_all.2 fun n _ => (births_finite q n).eventually_all.2 fun s hs => hQ n s hs
    exact this.mono fun j hj n s hs => hj n (named_parent hs) s hs
  have birth : ∀ n s, Occurs q (child n s) → ∃ a v, (p.limit ω).tree a = .inr v ∧ Follows p ω n a ∧ ∃ I τ,
      P1374.End p ω a v I τ ∧ (G (path v) τ ≠ 0 ∧ At p ω a v I τ) ∧ ∀ᶠ j in atTop, birthStep (p.finite j ω) n s = I j := by
    intro n s hs
    obtain ⟨a, v, hv, hf⟩ := node_of H (named_parent hs)
    obtain ⟨I, τ, E, -⟩ := birth_ends H hv hf hs
    exact ⟨a, v, hv, hf, I, τ, E.isEnd, E.jump (.inr ⟨s, rfl⟩), E.eq⟩
  have h1 : ∀ᶠ j in atTop, ∀ n s, Occurs q (child n s) → birthStep (p.finite j ω) n s ≠ 0 := by
    refine ev fun n s hs => ?_
    obtain ⟨a, v, hv, -, I, τ, E, J, e⟩ := birth n s hs
    have E0 : P1374.End p ω a v (fun _ => 0) 0 := .inl ⟨G_zero _, fun j => by simp⟩
    filter_upwards [e, ends_ne g hv E E0 (by rintro rfl; exact J.1 (G_zero _))] with j k1 k2
    rw [k1]; exact k2
  have h2 : ∀ᶠ j in atTop, ∀ n s, Occurs q (child n s) → ∀ s' ∈ {s' | Occurs q (child n s')},
      birthStep (p.finite j ω) n s' + 1 ≠ birthStep (p.finite j ω) n s := by
    refine ev fun n s hs => (births_finite q n).eventually_all.2 fun s' hs' => ?_
    obtain ⟨a, v, hv, hf, I, τ, E, J, e⟩ := birth n s hs
    obtain ⟨I', τ', E', -⟩ := birth_ends H hv hf hs'
    filter_upwards [e, E'.eq, jumps_far g hv J (E'.jump (.inr ⟨s', rfl⟩))] with j k1 k2 k3
    change birthStep _ _ _ = _ at k2
    rw [k1, k2]; exact k3
  have h3 : ∀ᶠ j in atTop, ∀ n s, Occurs q (child n s) → ∀ i ∈ Iio q.length, ∀ t u, q[i]? = some (.sweep n t u) →
      lastAt (p.finite j ω) (p.scale j) m q i = birthStep (p.finite j ω) n s →
      ∃ k r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n ∧
        firstAt (p.finite j ω) (p.scale j) m q k = birthStep (p.finite j ω) n s := by
    refine ev fun n s hs => (finite_Iio _).eventually_all.2 fun i _ => ?_
    by_cases hex : ∃ t u, q[i]? = some (.sweep n t u)
    swap
    · exact .of_forall fun j t u hi => (hex ⟨t, u, hi⟩).elim
    obtain ⟨t, u, hi⟩ := hex
    obtain ⟨a, v, hv, hf, I, τ, E, J, e⟩ := birth n s hs
    have hV := H.legal.at hi
    suffices R : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n u = birthStep (p.finite j ω) n s →
        ∃ k r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n ∧
          firstAt (p.finite j ω) (p.scale j) m q k = birthStep (p.finite j ω) n s by
      refine R.mono fun j hj t' u' hi' he => ?_
      cases hi.symm.trans hi'
      rw [lastAt_eq hi] at he
      exact hj he
    -- a designated step
    have des : ∀ k, (∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n k).isSome) →
        ∃ r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n ∧
          ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n k = some (firstAt (p.finite j ω) (p.scale j) m q k) := by
      intro k hk
      obtain ⟨j0, hj0⟩ := hk.exists
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hj0
      obtain ⟨r, h1, h2, h3⟩ := designated_jump hl
      exact ⟨r, h1, h2, h3, (H.legal.at h1).mono fun j hj => h3 ▸ (jump_step h1 h2 hj).1⟩
    cases u with
    | start => filter_upwards [h1] with j hj he; exact (hj n s hs he.symm).elim
    | stop => obtain ⟨j, hj⟩ := hV.exists; exact absurd rfl hj.2.2.2.2.1.2.1
    | mark lo hi' k =>
      obtain ⟨j0, hj0⟩ := hV.exists
      obtain ⟨b0, b1, b2, -⟩ := hj0.2.2.2.2.1.1
      have hG := (H.quiet lo hi' k b1 a v hv).1
      have E' : P1374.End p ω a v (fun j => ⌊F05.peelingTime (p.scale j) * ((mosaicTime m (.mark lo hi' k)).toNNReal : ℝ)⌋₊)
          (mosaicTime m (.mark lo hi' k)).toNNReal := .inl ⟨hG, fun _ => rfl⟩
      filter_upwards [e, ends_ne g hv E' E (by intro h; rw [h] at hG; exact J.1 hG)] with j k1 k2 he
      refine (k2 ?_).elim
      rw [← k1, ← he, Real.coe_toNNReal _ (b0.trans b2.le)]
      rfl
    | beforeJump k =>
      obtain ⟨r, r1, r2, r3, r4⟩ := des k (hV.mono fun j hj => hj.2.2.2.2.1.2.2 k (.inl rfl))
      filter_upwards [r4] with j hj he
      refine ⟨k, r, r1, r2, r3, ?_⟩
      rw [← he]; simp [requestStep, hj]
    | afterJump k =>
      obtain ⟨r, r1, r2, r3, r4⟩ := des k (hV.mono fun j hj => hj.2.2.2.2.1.2.2 k (.inr rfl))
      obtain ⟨f, σ, E'⟩ := lab_ends H hv hf (u := .first k) ⟨r, r1, r3, .inr (.inl r2)⟩
      filter_upwards [r4, e, E'.eq, jumps_far g hv J (E'.jump (.inl ⟨k, r, rfl, r1, r2⟩))] with j k1 k2 k3 k4 he
      refine (k4 ?_).elim
      change firstAt _ _ _ _ _ = _ at k3
      rw [← k2, ← he, ← k3]
      simp [requestStep, k1, q]
  filter_upwards [h1, h2, h3] with j k1 k2 k3
  exact ⟨k1, fun n s s' hs hs' => k2 n s hs s' hs', fun n s i t u hs hi =>
    k3 n s hs i (List.getElem?_eq_some_iff.mp hi).1 t u hi⟩

/-- A terminal row of a realized code belongs to a terminal request. -/
theorem row_request {c : FiniteChartCode} {x : PalmSample} {P : ℝ} (hx : c.Realized x P m) {b : Fin c.blocks} {i : Fin (c.dim b)} {t}
    (h : c.rows[b][i] = .terminal t) : ∃ a u, (reqs c)[t]? = some (MosaicRequest.terminal a u) := by
  have hs : c.rows = c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup := by
    conv_lhs => rw [← hx.2]
    rfl
  have hm : c.rows[b] ∈ c.rows := List.getElem_mem b.isLt
  obtain ⟨g, -, he⟩ := List.mem_map.mp ((congrArg (c.rows[b] ∈ ·) hs).mp hm)
  have hq : SlotRowQuery.terminal t ∈ c.rows[b] := h ▸ List.getElem_mem i.isLt
  rw [← he, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hq
    unfold pieceRows at hk
    cases hr : (mosaicRequests c.key.requests)[k]? with
    | none => simp [hr] at hk
    | some r =>
      simp only [hr] at hk
      cases r <;> simp_all [retainedTerminal, MosaicRequest.isChunk, MosaicRequest.isSweep]
  · simp only [transportRows, List.mem_flatMap] at hq
    obtain ⟨_, _, _, _, _, _, hq⟩ := hq
    simp at hq

/-- **`P1630.Gap2`**, from the existence of the tree and the fan theorem of Section 4.8. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap2 := by
  intro Ω _ p hp B b hb c bound
  have pp := hp.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hk : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p := by
    rcases hp with hp | ⟨n, hp, -⟩
    · exact .inl hp.1
    · exact .inr ⟨n, hp⟩
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hT := typical_ae h1 h3 hk hp.limits
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  filter_upwards [hT', quiet_ae mt (hT.mono fun ω h => h.2)] with z a1 a2 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz.2.1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  refine ⟨box _ _ ((reqs c).length + 2 + (reqs c).length), ?_⟩
  filter_upwards [hR, sit_ev H, clean_ev H] with j k1 k2 k3 b i ⟨t, ht⟩
  obtain ⟨a, u, hr⟩ := row_request k1 ht
  obtain ⟨v, q1, e, q2, q3, q4⟩ := terminal_row (adm_of k1.1) k2 k3 hr
  refine ⟨e, q2, ?_, fun w hw => ?_⟩
  · rw [ht, q1, q3]
  · rw [q4 w hw]
    change _ = P875.countOf c.key.requests _ _ _ c.rows[b][i] w
    rw [ht]

end CriticalFK.P1683
#print axioms CriticalFK.P1683.Gap2_of
