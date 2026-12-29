import CriticalFK.P1755Gap
import CriticalFK.P1160Small
import CriticalFK.P1404Dead
import CriticalFK.P1300Atoms

/-! P1755: at one sample whose nodes converge to good nodes, a realized chart has no gap from some size on. Both ends of a gap
which is there infinitely often have a time in the limit, and a jump of the limit path lies between them; its step cuts off
a disk with a triangle. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1755
open I01 S08 P1153 P1374 P1160 P1302 P1597

/-- Finitely many alternatives: one of them holds infinitely often. -/
theorem pigeon {ι : Type*} [Finite ι] {l : Filter ℕ} {q : ι → ℕ → Prop} (h : ∃ᶠ j in l, ∃ i, q i j) : ∃ i, ∃ᶠ j in l, q i j := by
  by_contra hn
  simp only [not_exists, not_frequently] at hn
  exact h ((eventually_all.2 hn).mono fun j hj ⟨i, hi⟩ => hj i hi)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem dense_of (hG : ∀ A, Good (val (p.limit ω) A)) : P1291.Dense p ω :=
  fun _ _ hv _ _ hu hw => (node_good hG hv).jumps hu hw

/-- A window which is not empty infinitely often contains a step which cuts off a disk with a triangle, from some size on. -/
theorem jump_volume (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {f k : ℕ → ℕ} {s τ : ℝ≥0}
    (hs : End p ω a v f s) (ht : End p ω a v k τ) (hτ : (τ : ℝ) ≤ (life v).toReal) (h : ∃ᶠ j in atTop, f j < k j) :
    ∃ I : ℕ → ℕ, ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j ∧ ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e ∧
      S03.diskVolume e.child.filling.2 ≠ 0 := by
  have key : ∀ θ : ℝ≥0, G (path v) θ ≠ 0 → (θ : ℝ) ≤ (life v).toReal →
      (∀ I, At p ω a v I θ → ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j) →
      ∃ I : ℕ → ℕ, ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j ∧ ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e ∧
        S03.diskVolume e.child.filling.2 ≠ 0 := by
    intro θ h0 h1 h2
    obtain ⟨I, n, hI, hk⟩ := jump_kid g hv (top_of h1) h0
    refine ⟨I, ?_⟩
    have h3 := (area_tendsto g hG (P873.child a n)).eventually (lt_mem_nhds (hG (P873.child a n)).area_pos)
    filter_upwards [h2 I hI, hk, h3] with j ⟨q1, q2⟩ ⟨e, d, q3, _, q4⟩ q5
    refine ⟨q1, q2, e, q3, fun h0 => ?_⟩
    have e1 : P594.diskSize (P873.child a n) (p.finite j ω) = S03.diskVolume e.child.filling.2 := by
      unfold P594.diskSize
      rw [q4]
      change S03.diskVolume (detachedCaller _ d e).disk.filling.2 = _
      rw [P505.detachedCaller_disk]
    rw [e1, h0] at q5
    simp at q5
  rcases lt_trichotomy s τ with h1 | rfl | h1
  · obtain ⟨σ, ⟨h2, h3⟩, h4⟩ := dense_of hG a v hv s τ h1 hτ
    refine key σ h4 ((NNReal.coe_le_coe.2 h3.le).trans hτ) fun I hI => ?_
    filter_upwards [lt_ev g tendsto_id (hs.tendsto g hv) (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h2),
      lt_ev g tendsto_id (at_tendsto g hv hI) (ht.tendsto g hv) (NNReal.coe_lt_coe.2 h3)] with j q1 q2
    exact ⟨q1.le, q2⟩
  · rcases hs with ⟨h0, h2⟩ | ⟨h0, I, c, -, h2, h3⟩
    · obtain ⟨-, h4⟩ := ht.resolve_right fun h => h.1 h0
      obtain ⟨j, hj⟩ := h.exists
      rw [h2, h4] at hj
      exact absurd hj (lt_irrefl _)
    · obtain ⟨-, I', c', hc', h4, h5⟩ := ht.resolve_left fun h => h0 h.1
      refine key s h0 hτ fun J hJ => ?_
      have h6 := h2.same g hv h4
      have h7 := h2.same g hv hJ
      obtain ⟨j, hj, q1, q2, q3⟩ := (h.and_eventually (h3.and (h5.and h6))).exists
      filter_upwards [h3, h5, h6, h7] with j r1 r2 r3 r4
      omega
  · obtain ⟨j, hj, h2⟩ := (h.and_eventually
      (lt_ev g tendsto_id (ht.tendsto g hv) (hs.tendsto g hv) (NNReal.coe_lt_coe.2 h1))).exists
    exact absurd hj (lt_asymm h2)

/-- The step of an entered child is the step at a jump of the limit. -/
theorem child_at (g : Base p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    {b : S12.Address} (hb : b.dropLast = n) (h : ∃ᶠ j in atTop, (childStep (p.finite j ω) b).isSome) :
    ∃ (I : ℕ → ℕ) (θ : ℝ≥0), G (path v) θ ≠ 0 ∧ At p ω a v I θ ∧ ∀ᶠ j in atTop, childStep (p.finite j ω) b = some (I j) := by
  obtain ⟨κ, f, r, hκ, hD⟩ : ∃ (κ : ℚ) (f : Bool) (r : ℕ), 0 < κ ∧
      ∀ x : PalmSample, childStep x b = (mosaicJumpIndices x n (palmBlue x) κ f)[r]? := by
    obtain ⟨j, hj⟩ := h.exists
    unfold childStep at hj ⊢
    dsimp only at hj ⊢
    rw [hb] at hj
    simp only [hb]
    cases h1 : b.getLast? with
    | none => simp [h1] at hj
    | some i =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hj ⊢
      cases h2 : (Encodable.decode (α := Bool × ℚ × ℕ) (if n = [] then i - 1 else i)) with
      | none => simp [h2] at hj
      | some z =>
        obtain ⟨f, κ, r⟩ := z
        simp only [h2, Option.bind_some] at hj ⊢
        by_cases hκ : κ ≤ 0
        · simp [hκ] at hj
        · exact ⟨κ, f, r, not_le.1 hκ, fun x => by rw [ite_eq_right hκ]⟩
  obtain ⟨κ₂, hκ₂, hsame⟩ := blue_same g hv hκ
  obtain ⟨I, θ, -, h0, hI, hsel⟩ := jump_selected g hv hκ₂ (f := f) (r := r) ((h.and_eventually (hsame.and hf)).mono (by
    rintro j ⟨h1, h2, h3⟩
    rwa [hD, jumps_same h3, h2 f] at h1))
  refine ⟨I, θ, h0, hI, ?_⟩
  filter_upwards [hsel, hsame, hf] with j h1 h2 h3
  rw [hD, jumps_same h3, h2 f, h1]

theorem same_limit (g : Base p ω) {f h : ℕ → ℕ} {s t : ℝ} (h1 : Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s))
    (h2 : Tendsto (fun j => (h j : ℝ) / T p j) atTop (𝓝 t)) (he : ∃ᶠ j in atTop, f j = h j) : s = t :=
  tendsto_nhds_unique_of_frequently_eq h1 h2 (he.mono fun j hj => by rw [hj])

theorem designated_jump {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : S12.Address} {i l : ℕ} (h : designatedStep x P q m n i = some l) :
    ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n := by
  unfold designatedStep at h
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    cases r <;> simp only [hr, reduceCtorEq] at h
    all_goals
      split_ifs at h with hb
      exact ⟨rfl, hb⟩

abbrev X (p : PrimaryData Ω) (ω : Ω) (c : FiniteChartCode) (m : MosaicMarks) (j i : ℕ) (r : MosaicRequest) :=
  rd c (p.finite j ω) (p.scale j) m i r

/-- The step after a sweep or a jump has a time in the limit. -/
theorem last_end (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hq : Positive (mosaicRequests c.key.requests))
    {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {k r}
    (hk : (mosaicRequests c.key.requests)[k]? = some r) (hr : r.address = n) (hs : r.isSweep = true ∨ r.isJump = true)
    (h : ∃ᶠ j in atTop, (X p ω c m j k r).Valid (p.scale j) (mosaicRequests c.key.requests) m) :
    ∃ f s, End p ω a v f s ∧ ∀ᶠ j in atTop, (X p ω c m j k r).last = f j := by
  by_cases hj : r.isJump = true
  · have h1 : ∃ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n k).isSome :=
      h.mono fun j hj' => by rw [← hr, (jump_first hk hj hj').1]; rfl
    obtain ⟨I, τ, -, h2, h3, h4⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq h1)
    refine ⟨fun j => I j + 1, τ, .inr ⟨h2, I, 1, le_rfl, h3, .of_forall fun j => rfl⟩, ?_⟩
    filter_upwards [h4] with j hj4
    subst hr
    cases r with
    | bridge b ε | face b ε | chunk b ε t u =>
      unfold designatedStep at hj4
      simp only [hk, MosaicRequest.address, ite_true] at hj4
      have hlt : I j < (mosaicTrace (p.finite j ω) b).length :=
        List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? hj4)).1
      have hm := List.getElem?_eq_getElem hlt
      simp only [X, rd, readMosaicPiece, MosaicRequest.address, mosaicJump, hj4, hm, Option.bind_eq_bind, Option.bind_some]
    | _ => cases hj
  · cases r with
    | sweep b t u =>
      obtain rfl : b = n := hr
      obtain ⟨f, s, h1, -, h2⟩ := P1160.end_of g hG hv hf hq hQ (t := u) (P1513.time_persist g hv hf hq (h.mono fun j hj => hj.2.2.2.2.1))
      exact ⟨f, s, h1, h2⟩
    | _ => simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hs hj

/-- The front of a piece behind a gap has a time in the limit; if this is a jump, the piece begins with it. -/
theorem front_end (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hq : Positive (mosaicRequests c.key.requests))
    {i r} {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω r.address a) (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧ 0 < (X p ω c m j i r).first ∧
      ¬ Covered c (p.finite j ω) (p.scale j) m r.address ((X p ω c m j i r).first - 1)) :
    ∃ f s, End p ω a v f s ∧ (s : ℝ) ≤ (life v).toReal ∧ (G (path v) s ≠ 0 → At p ω a v f s) ∧
      ∀ᶠ j in atTop, (X p ω c m j i r).first = f j := by
  have hval : ∃ᶠ j in atTop, (X p ω c m j i r).Valid (p.scale j) (mosaicRequests c.key.requests) m :=
    h.mono fun j hj => (P865.adm_of hj.1.1).valid i r hi
  suffices H : ∃ f s, End p ω a v f s ∧ (G (path v) s ≠ 0 → At p ω a v f s) ∧ ∀ᶠ j in atTop, (X p ω c m j i r).first = f j by
    obtain ⟨f, s, h1, h2, h3⟩ := H
    refine ⟨f, s, h1, ?_, h2, h3⟩
    refine le_of_tendsto_of_tendsto_of_frequently (h1.tendsto g hv) (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1 ?_
    refine (h.and_eventually (h3.and (hf.and ((T_atTop g.scale).eventually_gt_atTop 0)))).mono ?_
    rintro j ⟨q1, q2, q3, q4⟩
    have h5 := (piece_front q1.1.1 hi q1.2.1).2.2.2
    rw [trace_same q3] at h5
    change (X p ω c m j i r).first ≤ _ at h5
    rw [q2] at h5
    exact (div_le_div_iff_of_pos_right q4).2 (by exact_mod_cast h5)
  have desig : ∀ i', (∃ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address i').isSome) →
      ∃ f s, End p ω a v f s ∧ (G (path v) s ≠ 0 → At p ω a v f s) ∧
        ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address i' = some (f j) := by
    intro i' h1
    obtain ⟨I, τ, -, h2, h3, h4⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq h1)
    exact ⟨I, τ, .inr ⟨h2, I, 0, zero_le_one, h3, .of_forall fun j => rfl⟩, fun _ => h3, h4⟩
  have clock : ∀ t, (∀ j, (X p ω c m j i r).first = requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address t) →
      (∃ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address t) →
      ∃ f s, End p ω a v f s ∧ (G (path v) s ≠ 0 → At p ω a v f s) ∧ ∀ᶠ j in atTop, (X p ω c m j i r).first = f j := by
    intro t ht hV
    cases t with
    | start =>
      obtain ⟨j, hj⟩ := h.exists
      rw [ht] at hj
      exact absurd hj.2.1 (lt_irrefl _)
    | stop => obtain ⟨j, hj⟩ := hV.exists; exact absurd rfl hj.2.1
    | mark lo hi k =>
      obtain ⟨j, hj⟩ := hV.exists
      obtain ⟨h1, h0, h2, -⟩ := hj.1
      have h3 := (hQ lo hi k (by exact_mod_cast h0) a v hv).1
      have e : ((mosaicTime m (.mark lo hi k)).toNNReal : ℝ) = mosaicTime m (.mark lo hi k) := Real.coe_toNNReal _ (h1.trans h2.le)
      refine ⟨_, _, .inl ⟨h3, fun j => rfl⟩, fun h => absurd h3 h, .of_forall fun j => ?_⟩
      rw [ht, e]; rfl
    | beforeJump i' =>
      obtain ⟨f, s, h1, h2, h3⟩ := desig i' (hV.mono fun j hj => hj.2.2 i' (.inl rfl))
      refine ⟨f, s, h1, h2, h3.mono fun j hj => ?_⟩
      rw [ht]; simp only [requestStep, hj, Option.getD_some]
    | afterJump i' =>
      exfalso
      have hV' := P1513.time_persist g hv hf hq hV
      obtain ⟨j, ⟨h1, h2, h3⟩, h4⟩ := (h.and_eventually hV').exists
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h4.2.2 i' (.inr rfl))
      obtain ⟨r', q1, q2, q3⟩ := designated_jump hl
      obtain ⟨q4, q5⟩ := jump_first q1 q2 ((P865.adm_of h1.1).valid i' r' q1)
      rw [q3, hl] at q4
      have q6 := Option.some.inj q4
      have e1 : (X p ω c m j i r).first = l + 1 := by rw [ht]; simp only [requestStep, hl, Option.map_some, Option.getD_some]
      refine h3 ⟨i', r', q1, q3, .inr q2, ?_, ?_⟩ <;> omega
  obtain ⟨j₀, h1, h2, -⟩ := h.exists
  obtain ⟨hc, hfr, -⟩ := piece_front h1.1 hi h2
  by_cases hj : r.isJump = true
  · obtain ⟨f, s, h3, h4, h5⟩ := desig i (hval.mono fun j hj' => by rw [(jump_first hi hj hj').1]; rfl)
    have h6 : ∃ᶠ j in atTop, (X p ω c m j i r).first = f j := (hval.and_eventually h5).mono fun j ⟨q1, q2⟩ =>
      Option.some.inj ((jump_first hi hj q1).1.symm.trans q2)
    refine ⟨f, s, h3, h4, ?_⟩
    clear clock desig
    filter_upwards [h5] with j hj4
    cases r with
    | bridge b ε | face b ε | chunk b ε t u =>
      unfold designatedStep at hj4
      simp only [hi, MosaicRequest.address, ite_true] at hj4
      have hlt : f j < (mosaicTrace (p.finite j ω) b).length :=
        List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? hj4)).1
      have hm := List.getElem?_eq_getElem hlt
      simp only [X, rd, readMosaicPiece, MosaicRequest.address, mosaicJump, hj4, hm, Option.bind_eq_bind, Option.bind_some]
    | _ => cases hj
  · cases r with
    | sweep b t u => exact clock t (fun j => rfl) (hval.mono fun j hj => hj.2.2.2.1)
    | terminal b t => exact clock t (fun j => rfl) (hval.mono fun j hj => hj.2.2.2.1)
    | central t u => exact (hc ⟨t, u, rfl⟩).elim
    | fresh b => exact (hfr b rfl).elim
    | _ => simp [MosaicRequest.isJump] at hj

/-- No window with two limits of its ends consists of steps without a triangle infinitely often. -/
theorem no_idle (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {f k : ℕ → ℕ} {s τ : ℝ≥0}
    (hs : End p ω a v f s) (ht : End p ω a v k τ) (hτ : (τ : ℝ) ≤ (life v).toReal)
    (h : ∃ᶠ j in atTop, f j < k j ∧ ∀ l, f j ≤ l → l < k j → ∀ e, (mosaicTrace (p.finite j ω) n)[l]? = some e → S03.diskVolume e.child.filling.2 = 0) :
    False := by
  obtain ⟨I, hI⟩ := jump_volume g hG hv hs ht hτ (h.mono fun j hj => hj.1)
  obtain ⟨j, ⟨-, h1⟩, ⟨h2, h3, e, h4, h5⟩, h6⟩ := (h.and_eventually (hI.and hf)).exists
  exact h5 (h1 _ h2 h3 e (by rw [trace_same h6]; exact h4))

theorem mem_entered' {x : PalmSample} {n : S12.Address} {l : ℕ} (h : l ∈ entered c x n) :
    ∃ b : {b // b ∈ callers c}, b.1.dropLast = n ∧ childStep x b.1 = some l := by
  obtain ⟨b, hb, h1⟩ := List.mem_filterMap.1 h
  split_ifs at h1 with h2
  exact ⟨⟨b, hb⟩, h2.2.2, h1⟩

/-- **No gap from some size on.** -/
theorem noGap_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m →
      P1300.NoGap (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) := by
  by_contra hcon
  have h1 : ∃ᶠ j in atTop, ∃ i : Fin (mosaicRequests c.key.requests).length, c.Realized (p.finite j ω) (p.scale j) m ∧
      Filled c (p.finite j ω) (p.scale j) m ∧ 0 < (X p ω c m j i (mosaicRequests c.key.requests)[i]).first ∧
      ¬ Covered c (p.finite j ω) (p.scale j) m (mosaicRequests c.key.requests)[i].address
        ((X p ω c m j i (mosaicRequests c.key.requests)[i]).first - 1) := by
    refine ((not_eventually.1 hcon).and_eventually (P1404.live_ev g (dense_of hG) hQ c)).mono ?_
    rintro j ⟨h1, h2⟩
    obtain ⟨h1, h3⟩ := Classical.not_imp.1 h1
    unfold P1300.NoGap at h3
    push Not at h3
    obtain ⟨q, h4, h5, h6⟩ := h3
    obtain ⟨i, h7, h8⟩ := piece_read h4
    obtain ⟨hi, h9⟩ := List.getElem?_eq_some_iff.1 h7
    have h10 : q = X p ω c m j i (mosaicRequests c.key.requests)[i] := by rw [h9]; exact h8
    have h11 : 0 < (X p ω c m j i (mosaicRequests c.key.requests)[i]).first := h10 ▸ h5
    refine ⟨⟨i, hi⟩, h1, filled_of h1.1 (h2 h1), h11, front_free h1.1 (List.getElem?_eq_getElem hi) h11 fun k r' q1 q2 q3 q4 => ?_⟩
    refine h6 _ (piece_mem q1) ?_ ?_ ?_
    · rw [P865.request_eq, q2]; exact congrArg _ h9
    · rw [P865.request_eq]; exact q3
    · rw [q4]; exact congrArg _ h10.symm
  obtain ⟨⟨i, hi⟩, h1⟩ := pigeon h1
  have hr : (mosaicRequests c.key.requests)[i]? = some (mosaicRequests c.key.requests)[i] := List.getElem?_eq_getElem hi
  change ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧
      Filled c (p.finite j ω) (p.scale j) m ∧ 0 < (X p ω c m j i (mosaicRequests c.key.requests)[i]).first ∧
      ¬ Covered c (p.finite j ω) (p.scale j) m (mosaicRequests c.key.requests)[i].address
        ((X p ω c m j i (mosaicRequests c.key.requests)[i]).first - 1) at h1
  generalize (mosaicRequests c.key.requests)[i] = r at h1 hr
  have hq : Positive (mosaicRequests c.key.requests) := by
    obtain ⟨j, hj⟩ := h1.exists
    exact P1404.positive_of hj.1.1.2.1
  obtain ⟨a, v, hv, hf⟩ := follow g r.address (P1513.persist g r.address (h1.mono fun j hj =>
    P865.caller_of ((P865.adm_of hj.1.1).valid i r hr) (piece_front hj.1.1 hr hj.2.2.1).1))
  obtain ⟨f, s, hs, hlife, hat, hfirst⟩ := front_end g hG hQ hq hv hf hr (h1.mono fun j hj => ⟨hj.1, hj.2.2⟩)
  have h2 := h1.mono fun j hj => And.intro hj (gap_shape hj.1.1 hj.2.1 hr hj.2.2.1 hj.2.2.2)
  have h3 := (h2.and_eventually hfirst).mono fun j ⟨⟨q1, q2⟩, q3⟩ => by
    rw [show (rd c (p.finite j ω) (p.scale j) m i r).first = f j from q3] at q2
    exact And.intro q1 (And.intro (show 0 < f j from q3 ▸ q1.2.2.1) q2)
  clear h2
  have h4 : (∃ᶠ j in atTop, 0 < f j ∧ f j - 1 ∈ entered c (p.finite j ω) r.address) ∨ ∃ᶠ j in atTop,
      c.Realized (p.finite j ω) (p.scale j) m ∧ ∃ g < f j, Begins c (p.finite j ω) (p.scale j) m r.address g ∧ ∀ l, g ≤ l → l < f j →
        ∀ e, (mosaicTrace (p.finite j ω) r.address)[l]? = some e → S03.diskVolume e.child.filling.2 = 0 := by
    rw [← frequently_or_distrib]
    exact h3.mono fun j hj => hj.2.2.imp (fun h => ⟨hj.2.1, h⟩) fun h => ⟨hj.1.1, h⟩
  have child : ∀ b : {b // b ∈ callers c}, b.1.dropLast = r.address → (∃ᶠ j in atTop, (childStep (p.finite j ω) b.1).isSome) →
      ∃ (I : ℕ → ℕ) (θ : ℝ≥0), G (path v) θ ≠ 0 ∧ P1374.At p ω a v I θ ∧ ∀ᶠ j in atTop, childStep (p.finite j ω) b.1 = some (I j) :=
    fun b hb h => child_at g hv hf hb h
  rcases h4 with h4 | h4
  · obtain ⟨b, h5⟩ := pigeon (h4.mono fun j hj => (mem_entered' hj.2).imp fun b hb => And.intro hj.1 hb)
    obtain ⟨j, hj⟩ := h5.exists
    obtain ⟨I, θ, h0, h6, h7⟩ := child b hj.2.1 (h5.mono fun j hj => by rw [hj.2.2]; rfl)
    have h8 : ∃ᶠ j in atTop, I j + 1 = f j := (h5.and_eventually h7).mono fun j ⟨⟨q1, _, q2⟩, q3⟩ => by
      have := Option.some.inj (q3.symm.trans q2)
      omega
    have h9 : End p ω a v (fun j => I j + 1) θ := .inr ⟨h0, I, 1, le_rfl, h6, .of_forall fun j => rfl⟩
    obtain rfl : θ = s := NNReal.coe_injective (same_limit g (h9.tendsto g hv) (hs.tendsto g hv) h8)
    obtain ⟨j, q1, q2⟩ := (h8.and_eventually (h6.same g hv (hat h0))).exists
    omega
  · have h5 : ∃ᶠ j in atTop, ∃ o : Unit ⊕ Fin (mosaicRequests c.key.requests).length ⊕ {b // b ∈ callers c}, c.Realized (p.finite j ω) (p.scale j) m ∧
        ∃ g < f j, (match o with
          | .inl _ => g = 0
          | .inr (.inl k) => (mosaicRequests c.key.requests)[k].address = r.address ∧
              ((mosaicRequests c.key.requests)[k].isSweep = true ∨ (mosaicRequests c.key.requests)[k].isJump = true) ∧
              g = (X p ω c m j k (mosaicRequests c.key.requests)[k]).last
          | .inr (.inr b) => b.1.dropLast = r.address ∧ ∃ l, childStep (p.finite j ω) b.1 = some l ∧ g = l + 1) ∧
        ∀ l, g ≤ l → l < f j → ∀ e, (mosaicTrace (p.finite j ω) r.address)[l]? = some e → S03.diskVolume e.child.filling.2 = 0 := by
      refine h4.mono ?_
      rintro j ⟨q1, g, q2, q3 | ⟨k, r', q3, q4, q5, q6⟩ | ⟨l, q3, q4⟩, q7⟩
      · exact ⟨.inl (), q1, g, q2, q3, q7⟩
      · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 q3
        exact ⟨.inr (.inl ⟨k, hk⟩), q1, g, q2, ⟨q4, q5, q6⟩, q7⟩
      · obtain ⟨b, h6, h7⟩ := mem_entered' q3
        exact ⟨.inr (.inr b), q1, g, q2, ⟨h6, l, h7, q4⟩, q7⟩
    obtain ⟨o, h5⟩ := pigeon h5
    rcases o with u | ⟨k, hk⟩ | b
    · refine no_idle g hG hv hf (f := fun _ => 0) (s := 0) (.inl ⟨G_zero _, fun j => by simp⟩) hs hlife (h5.mono ?_)
      rintro j ⟨-, _, q2, rfl, q3⟩
      exact ⟨q2, q3⟩
    · obtain ⟨j, -, -, -, ⟨h6, h7, -⟩, -⟩ := h5.exists
      have hk' : (mosaicRequests c.key.requests)[k]? = some (mosaicRequests c.key.requests)[k] := List.getElem?_eq_getElem hk
      obtain ⟨f', s', h8, h9⟩ := last_end (c := c) g hG hQ hq hv hf hk' h6 h7
        (h5.mono fun j hj => (P865.adm_of hj.1.1).valid k _ hk')
      refine no_idle g hG hv hf h8 hs hlife ((h5.and_eventually h9).mono ?_)
      rintro j ⟨⟨-, g', q2, ⟨-, -, q4⟩, q3⟩, q5⟩
      obtain rfl : g' = f' j := q4.trans q5
      exact ⟨q2, q3⟩
    · obtain ⟨j, -, -, -, ⟨h6, -⟩, -⟩ := h5.exists
      obtain ⟨I, θ, h0, h7, h8⟩ := child b h6 (h5.mono fun j ⟨_, _, _, ⟨_, l, h, _⟩, _⟩ => by rw [h]; rfl)
      refine no_idle g hG hv hf (f := fun j => I j + 1) (.inr ⟨h0, I, 1, le_rfl, h7, .of_forall fun j => rfl⟩) hs hlife
        ((h5.and_eventually h8).mono ?_)
      rintro j ⟨⟨-, g', q2, ⟨-, l, q4, q6⟩, q3⟩, q5⟩
      obtain rfl : g' = I j + 1 := by rw [q6, Option.some.inj (q4.symm.trans q5)]
      exact ⟨q2, q3⟩

end CriticalFK.P1755
#print axioms CriticalFK.P1755.noGap_ev
