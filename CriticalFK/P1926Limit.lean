import CriticalFK.P1926Own
import CriticalFK.P1755Link
import CriticalFK.H22Defs

/-! P1926: at one sample whose nodes converge to good nodes, a realized chart is `Closed` and `Tight` from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1926
open I01 S08 P1153 P1374 P1160 P1302 P1597
open P1755 (pigeon X same_limit dense_of jump_first)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- The step at a jump of the limit cuts off a disk with a triangle. -/
theorem volume_at (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {I : ℕ → ℕ} {θ : ℝ≥0} (h0 : G (path v) θ ≠ 0) (hI : At p ω a v I θ) :
    ∀ᶠ j in atTop, ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ S03.diskVolume e.child.filling.2 ≠ 0 := by
  obtain ⟨I', n, hI', hk⟩ := jump_kid g hv (top_of ((node_good hG hv).last θ h0).le) h0
  have h3 := (area_tendsto g hG (P873.child a n)).eventually (lt_mem_nhds (hG (P873.child a n)).area_pos)
  filter_upwards [hI.same g hv hI', hk, h3] with j q0 ⟨e, d, q3, _, q4⟩ q5
  refine ⟨e, q0 ▸ q3, fun h0 => ?_⟩
  have e1 : P594.diskSize (P873.child a n) (p.finite j ω) = S03.diskVolume e.child.filling.2 := by
    unfold P594.diskSize
    rw [q4]
    change S03.diskVolume (detachedCaller _ d e).disk.filling.2 = _
    rw [P505.detachedCaller_disk]
  rw [e1, h0] at q5
  simp at q5

/-- The caller of a valid piece exists. -/
theorem caller_valid {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i r} (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    ∃ d, mosaicCaller x r.address = some d := by
  by_cases hr : P873.IsCentral r
  · obtain ⟨t, u, rfl⟩ := hr
    exact P1311.state_caller (i := 0) hv.2.1
  · exact P865.caller_of hv hr

/-- A caller which the chart uses follows a node of the limit. -/
theorem follow_caller (g : Base p ω) {n : S12.Address} (hn : n ∈ callers c) (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ a v, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a := by
  obtain ⟨r, hr, hu⟩ := mem_callers.1 hn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  refine follow g n (P1513.persist g n (h.mono fun j hj => ?_))
  obtain ⟨d, hd⟩ := caller_valid ((P865.adm_of hj.1).valid i r hi)
  obtain ⟨d', hd', -⟩ := P865.under_some hu hd
  exact ⟨d', hd'⟩

/-- **Designated jumps are entered.** -/
theorem entered_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m →
      ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m, q.request.isJump = true →
        q.first ∈ entered c (p.finite j ω) q.request.address := by
  have key : ∀ᶠ j in atTop, ∀ k : Fin (mosaicRequests c.key.requests).length, (mosaicRequests c.key.requests)[k].isJump = true →
      c.Realized (p.finite j ω) (p.scale j) m →
        (X p ω c m j k (mosaicRequests c.key.requests)[k]).first ∈ entered c (p.finite j ω) (mosaicRequests c.key.requests)[k].address := by
    refine eventually_all.2 fun ⟨k, hk⟩ => ?_
    have hr : (mosaicRequests c.key.requests)[k]? = some (mosaicRequests c.key.requests)[k] := List.getElem?_eq_getElem hk
    change ∀ᶠ j in atTop, (mosaicRequests c.key.requests)[k].isJump = true → c.Realized (p.finite j ω) (p.scale j) m →
        (X p ω c m j k (mosaicRequests c.key.requests)[k]).first ∈ entered c (p.finite j ω) (mosaicRequests c.key.requests)[k].address
    generalize (mosaicRequests c.key.requests)[k] = r at hr
    by_cases hj : r.isJump = true
    swap
    · exact .of_forall fun j h => absurd h hj
    by_cases h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m
    swap
    · exact (not_frequently.1 h).mono fun j h1 _ h2 => absurd h2 h1
    have hq : Positive (mosaicRequests c.key.requests) := by
      obtain ⟨j, hj⟩ := h.exists
      exact P1404.positive_of hj.1.2.1
    obtain ⟨a, v, hv, hf⟩ := follow_caller g (mem_callers.2 ⟨r, List.mem_of_getElem? hr, .refl⟩) h
    obtain ⟨I, τ, -, h2, h3, h4⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq (h.mono fun j hj' => by
      rw [(jump_first hr hj ((P865.adm_of hj'.1).valid k r hr)).1]; rfl))
    filter_upwards [h4, volume_at g hG hv h2 h3, hf, P1404.live_ev g (dense_of hG) hQ c] with j q1 ⟨e, q2, q3⟩ q4 q5 _ q6
    have A := P865.adm_of q6.1
    have q7 := (jump_first hr hj (A.valid k r hr)).1
    have q8 : (X p ω c m j k r).first = I j := Option.some.inj (q7.symm.trans q1)
    refine jump_entered A (lively_of (q5 q6)) hr hj (e := e) ?_ q3
    rw [trace_same q4]
    exact (congrArg _ q8).trans q2
  filter_upwards [key] with j h1 h2 q h3 h4
  obtain ⟨i, h7, h8⟩ := piece_read h3
  obtain ⟨hi, h9⟩ := List.getElem?_eq_some_iff.1 h7
  have h10 : (mosaicRequests c.key.requests)[(⟨i, hi⟩ : Fin _)] = q.request := h9
  have h11 := h1 ⟨i, hi⟩ (by rw [h10]; exact h4) h2
  rw [h10] at h11
  rw [show q.first = (X p ω c m j i q.request).first from congrArg MosaicPiece.first h8]
  exact h11

/-- The last step of a sweep has a limit in front of the end of the life. -/
theorem sweep_last (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m)
    (hq : Positive (mosaicRequests c.key.requests)) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {k : ℕ} {t u : MosaicTime} (hk : (mosaicRequests c.key.requests)[k]? = some (.sweep n t u))
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ (f : ℕ → ℕ) (s : ℝ≥0), (s : ℝ) < (life v).toReal ∧ Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s) ∧
      ∀ᶠ j in atTop, (X p ω c m j k (.sweep n t u)).last = f j := by
  have hval : ∃ᶠ j in atTop, (X p ω c m j k (.sweep n t u)).Valid (p.scale j) (mosaicRequests c.key.requests) m :=
    h.mono fun j hj => (P865.adm_of hj.1).valid k _ hk
  obtain ⟨f, s, h1, h2, h3⟩ := P1160.end_of g hG hv hf hq hQ (t := u) (P1513.time_persist g hv hf hq (hval.mono fun j hj => hj.2.2.2.2.1))
  refine ⟨f, s, lt_of_le_of_ne ?_ h2, h1.tendsto g hv, h3⟩
  refine le_of_tendsto_of_tendsto_of_frequently (h1.tendsto g hv) (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1 ?_
  refine (hval.and_eventually (h3.and (hf.and ((T_atTop g.scale).eventually_gt_atTop 0)))).mono ?_
  rintro j ⟨q1, q2, q3, q4⟩
  have h5 := state_length (x := p.finite j ω) (n := n)
    (l := requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n u) q1.2.2.1
  rw [q2, trace_same q3] at h5
  exact (div_le_div_iff_of_pos_right q4).2 (by exact_mod_cast h5)

/-- **Every caller which the chart uses has a terminal**, if the chart is realized infinitely often. -/
theorem terminal_of (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m)
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) {n : S12.Address} (hn : n ∈ callers c) :
    ∃ t, MosaicRequest.terminal n t ∈ mosaicRequests c.key.requests := by
  by_contra hno
  have hq : Positive (mosaicRequests c.key.requests) := by
    obtain ⟨j, hj⟩ := h.exists
    exact P1404.positive_of hj.1.2.1
  obtain ⟨a, v, hv, hf⟩ := follow_caller g hn h
  have hlife : 0 < (life v).toReal := ENNReal.toReal_pos (node_good hG hv).life_pos.ne' (node_good hG hv).life_top
  -- the sweeps
  have h1 : ∀ k : Fin (mosaicRequests c.key.requests).length, ∃ (f : ℕ → ℕ) (s : ℝ≥0), (s : ℝ) < (life v).toReal ∧
      Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s) ∧ ∀ᶠ j in atTop, (mosaicRequests c.key.requests)[k].isSweep = true →
        (mosaicRequests c.key.requests)[k].address = n → (X p ω c m j k (mosaicRequests c.key.requests)[k]).last = f j := by
    rintro ⟨k, hk⟩
    have hr : (mosaicRequests c.key.requests)[k]? = some (mosaicRequests c.key.requests)[k] := List.getElem?_eq_getElem hk
    change ∃ (f : ℕ → ℕ) (s : ℝ≥0), (s : ℝ) < (life v).toReal ∧
      Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s) ∧ ∀ᶠ j in atTop, (mosaicRequests c.key.requests)[k].isSweep = true →
        (mosaicRequests c.key.requests)[k].address = n → (X p ω c m j k (mosaicRequests c.key.requests)[k]).last = f j
    generalize (mosaicRequests c.key.requests)[k] = r at hr
    by_cases h2 : r.isSweep = true ∧ r.address = n
    · obtain ⟨h2, h3⟩ := h2
      cases r with
      | sweep b t u =>
        obtain rfl : b = n := h3
        obtain ⟨f, s, q1, q2, q3⟩ := sweep_last g hG hQ hq hv hf hr h
        exact ⟨f, s, q1, q2, q3.mono fun j hj _ _ => hj⟩
      | _ => cases h2
    · exact ⟨fun _ => 0, 0, hlife, by simp, .of_forall fun j q1 q2 => absurd ⟨q1, q2⟩ h2⟩
  -- the entered steps
  have h2 : ∀ b : {b // b ∈ callers c}, ∃ (f : ℕ → ℕ) (s : ℝ≥0), (s : ℝ) < (life v).toReal ∧
      Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 s) ∧ ∀ᶠ j in atTop, b.1.dropLast = n → ∀ l,
        childStep (p.finite j ω) b.1 = some l → l = f j := by
    intro b
    by_cases h3 : b.1.dropLast = n ∧ ∃ᶠ j in atTop, (childStep (p.finite j ω) b.1).isSome
    · obtain ⟨I, θ, q1, q2, q3⟩ := P1755.child_at g hv hf h3.1 h3.2
      exact ⟨I, θ, (node_good hG hv).last θ q1, at_tendsto g hv q2, q3.mono fun j hj _ l hl => Option.some.inj (hl.symm.trans hj)⟩
    · refine ⟨fun _ => 0, 0, hlife, by simp, ?_⟩
      by_cases h4 : b.1.dropLast = n
      · refine (not_frequently.1 fun h5 => h3 ⟨h4, h5⟩).mono fun j hj _ l hl => absurd ?_ hj
        rw [hl]; rfl
      · exact .of_forall fun j h5 => absurd h5 h4
  choose f₁ s₁ a1 a2 a3 using h1
  choose f₂ s₂ b1 b2 b3 using h2
  set τ : ℝ≥0 := (Finset.univ.sup s₁) ⊔ (Finset.univ.sup s₂) with hτ
  have hL : ((life v).toReal.toNNReal : ℝ) = (life v).toReal := Real.coe_toNNReal _ hlife.le
  have hpos : (⊥ : ℝ≥0) < (life v).toReal.toNNReal := Real.toNNReal_pos.2 hlife
  have hlt : τ < (life v).toReal.toNNReal := by
    refine max_lt ((Finset.sup_lt_iff hpos).2 fun k _ => ?_) ((Finset.sup_lt_iff hpos).2 fun b _ => ?_)
    · exact NNReal.coe_lt_coe.1 (by rw [hL]; exact a1 k)
    · exact NNReal.coe_lt_coe.1 (by rw [hL]; exact b1 b)
  obtain ⟨σ, ⟨h3, -⟩, h4⟩ := (node_good hG hv).jumps hlt hL.le
  obtain ⟨I, -, h5, -⟩ := jump_kid g hv (top_of ((node_good hG hv).last σ h4).le) h4
  have c1 : ∀ᶠ j in atTop, ∀ k, f₁ k j < I j := eventually_all.2 fun k =>
    lt_ev g tendsto_id (a2 k) (at_tendsto g hv h5) (NNReal.coe_lt_coe.2 (((Finset.le_sup (Finset.mem_univ k)).trans le_sup_left).trans_lt h3))
  have c2 : ∀ᶠ j in atTop, ∀ b, f₂ b j < I j := eventually_all.2 fun b =>
    lt_ev g tendsto_id (b2 b) (at_tendsto g hv h5) (NNReal.coe_lt_coe.2 (((Finset.le_sup (Finset.mem_univ b)).trans le_sup_right).trans_lt h3))
  obtain ⟨j, q1, ⟨e, q2, q3⟩, q4, q5, q6, q7, q8, q9⟩ := (h.and_eventually ((volume_at g hG hv h4 h5).and (hf.and
    ((P1404.live_ev g (dense_of hG) hQ c).and (c1.and (c2.and ((eventually_all.2 a3).and (eventually_all.2 b3)))))))).exists
  rcases owner_child (P865.adm_of q1.1) (lively_of (q5 q1)) hn (e := e) (by rw [trace_same q4]; exact q2) q3 with
    h6 | ⟨i, r, h6, h7, ⟨h8, -, h9⟩ | ⟨⟨u, rfl⟩, -⟩⟩
  · obtain ⟨b, h7, h8⟩ := P1755.mem_entered' h6
    exact absurd (q7 b) (by rw [← q9 b h7 _ h8]; exact lt_irrefl _)
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h6
    have h10 := q8 ⟨i, hi⟩ h8 h7
    exact absurd (q6 ⟨i, hi⟩) (by rw [← h10]; exact lt_asymm h9)
  · exact hno ⟨u, List.mem_of_getElem? h6⟩

/-- **Closed from some size on.** -/
theorem closed_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → P1751.Closed c (p.scale j) m (p.finite j ω) := by
  by_cases h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m
  · filter_upwards [entered_ev g hG hQ c] with j h1 h2
    exact ⟨fun a ha => terminal_of g hG hQ h ha, h1 h2⟩
  · exact (not_frequently.1 h).mono fun j h1 h2 => absurd h2 h1

/-- Two designated jumps do not follow each other. -/
theorem no_twins (g : Base p ω) (hq : Positive (mosaicRequests c.key.requests)) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {i k : ℕ}
    (h : ∃ᶠ j in atTop, ∃ l, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n i = some l ∧
      designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n k = some (l + 1)) : False := by
  obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq (h.mono fun j ⟨l, hl, _⟩ => by rw [hl]; rfl))
  obtain ⟨K, σ, -, h4, h5, h6⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq (h.mono fun j ⟨l, _, hl⟩ => by rw [hl]; rfl))
  have h7 : ∃ᶠ j in atTop, I j + 1 = K j := (h.and_eventually (h3.and h6)).mono fun j ⟨⟨l, q1, q2⟩, q3, q4⟩ => by
    have e1 := Option.some.inj (q1.symm.trans q3)
    have e2 := Option.some.inj (q2.symm.trans q4)
    omega
  have h8 : End p ω a v (fun j => I j + 1) τ := .inr ⟨h1, I, 1, le_rfl, h2, .of_forall fun j => rfl⟩
  obtain rfl : τ = σ := NNReal.coe_injective (same_limit g (h8.tendsto g hv) (at_tendsto g hv h5) h7)
  obtain ⟨j, q1, q2⟩ := (h7.and_eventually (h2.same g hv h5)).exists
  omega

/-- The first step of a caller is no designated jump. -/
theorem not_first (g : Base p ω) (hq : Positive (mosaicRequests c.key.requests)) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {k : ℕ} :
    ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n k ≠ some 0 := by
  by_contra h
  have h : ∃ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n k = some 0 :=
    (not_eventually.1 h).mono fun j hj => not_not.1 hj
  obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq (h.mono fun j hl => by rw [hl]; rfl))
  have h4 : (τ : ℝ) = 0 := same_limit g (at_tendsto g hv h2) (h := fun _ => 0) (by simp)
    ((h.and_eventually h3).mono fun j ⟨q1, q2⟩ => (Option.some.inj (q1.symm.trans q2)).symm)
  obtain rfl : τ = 0 := NNReal.coe_injective h4
  exact h1 (G_zero _)

/-- **Tight from some size on.** -/
theorem tight_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m →
      H22.Tight (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) := by
  by_contra hcon
  have h1 : ∃ᶠ j in atTop, ∃ k : Fin (mosaicRequests c.key.requests).length, c.Realized (p.finite j ω) (p.scale j) m ∧
      (mosaicRequests c.key.requests)[k].isJump = true ∧
      ∀ s t i, (mosaicRequests c.key.requests)[s]? = some (.sweep (mosaicRequests c.key.requests)[k].address t (.beforeJump i)) →
        (X p ω c m j s (.sweep (mosaicRequests c.key.requests)[k].address t (.beforeJump i))).last ≠
          (X p ω c m j k (mosaicRequests c.key.requests)[k]).first := by
    refine (not_eventually.1 hcon).mono fun j hj => ?_
    obtain ⟨h1, h3⟩ := Classical.not_imp.1 hj
    unfold H22.Tight at h3
    push Not at h3
    obtain ⟨q, h4, h5, h6⟩ := h3
    obtain ⟨k, h7, h8⟩ := piece_read h4
    obtain ⟨hk, h9⟩ := List.getElem?_eq_some_iff.1 h7
    have h10 : (mosaicRequests c.key.requests)[(⟨k, hk⟩ : Fin _)] = q.request := h9
    refine ⟨⟨k, hk⟩, h1, by rw [h10]; exact h5, ?_⟩
    rw [h10]
    intro s t i hs he
    refine h6 _ (piece_mem hs) ⟨t, i, P865.request_eq _ _⟩ (he.trans ?_)
    exact (congrArg MosaicPiece.first h8).symm
  obtain ⟨⟨k, hk⟩, h1⟩ := pigeon h1
  have hr : (mosaicRequests c.key.requests)[k]? = some (mosaicRequests c.key.requests)[k] := List.getElem?_eq_getElem hk
  change ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧ (mosaicRequests c.key.requests)[k].isJump = true ∧
      ∀ s t i, (mosaicRequests c.key.requests)[s]? = some (.sweep (mosaicRequests c.key.requests)[k].address t (.beforeJump i)) →
        (X p ω c m j s (.sweep (mosaicRequests c.key.requests)[k].address t (.beforeJump i))).last ≠
          (X p ω c m j k (mosaicRequests c.key.requests)[k]).first at h1
  generalize (mosaicRequests c.key.requests)[k] = r at h1 hr
  obtain ⟨-, -, hj, -⟩ := h1.exists
  have hR : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := h1.mono fun j hj => hj.1
  have hq : Positive (mosaicRequests c.key.requests) := by
    obtain ⟨j, hj⟩ := hR.exists
    exact P1404.positive_of hj.1.2.1
  obtain ⟨a, v, hv, hf⟩ := follow_caller g (mem_callers.2 ⟨r, List.mem_of_getElem? hr, .refl⟩) hR
  -- the piece in front of the jump
  have h2 : ∃ᶠ j in atTop, ∃ s : Fin (mosaicRequests c.key.requests).length, c.Realized (p.finite j ω) (p.scale j) m ∧
      (mosaicRequests c.key.requests)[s].address = r.address ∧
      ((mosaicRequests c.key.requests)[s].isSweep = true ∨ (mosaicRequests c.key.requests)[s].isJump = true) ∧
      0 < (X p ω c m j k r).first ∧ (X p ω c m j s (mosaicRequests c.key.requests)[s]).last = (X p ω c m j k r).first ∧
      ∀ s t i, (mosaicRequests c.key.requests)[s]? = some (.sweep r.address t (.beforeJump i)) →
        (X p ω c m j s (.sweep r.address t (.beforeJump i))).last ≠ (X p ω c m j k r).first := by
    refine (h1.and_eventually ((P1755.noGap_ev g hG hQ c).and (not_first (m := m) (k := k) g hq hv hf))).mono ?_
    rintro j ⟨⟨q1, -, q2⟩, q3, q4⟩
    have q5 := (jump_first hr hj ((P865.adm_of q1.1).valid k r hr)).1
    have q6 : 0 < (X p ω c m j k r).first := Nat.pos_of_ne_zero fun h0 => q4 (q5.trans (congrArg some h0))
    obtain ⟨q, h4, h5, h6, h7⟩ := q3 q1 _ (piece_mem hr) q6
    obtain ⟨s, h8, h9⟩ := piece_read h4
    obtain ⟨hs, h10⟩ := List.getElem?_eq_some_iff.1 h8
    have h11 : (mosaicRequests c.key.requests)[(⟨s, hs⟩ : Fin _)] = q.request := h10
    refine ⟨⟨s, hs⟩, q1, ?_, ?_, q6, ?_, q2⟩
    · rw [h11, h5, P865.request_eq]
    · rw [h11]; exact h6
    · rw [h11]
      exact (congrArg MosaicPiece.last h9).symm.trans h7
  obtain ⟨⟨s, hs⟩, h2⟩ := pigeon h2
  have hr' : (mosaicRequests c.key.requests)[s]? = some (mosaicRequests c.key.requests)[s] := List.getElem?_eq_getElem hs
  change ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧ (mosaicRequests c.key.requests)[s].address = r.address ∧
      ((mosaicRequests c.key.requests)[s].isSweep = true ∨ (mosaicRequests c.key.requests)[s].isJump = true) ∧
      0 < (X p ω c m j k r).first ∧ (X p ω c m j s (mosaicRequests c.key.requests)[s]).last = (X p ω c m j k r).first ∧
      ∀ s t i, (mosaicRequests c.key.requests)[s]? = some (.sweep r.address t (.beforeJump i)) →
        (X p ω c m j s (.sweep r.address t (.beforeJump i))).last ≠ (X p ω c m j k r).first at h2
  generalize (mosaicRequests c.key.requests)[s] = r' at h2 hr'
  obtain ⟨-, -, hra, hs', -⟩ := h2.exists
  have hD : ∀ j, c.Realized (p.finite j ω) (p.scale j) m →
      designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address k = some (X p ω c m j k r).first :=
    fun j hj' => (jump_first hr hj ((P865.adm_of hj'.1).valid k r hr)).1
  by_cases hj' : r'.isJump = true
  · refine no_twins (c := c) (m := m) (i := s) (k := k) g hq hv hf (h2.mono fun j ⟨q1, _, _, _, q2, _⟩ => ?_)
    obtain ⟨q3, q4⟩ := jump_first hr' hj' ((P865.adm_of q1.1).valid s r' hr')
    exact ⟨_, hra ▸ q3, (hD j q1).trans (congrArg some (q2.symm.trans q4))⟩
  · cases r' with
    | sweep b t u =>
      obtain rfl : b = r.address := hra
      have h3 : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧
          ValidTime (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address u ∧ 0 < (X p ω c m j k r).first ∧
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address u = (X p ω c m j k r).first :=
        h2.mono fun j hj => ⟨hj.1, ((P865.adm_of hj.1.1).valid s _ hr').2.2.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1⟩
      obtain ⟨j₀, hj0, hj1, hj2, hj3⟩ := h3.exists
      cases u with
      | mark lo hi k₁ =>
        refine P1755.no_jump_mark (c := c) (m := m) (i := k) g hq hv hf (P1755.time_nonneg hj1.1)
          (hQ lo hi k₁ (by exact_mod_cast hj1.1.2.1) a v hv).1 (h3.mono fun j ⟨q1, _, _, q2⟩ => ⟨_, hD j q1, .inl q2⟩)
      | start => rw [← hj3] at hj2; exact absurd hj2 (lt_irrefl _)
      | stop => exact absurd rfl hj1.2.1
      | beforeJump i =>
        obtain ⟨j, -, -, -, -, q1, q2⟩ := h2.exists
        exact q2 s t i hr' q1
      | afterJump i =>
        refine no_twins (c := c) (m := m) (i := i) (k := k) g hq hv hf (h3.mono fun j ⟨q1, q2, _, q3⟩ => ?_)
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (q2.2.2 i (.inr rfl))
        simp only [requestStep, hl, Option.map_some, Option.getD_some] at q3
        exact ⟨l, hl, (hD j q1).trans (congrArg some q3.symm)⟩
    | _ => simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hs' hj'

end CriticalFK.P1926
#print axioms CriticalFK.P1926.closed_ev
#print axioms CriticalFK.P1926.tight_ev
