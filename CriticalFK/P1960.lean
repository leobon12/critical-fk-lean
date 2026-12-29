import CriticalFK.P1960Read

/-! P1960: the matching of children and designated jumps is locally constant in the scales. The repaired text of
`jumpBig` (jump requests only) is `Jump`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1960
open I01 P1402 P1923

/-- Repaired text of `P1923.jumpBig`: jump requests only. -/
def Jump (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (j : ℕ) (κ : ℚ) : Prop :=
  ∃ r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧
    (P1752.pieceOf c x P m j r).first ∈ mosaicJumpIndices x r.address (palmBlue x) κ (isUp r)

/-- `P1923.Gap5` with the repaired text. -/
def Gap5' : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P P' : ℝ, 1 < P → 1 < P' → ∀ m x m' x', H22.Whole c P m x → Apart c P m x →
  H22.Whole c P' m' x' → Apart c P' m' x' →
  (∀ i, ∀ κ ∈ cutoffs c, ∀ up, sweepBig c P m x i κ up = sweepBig c P' m' x' i κ up) →
  (∀ j, ∀ κ ∈ cutoffs c, (Jump c P m x j κ ↔ Jump c P' m' x' j κ)) →
  ∀ J, Cuts c P m x J → Cuts c P' m' x' J

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem jump_iff (H : H22.Whole c P m x) (j : ℕ) (κ : ℚ) :
    Jump c P m x j κ ↔ ∃ r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ sweepBig c P m x j κ (isUp r) = 1 := by
  refine exists_congr fun r => and_congr_right fun hj => and_congr_right fun hr => ?_
  obtain ⟨e, he, -, h2, -⟩ := jump_get H.1 hj hr
  rw [mem_big h2, jump_count H hj hr he]
  split_ifs with h <;> simp [h]

theorem cutoffs_finite (c : FiniteChartCode) : (cutoffs c).Finite := by
  refine ((P1302.callers c).toFinset.finite_toSet.image fun b => ((childName b).map fun q => q.2.1).getD 0).subset ?_
  rintro κ ⟨-, b, hb, f, r, h⟩
  exact ⟨b, by simpa using hb, by simp [h]⟩

/-- What the scales s predict for the numbers of large steps. -/
def expect (c : FiniteChartCode) (N : ChartScales → ℕ → ℚ → Bool → ℕ) (s : ChartScales) (i : ℕ) (κ : ℚ) (up : Bool) : ℕ :=
  match (P1752.reqs c)[i]? with
  | some r => if r.isSweep = true then N s (sweepRank (P1752.reqs c) i) κ up else
      if r.isJump = true ∧ up = isUp r ∧ 0 < lin c (cutForm c i κ) s then 1 else 0
  | none => 0

/-- J matches some chart which has the numbers M. -/
def Fits (c : FiniteChartCode) (M : ℕ → ℚ → Bool → ℕ) (J : S12.Address → ℕ) : Prop :=
  ∃ (P : ℝ) (m : MosaicMarks) (x : PalmSample), 1 < P ∧ H22.Whole c P m x ∧ Apart c P m x ∧
    (∀ i, ∀ κ ∈ cutoffs c, ∀ up, sweepBig c P m x i κ up = M i κ up) ∧ Cuts c P m x J

/-- J at the callers which are not roots, 0 elsewhere. -/
def trim (c : FiniteChartCode) (J : S12.Address → ℕ) (b : S12.Address) : ℕ :=
  if b ∈ P1302.callers c ∧ b ≠ [] ∧ b ≠ [0] ∧ J b < (P1752.reqs c).length then J b else 0

theorem trim_cuts {J : S12.Address → ℕ} (h : Cuts c P m x J) : Cuts c P m x (trim c J) := by
  intro b hb h1 h2
  obtain ⟨r, hr, h3⟩ := h b hb h1 h2
  have : trim c J b = J b := ite_eq_left ⟨hb, h1, h2, (List.getElem?_eq_some_iff.1 hr).1⟩
  rw [this]
  exact ⟨r, hr, h3⟩

theorem trim_finite (c : FiniteChartCode) : (range (trim c)).Finite := by
  let g : ((P1302.callers c).toFinset → Fin ((P1752.reqs c).length + 1)) → S12.Address → ℕ := fun f b =>
    if h : b ∈ (P1302.callers c).toFinset then (f ⟨b, h⟩ : ℕ) else 0
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨J, rfl⟩
  have hl : ∀ b, trim c J b < (P1752.reqs c).length + 1 := fun b => by unfold trim; split_ifs with h <;> omega
  refine ⟨fun b => ⟨trim c J b, hl _⟩, funext fun b => ?_⟩
  simp only [g]
  split_ifs with h
  · rfl
  · exact (ite_eq_right fun h' => h (by simpa using h'.1)).symm

/-- The matching which belongs to the numbers M. -/
def pick (c : FiniteChartCode) (M : ℕ → ℚ → Bool → ℕ) : S12.Address → ℕ :=
  if h : ∃ J, Fits c M J then trim c h.choose else trim c 0

theorem pick_congr {M M' : ℕ → ℚ → Bool → ℕ} (h : ∀ i, ∀ κ ∈ cutoffs c, ∀ up, M i κ up = M' i κ up) : pick c M = pick c M' := by
  have : Fits c M = Fits c M' := by
    funext J
    refine propext (exists_congr fun P => exists_congr fun m => exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun i => forall_congr' fun κ => forall_congr' fun hκ =>
        forall_congr' fun up => ?_)
    rw [h i κ hκ up]
  unfold pick
  rw [this]

/-- **One matching for all charts with these numbers.** -/
theorem pick_cuts (h4 : P1923.Gap4) (h5 : Gap5') (hc : c.Separable) (hP : 1 < P) (H : H22.Whole c P m x) (hA : Apart c P m x)
    {M : ℕ → ℚ → Bool → ℕ} (hM : ∀ i, ∀ κ ∈ cutoffs c, ∀ up, sweepBig c P m x i κ up = M i κ up) : Cuts c P m x (pick c M) := by
  obtain ⟨J, hJ⟩ := h4 c hc P hP m x H
  have h : ∃ J, Fits c M J := ⟨J, P, m, x, hP, H, hA, hM, hJ⟩
  obtain ⟨P₀, m₀, x₀, g1, g2, g3, g4, g5⟩ := h.choose_spec
  rw [pick, dite_eq_left h]
  have he : ∀ i, ∀ κ ∈ cutoffs c, ∀ up, sweepBig c P₀ m₀ x₀ i κ up = sweepBig c P m x i κ up := fun i κ hκ up =>
    (g4 i κ hκ up).trans (hM i κ hκ up).symm
  refine trim_cuts (h5 c hc P₀ P g1 hP m₀ x₀ m x g2 g3 H hA he (fun j κ hκ => ?_) _ g5)
  rw [jump_iff g2, jump_iff H]
  simp only [he j κ hκ]

/-- Two bridges at one step have equal coordinates. -/
theorem apart_of (H : H22.Whole c P m x) (h : ∀ i j a ε ε', (P1752.reqs c)[i]? = some (.bridge a ε) → (P1752.reqs c)[j]? = some (.bridge a ε') →
    i ≠ j → lin c (keyForm c (.bridge i) - keyForm c (.bridge j)) (keyScales c P (rawChartKey c x P m)) ≠ 0) : Apart c P m x := by
  intro i j a ε ε' hi hj hij he
  refine h i j a ε ε' hi hj hij ?_
  obtain ⟨e, h1, -, h2, -⟩ := jump_get H.1 hi rfl
  obtain ⟨e', h1', -, h2', -⟩ := jump_get H.1 hj rfl
  have : e = e' := by
    simp only [MosaicRequest.address] at h2 h2'
    rw [he, h2'] at h2
    exact (Option.some.inj h2).symm
  subst this
  have a1 := size_key H hi rfl h1
  have a2 := size_key H hj rfl h1'
  simp only [sizeForm, hi, hj] at a1 a2
  rw [lin_sub, a1, a2, sub_self]

/-- The forms which must not vanish. -/
def forms (c : FiniteChartCode) : Set (Fin c.firsts → ℝ) :=
  {centralForm c} ∪ ((fun q : ℕ × ℚ => cutForm c q.1 q.2) '' ({j | ∃ r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true} ×ˢ cutoffs c) ∪
    (fun q : ℕ × ℕ => keyForm c (.bridge q.1) - keyForm c (.bridge q.2)) ''
      {q | q.1 ≠ q.2 ∧ (∃ a ε, (P1752.reqs c)[q.1]? = some (.bridge a ε)) ∧ ∃ a ε, (P1752.reqs c)[q.2]? = some (.bridge a ε)})

theorem forms_finite (c : FiniteChartCode) : (forms c).Finite := by
  have h : ∀ {j : ℕ} {r}, (P1752.reqs c)[j]? = some r → j ∈ Set.Iio (P1752.reqs c).length := fun h => (List.getElem?_eq_some_iff.1 h).1
  refine (Set.finite_singleton _).union (Set.Finite.union (Set.Finite.image _ (Set.Finite.prod ?_ (cutoffs_finite c))) (Set.Finite.image _ ?_))
  · exact (Set.finite_Iio _).subset fun j ⟨r, hr, _⟩ => h hr
  · exact ((Set.finite_Iio _).prod (Set.finite_Iio _)).subset fun q ⟨_, ⟨_, _, h1⟩, _, _, h2⟩ => ⟨h h1, h h2⟩

theorem forms_ne (hc : c.Separable) : ∀ w ∈ forms c, w ≠ 0 := by
  rintro w (rfl | ⟨⟨j, κ⟩, ⟨⟨r, hj, hr⟩, -⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hij, ⟨a, ε, hi⟩, -⟩, rfl⟩)
  · obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
    exact central_ne hx
  · exact cut_ne hj hr κ
  · exact bridges_ne hi hij

/-- Near s a form keeps its sign and half of its size. -/
def near (c : FiniteChartCode) (s : ChartScales) (w : Fin c.firsts → ℝ) : Set ChartScales := {s' | |lin c w s| / 2 < SignType.sign (lin c w s) * lin c w s'}

theorem near_open (s) (w : Fin c.firsts → ℝ) : IsOpen (near c s w) :=
  isOpen_lt continuous_const (continuous_const.mul (lin_continuous c w))
theorem near_self {s} {w : Fin c.firsts → ℝ} (h : lin c w s ≠ 0) : s ∈ near c s w := by
  have := abs_pos.2 h
  simp only [near, mem_ofPred_eq, sign_mul_self]
  linarith
theorem near_read {s s'} {w : Fin c.firsts → ℝ} (h : s' ∈ near c s w) :
    |lin c w s| / 2 < |lin c w s'| ∧ (0 < lin c w s' ↔ 0 < lin c w s) := by
  have h' : |lin c w s| / 2 < SignType.sign (lin c w s) * lin c w s' := h
  rcases lt_trichotomy (lin c w s) 0 with h0 | h0 | h0
  · rw [sign_neg h0, abs_of_neg h0] at h'
    simp at h'
    rw [abs_of_neg h0, abs_of_neg (by linarith : lin c w s' < 0)]
    exact ⟨h', by constructor <;> intro <;> linarith⟩
  · rw [h0] at h'; simp at h'
  · rw [sign_pos h0, abs_of_pos h0] at h'
    simp at h'
    rw [abs_of_pos h0, abs_of_pos (by linarith : 0 < lin c w s')]
    exact ⟨h', by constructor <;> intro <;> linarith⟩

theorem power_small {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, P j ^ (3/4 : ℝ) < P j * δ := by
  have h1 : Tendsto (fun j => P j ^ (1/4 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hP
  filter_upwards [h1.eventually_gt_atTop (1/δ), hP.eventually_gt_atTop 0] with j h2 h3
  have h4 : P j = P j ^ (3/4 : ℝ) * P j ^ (1/4 : ℝ) := by rw [← Real.rpow_add h3]; norm_num
  have h5 : 0 < P j ^ (3/4 : ℝ) := Real.rpow_pos_of_pos h3 _
  have h6 : 1 < P j ^ (1/4 : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at h2
  calc P j ^ (3/4 : ℝ) = P j ^ (3/4 : ℝ) * 1 := (mul_one _).symm
    _ < P j ^ (3/4 : ℝ) * (P j ^ (1/4 : ℝ) * δ) := by gcongr
    _ = P j * δ := by rw [← mul_assoc, ← h4]

/-- **The matching is locally constant.** -/
theorem matching_of (h3 : P1923.Gap3) (h4 : P1923.Gap4) (h5 : Gap5') : Matching := by
  intro c hc bound P hP ht
  obtain ⟨N, hN⟩ := h3 c hc bound P hP ht
  have hK := cutoffs_finite c
  refine ⟨fun s => if 0 < lin c (centralForm c) s then pick c (expect c N s) else trim c 0, (forms_finite c).toFinset, ?_, ?_, ?_, ?_⟩
  · refine (trim_finite c).subset ?_
    rintro _ ⟨s, rfl⟩
    simp only [pick]
    split_ifs <;> exact ⟨_, rfl⟩
  · exact fun w hw => forms_ne hc w ((forms_finite c).mem_toFinset.1 hw)
  · exact (forms_finite c).mem_toFinset.2 (.inl rfl)
  intro s hs hW
  have hW' : ∀ w ∈ forms c, lin c w s ≠ 0 := fun w hw => hW w ((forms_finite c).mem_toFinset.2 hw)
  -- the signs near s
  set V₀ : Set ChartScales := ⋂ w ∈ forms c, near c s w with hV₀
  have o1 : IsOpen V₀ := (forms_finite c).isOpen_biInter fun w _ => near_open s w
  have o2 : s ∈ V₀ := mem_iInter₂.2 fun w hw => near_self (hW' w hw)
  have cutm : ∀ {j r κ}, (P1752.reqs c)[j]? = some r → r.isJump = true → κ ∈ cutoffs c → cutForm c j κ ∈ forms c :=
    fun {j r κ} hj hr hκ => .inr (.inl ⟨(j, κ), ⟨⟨r, hj, hr⟩, hκ⟩, rfl⟩)
  have hsw : ∀ {i r}, (P1752.reqs c)[i]? = some r → r.isSweep = true → sweepRank (P1752.reqs c) i < c.key.schema.sweeps := fun hi hr =>
    (List.getElem?_eq_some_iff.1 (P865.filter_get MosaicRequest.isSweep _ hi hr)).1
  beta_reduce
  by_cases h0 : 0 < lin c (centralForm c) s
  swap
  · -- no key is near s
    have near0 : ∀ s' ∈ V₀, ¬ 0 < lin c (centralForm c) s' := fun s' h => mt (near_read (mem_iInter₂.1 h _ (.inl rfl))).2.1 h0
    refine ⟨?_, V₀, o1, o2, .of_forall fun j k _ hk m x H hkey => ?_⟩
    · filter_upwards [o1.mem_nhds o2] with s' h
      rw [ite_eq_right (near0 s' h), ite_eq_right h0]
    · subst hkey
      refine absurd ?_ (near0 _ hk)
      rw [lin_central H.1]
      have := blue_pos H.1
      have := hP j
      positivity
  · rw [ite_eq_left h0]
    have hT : (Set.Iio c.key.schema.sweeps ×ˢ (cutoffs c ×ˢ (univ : Set Bool))).Finite := (Set.finite_Iio _).prod (hK.prod Set.finite_univ)
    set T := Set.Iio c.key.schema.sweeps ×ˢ (cutoffs c ×ˢ (univ : Set Bool))
    have hG : ∀ q : ℕ × ℚ × Bool, ∃ V, IsOpen V ∧ s ∈ V ∧ (q ∈ T → ∀ᶠ j in atTop, ∀ k, keyScales c (P j) k ∈ V → ∀ θ : ℝ,
        |θ - q.2.1 * (P j * lin c (centralForm c) (keyScales c (P j) k))| ≤ 3 * P j ^ (3/4 : ℝ) →
          bigMoves (keyWord c k q.1) q.2.2 θ = N s q.1 q.2.1 q.2.2) := by
      intro q
      by_cases hq : q ∈ T
      · obtain ⟨V, a1, a2, a3⟩ := (hN s hs h0 q.1 hq.1 q.2.1 hq.2.1 q.2.2).2 3
        exact ⟨V, a1, a2, fun _ => a3⟩
      · exact ⟨univ, isOpen_univ, trivial, fun h => absurd h hq⟩
    choose V hVo hVs hV using hG
    refine ⟨?_, V₀ ∩ ⋂ q ∈ T, V q, o1.inter (hT.isOpen_biInter fun q _ => hVo q), ⟨o2, mem_iInter₂.2 fun q _ => hVs q⟩, ?_⟩
    · have e1 : ∀ᶠ s' in 𝓝 s, ∀ q ∈ T, N s' q.1 q.2.1 q.2.2 = N s q.1 q.2.1 q.2.2 :=
        (Filter.eventually_all_finite hT).2 fun q hq => (hN s hs h0 q.1 hq.1 q.2.1 hq.2.1 q.2.2).1
      filter_upwards [o1.mem_nhds o2, e1] with s' h1 h2
      have sg : ∀ w ∈ forms c, (0 < lin c w s' ↔ 0 < lin c w s) := fun w hw => (near_read (mem_iInter₂.1 h1 w hw)).2
      rw [ite_eq_left ((sg _ (.inl rfl)).2 h0)]
      refine pick_congr fun i κ hκ up => ?_
      unfold expect
      rcases hi : (P1752.reqs c)[i]? with _ | r
      · rfl
      · dsimp only
        by_cases hr : r.isSweep = true
        · rw [ite_eq_left hr, ite_eq_left hr]
          exact h2 (_, κ, up) ⟨hsw hi hr, hκ, trivial⟩
        · rw [ite_eq_right hr, ite_eq_right hr]
          refine if_congr (and_congr_right fun hj => and_congr_right fun _ => sg _ (cutm hi hj hκ)) rfl rfl
    · have e1 : ∀ᶠ j in atTop, ∀ q ∈ T, ∀ k, keyScales c (P j) k ∈ V q → ∀ θ : ℝ,
          |θ - q.2.1 * (P j * lin c (centralForm c) (keyScales c (P j) k))| ≤ 3 * P j ^ (3/4 : ℝ) →
            bigMoves (keyWord c k q.1) q.2.2 θ = N s q.1 q.2.1 q.2.2 :=
        (Filter.eventually_all_finite hT).2 fun q hq => hV q hq
      have e2 : ∀ᶠ j in atTop, ∀ w ∈ forms c, P j ^ (3/4 : ℝ) < P j * (|lin c w s| / 2) :=
        (Filter.eventually_all_finite (forms_finite c)).2 fun w hw => power_small ht (half_pos (abs_pos.2 (hW' w hw)))
      filter_upwards [e1, e2] with j h1 h2 k _ hk m x H hkey
      subst hkey
      have hP1 := hP j
      have hP0 : 0 < P j := by linarith
      have hr1 : ∀ w ∈ forms c, _ := fun w hw => near_read (mem_iInter₂.1 hk.1 w hw)
      have hA : Apart c (P j) m x := apart_of H fun i i' a ε ε' hi hi' hii => by
        have := (hr1 _ (.inr (.inr ⟨(i, i'), ⟨hii, ⟨a, ε, hi⟩, a, ε', hi'⟩, rfl⟩))).1
        intro h
        rw [h, abs_zero] at this
        linarith [abs_nonneg (lin c (keyForm c (.bridge i) - keyForm c (.bridge i')) s)]
      refine ⟨hA, pick_cuts h4 h5 hc hP1 H hA fun i κ hκ up => ?_⟩
      unfold expect
      rcases hi : (P1752.reqs c)[i]? with _ | r
      · exact sweepBig_none hi κ up
      · dsimp only
        by_cases hr : r.isSweep = true
        · rw [ite_eq_left hr]
          obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> first | exact ⟨_, _, _, rfl⟩ | cases hr
          have hq : (sweepRank (P1752.reqs c) i, κ, up) ∈ T := ⟨hsw hi hr, hκ, trivial⟩
          have h3 := h1 _ hq _ (mem_iInter₂.1 hk.2 _ hq)
          have hb : P j * lin c (centralForm c) (keyScales c (P j) (rawChartKey c x (P j) m)) = palmBlue x := by
            rw [lin_central H.1]; field_simp
          have h1P : 1 ≤ P j ^ (3/4 : ℝ) := Real.one_le_rpow hP1.le (by norm_num)
          simp only [hb] at h3
          obtain ⟨b1, b2⟩ := sweep_between H hi hκ.1 up
          rw [h3 _ (by rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]; linarith)] at b1
          rw [h3 _ (by rw [abs_le]; constructor <;> linarith)] at b2
          exact le_antisymm b2 b1
        · rw [ite_eq_right hr]
          by_cases hj : r.isJump = true
          · obtain ⟨e, he, -⟩ := jump_get H.1 hi hj
            have hf := cutm hi hj hκ
            have h3 := hr1 _ hf
            rw [jump_count H hi hj he]
            refine if_congr ?_ rfl rfl
            rw [big_sign hP1 H hi hj he ((h2 _ hf).trans (by gcongr; exact h3.1)) up, h3.2]
            exact (and_iff_right hj).symm
          · rw [other_big hi (by simpa using hr) (by simpa using hj), ite_eq_right fun h => hj h.1]

/-- **`P1923.Gap6` with the repaired text of `jumpBig`.** -/
def Gap6' : Prop := P1923.Gap3 → P1923.Gap4 → Gap5' → Matching

theorem Gap6'_of : Gap6' := matching_of

/-- The repaired Gap5 is the stronger one. -/
theorem gap5_of (h : Gap5') : P1923.Gap5 := by
  intro c hc P P' hP hP' m x m' x' H A H' A' h1 _
  refine h c hc P P' hP hP' m x m' x' H A H' A' h1 fun j κ hκ => ?_
  rw [jump_iff H, jump_iff H']
  simp only [h1 j κ hκ]

/-- With the repaired Gap5 the assembly needs nothing else. -/
theorem Gap6_from (h : Gap5') : CriticalFK.P1923.Gap6 := fun h3 h4 _ => matching_of h3 h4 h

end CriticalFK.P1960
