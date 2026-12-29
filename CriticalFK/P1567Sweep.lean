import CriticalFK.P1291Entries
import CriticalFK.P1567Law

/-! P1567: every sweep of a mosaic contains many bridge steps which cut off a perimeter of order P. A sweep whose
two ends lie at one jump time would consist of a designated step, which `Separate` excludes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S08 I01 P1153 P1311 P1291

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- Many bridge steps between `l` and `r` cut off perimeter at least `δ`. -/
def ManyNeg (x : PalmSample) (a : S12.Address) (l r N : ℕ) (δ : ℝ) : Prop :=
  ∃ s : Finset ℕ, N ≤ s.card ∧ ∀ i ∈ s, l ≤ i ∧ i < r ∧ ∃ e side k, (requestTrace x a)[i]? = some e ∧
    e.step = .bridge side k ∧ δ ≤ (k : ℝ)

theorem neg_event {x : PalmSample} {a : S12.Address} {P : ℝ} {g : ℝ≥0 → ℝ} {K : ℝ≥0} {ε : ℝ}
    {R : ℕ → ℝ≥0 → Prop} (M : Matched x a P g K ε R) (hP : 0 < P) {η : ℝ} (hη : 0 < η) {i : ℕ} {σ : ℝ≥0} {e}
    (hR : R i σ) (he : (requestTrace x a)[i]? = some e) (h : η + ε ≤ |g σ|) (hg : g σ < 0) :
    ∃ side k, e.step = .bridge side k ∧ η * P ≤ (k : ℝ) := by
  have h1 := M.kind hR he (by linarith)
  rw [decide_eq_false (not_lt.2 hg.le)] at h1
  have h2 := (abs_le.1 (M.size hR he)).1
  cases hs : e.step with
  | face side runs => rw [hs] at h1; cases h1
  | bridge side k =>
    refine ⟨side, k, rfl, ?_⟩
    rw [hs] at h2
    exact (le_div_iff₀ hP).1 (show η ≤ (stepSize (.bridge side k) : ℝ) / P by linarith)

theorem many_neg (g : P1311.Good p ω) (hd : Falling p ω) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) {A B : ℕ → ℕ} {σ τ : ℝ≥0} (hστ : σ < τ)
    (hτ : (τ : ℝ) ≤ (life v).toReal) (hA : Tendsto (fun j => (A j : ℝ) / T p j) atTop (𝓝 σ))
    (hB : Tendsto (fun j => (B j : ℝ) / T p j) atTop (𝓝 τ)) (N : ℕ) :
    ∃ η > 0, ∀ᶠ j in atTop, ManyNeg (p.finite j ω) a (A j) (B j) N (η * p.scale j) := by
  have hinf : {s | s ∈ Ioo σ τ ∧ G (path v) s < 0}.Infinite := by
    intro hfin
    obtain ⟨s, h1, h2⟩ := hd a v hv σ τ hστ hτ
    obtain ⟨s, hs, hmin⟩ := hfin.exists_minimalFor id _ ⟨s, h1, h2⟩
    obtain ⟨w, hw, h3⟩ := hd a v hv σ s hs.1.1
      ((NNReal.coe_le_coe.2 hs.1.2.le).trans hτ)
    exact (not_le_of_gt hw.2) (hmin ⟨⟨hw.1, hw.2.trans hs.1.2⟩, h3⟩ hw.2.le)
  obtain ⟨J, hJ, hcard⟩ := hinf.exists_subset_card_eq N
  obtain ⟨η, hη, h1⟩ := margin J fun s => |G (path v) s| / 4
  obtain ⟨ρ, hρ, h2⟩ := margin J fun s => min ((s : ℝ) - σ) (τ - s) / 2
  refine ⟨η, hη, ?_⟩
  have hT := T_atTop g.scale
  filter_upwards [good_matched g hv (lt_min hη hρ), hA.eventually_lt_const (show (σ : ℝ) < σ + ρ by linarith),
    hB.eventually_const_lt (show (τ : ℝ) - ρ < τ by linarith), g.scale.eventually_gt_atTop 0,
    hT.eventually_gt_atTop 0] with j ⟨R, M⟩ h3 h4 hP hTj
  have big : ∀ s ∈ J, 4 * η < |G (path v) s| := fun s hs => by
    have := h1 s hs (by have := abs_pos.2 (hJ hs).2.ne; positivity)
    linarith
  have hex : ∀ s ∈ J, ∃ i, R i s := fun s hs => M.find s (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have := NNReal.coe_lt_coe.2 (hJ hs).1.2
      linarith) (by have := big s hs; have := min_le_left η ρ; linarith)
  choose! I hI using hex
  refine ⟨J.image I, ?_, fun i hi => ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro s hs s' hs' he
    have := hI s' hs'
    rw [← he] at this
    exact M.left (hI s hs) this
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
    have hR := hI s hs
    have h5 := abs_le.1 ((M.near hR).trans (min_le_right _ _))
    have e1 := NNReal.coe_lt_coe.2 (hJ hs).1.1
    have e2 := NNReal.coe_lt_coe.2 (hJ hs).1.2
    have h6 := h2 s hs (by have := lt_min (sub_pos.2 e1) (sub_pos.2 e2); positivity)
    have h7 := min_le_left ((s : ℝ) - σ) (τ - s)
    have h8 := min_le_right ((s : ℝ) - σ) (τ - s)
    have h9 : (A j : ℝ) / T p j < (I s : ℝ) / T p j := by linarith
    have h10 : (I s : ℝ) / T p j < (B j : ℝ) / T p j := by linarith
    have h0 := List.getElem?_eq_getElem (M.dom hR).1
    obtain ⟨side, k, h11, h12⟩ := neg_event M hP hη hR h0
      (by have := big s hs; have := min_le_left η ρ; linarith) (hJ hs).2
    refine ⟨?_, ?_, _, side, k, h0, h11, h12⟩
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hTj).1 h9).le
    · exact_mod_cast (div_lt_div_iff_of_pos_right hTj).1 h10

/-! ### A sweep is not one designated step -/

theorem pair_get {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {i j : ℕ} {a b : α}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i < j) : R a b := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact List.pairwise_iff_getElem.1 h i j h1 h2 hij

theorem piece_at {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ} {q} (hq : (mosaicRequests h)[i]? = some q) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i q) := by
  simp [finiteMosaicPieces, List.getElem?_zipIdx, hq]

theorem no_double {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}
    (hs : (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate) {i₀ i D : ℕ} {n t u}
    (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u))
    (hd : designatedStep x P (mosaicRequests h) m n i = some D)
    (h1 : requestStep x P (mosaicRequests h) m n t = D) (h2 : requestStep x P (mosaicRequests h) m n u = D + 1) : False := by
  have hp := piece_at (x := x) (P := P) (m := m) hr
  have hlen : ∀ {κ f k}, (mosaicJumpIndices x n P κ f)[k]? = some D → ∃ e, mosaicJump x n P κ f k = some (D, e) := by
    intro κ f k hk
    have := List.mem_of_getElem? hk
    unfold mosaicJumpIndices at this
    have h3 := List.mem_range.1 (List.mem_filter.1 this).1
    refine ⟨(mosaicTrace x n)[D], ?_⟩
    unfold mosaicJump; rw [hk]; simp only [Option.bind_eq_bind, Option.bind_some, List.getElem?_eq_getElem h3]
  have key : ∀ q, (mosaicRequests h)[i]? = some q → i ≠ i₀ →
      ¬ (MosaicPiece.Separate (readMosaicPiece x P (mosaicRequests h) m i q)
          (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u))) →
      ¬ (MosaicPiece.Separate (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u))
          (readMosaicPiece x P (mosaicRequests h) m i q)) → False := by
    intro q hq hne k1 k2
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact k1 (pair_get hs (piece_at hq) hp h3)
    · exact k2 (pair_get hs hp (piece_at hq) h3)
  unfold designatedStep at hd
  cases hq : (mosaicRequests h)[i]? with
  | none => simp [hq] at hd
  | some q =>
    have hne : i ≠ i₀ := by
      rintro rfl
      rw [hr] at hq; cases hq
      simp [hr] at hd
    rw [hq] at hd
    cases q <;> dsimp only at hd <;> try cases hd
    all_goals
      split_ifs at hd with hb
      subst hb
      obtain ⟨e, he⟩ := hlen hd
      refine key _ hq hne ?_ ?_ <;>
        simp [MosaicPiece.Separate, readMosaicPiece, he, h1, h2, MosaicRequest.address, MosaicRequest.isJump]

/-- A time which converges to a jump time belongs to a designated jump. -/
theorem jump_type (g : P1311.Good p ω) (hN : Neutral p ω m) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q)
    {t : MosaicTime} (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) {σ : ℝ≥0}
    (hσ : Tendsto (fun j => (requestStep (p.finite j ω) (p.scale j) q m n t : ℝ) / T p j) atTop (𝓝 σ))
    (hG : G (path v) σ ≠ 0) : ∃ i, (t = .beforeJump i ∨ t = .afterJump i) ∧
      Pinned p ω a v σ (fun j => (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0) ∧
      ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome := by
  have jump : ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → ∃ i, (t = .beforeJump i ∨ t = .afterJump i) ∧
      Pinned p ω a v σ (fun j => (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0) ∧
      ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome := by
    intro i hi
    have h1 := ht.mono fun j h => h.2.2 i hi
    obtain ⟨σ', -, h3⟩ := designated_pinned g hv hf hq h1
    have h4 := pinned_limit g hv h3 (S := fun j => requestStep (p.finite j ω) (p.scale j) q m n t) (h1.mono fun j h => by
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 h
      rcases hi with rfl | rfl <;> simp [requestStep, hD])
    obtain rfl : σ = σ' := NNReal.coe_injective (tendsto_nhds_unique hσ h4)
    exact ⟨i, hi, h3, h1⟩
  cases t with
  | start =>
    refine absurd ?_ hG
    have : (σ : ℝ) = 0 := tendsto_nhds_unique hσ (by simp [requestStep])
    rw [NNReal.coe_eq_zero.1 this]; exact G_zero _
  | stop => exact absurd rfl ht.exists.choose_spec.2.1
  | mark lo hi k =>
    obtain ⟨σ', h1, h2⟩ := placed_of g hv hf hq ht
    obtain rfl : σ = σ' := NNReal.coe_injective (tendsto_nhds_unique hσ h1)
    obtain ⟨j, h3, -⟩ := ht.exists
    have hθ : (0 : ℝ) < mosaicTime m (.mark lo hi k) := h3.1.trans_lt h3.2.2.1
    refine absurd (hN.quiet a v hv lo hi k σ h3.2.1 ?_) hG
    refine tendsto_nhds_unique hσ (((tendsto_nat_floor_mul_div_atTop hθ.le).comp (T_atTop g.scale)).congr fun j => ?_)
    simp only [Function.comp, requestStep]
    rw [mul_comm]
  | beforeJump i => exact jump i (.inl rfl)
  | afterJump i => exact jump i (.inr rfl)

/-- **Every sweep has many large negative steps.** -/
theorem sweep_neg (g : P1311.Good p ω) (hd : Falling p ω) (hN : Neutral p ω m) {h : ℕ} (hl : Legal p ω m h)
    (hsep : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m).Pairwise MosaicPiece.Separate)
    {i₀ : ℕ} {n a : S12.Address} {v t u} (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u))
    (S : Swept p ω m h n a v t u) (N : ℕ) : ∃ η > 0, ∀ᶠ j in atTop, ManyNeg (p.finite j ω) a
      (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)
      (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u) N (η * p.scale j) := by
  have hq := hl.positive
  obtain ⟨σ, hσ, kσ⟩ := placed_of g S.node S.name hq S.first
  obtain ⟨τ, hτ, kτ⟩ := placed_of g S.node S.name hq S.last
  have hT := T_atTop g.scale
  have h1 : (σ : ℝ) ≤ τ := le_of_tendsto_of_tendsto hσ hτ (by
    filter_upwards [S.lt, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
  obtain ⟨-, hlen, -⟩ := node_parts g.scale S.node (g.node a) (g.life a v S.node)
  have h2 : (τ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hτ hlen (by
    filter_upwards [S.le, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
  rcases (NNReal.coe_le_coe.1 h1).lt_or_eq with h3 | rfl
  · exact many_neg g hd S.node h3 h2 hσ hτ N
  exfalso
  have hG : G (path v) σ ≠ 0 := by
    intro h0
    rcases kσ with ⟨rfl, h0σ⟩ | ⟨lo, hi, k, rfl, hk, hθ, h0σ⟩ | ⟨hG, -⟩
    · rcases kτ with ⟨rfl, -⟩ | ⟨lo', hi', k', rfl, hk', hθ', h0'⟩ | ⟨hG', -⟩
      · exact absurd S.lt.exists.choose_spec (lt_irrefl _)
      · exact absurd h0σ h0'.ne'
      · exact hG' h0
    · rcases kτ with ⟨rfl, h0'⟩ | ⟨lo', hi', k', rfl, hk', hθ', h0'⟩ | ⟨hG', -⟩
      · exact absurd h0' h0σ.ne'
      · have hlt := S.lt
        rw [hN.apart lo hi k lo' hi' k' hk hk' (hθ.symm.trans hθ')] at hlt
        exact absurd hlt.exists.choose_spec (lt_irrefl _)
      · exact hG' h0
    · exact hG h0
  obtain ⟨i, hi, ⟨ε₁, e1, I1⟩, hs⟩ := jump_type g hN S.node S.name hq S.first hσ hG
  obtain ⟨i', hi', ⟨ε₂, e2, I2⟩, hs'⟩ := jump_type g hN S.node S.name hq S.last hτ hG
  obtain ⟨j, k1, k2, k3, k4, k5, ⟨R, M⟩, k6⟩ := (I1.and (I2.and (hs.and (hs'.and (S.lt.and
    ((good_matched g S.node (lt_min e1 e2)).and hsep)))))).exists
  have r := M.right (k1 _ (min_le_left _ _) R M) (k2 _ (min_le_right _ _) R M)
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 k3
  obtain ⟨D', hD'⟩ := Option.isSome_iff_exists.1 k4
  simp only [hD, hD', Option.getD_some] at r
  subst r
  have s1 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = D ∨
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = D + 1 := by
    rcases hi with rfl | rfl <;> simp [requestStep, hD]
  have s2 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u = D ∨
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u = D + 1 := by
    rcases hi' with rfl | rfl <;> simp [requestStep, hD']
  exact no_double k6 hr hD (by omega) (by omega)

#print axioms sweep_neg
end CriticalFK.P1567
