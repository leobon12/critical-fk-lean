import CriticalFK.P1471

/-! P2143: births of one node of the primary tree. There is a finite list of children such that two other children which are born between the same births
of the list have cells close to each other: the exploration is uniformly continuous in time away from its large jumps, and births are dense. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2143
open S08 I01 P1153 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Two steps near the time θ, on the same side of a jump at θ**: what is explored between them is small. -/
theorem run_two (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hM : SweepMesh p ω) {ε : ℝ} (hε : 0 < ε) (θ : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ σ' : ℝ≥0, |(σ : ℝ) - θ| < δ → |(σ' : ℝ) - θ| < δ → ∀ i k I : ℕ → ℕ,
      Tendsto (fun j => (i j : ℝ) / T p j) atTop (𝓝 σ) → Tendsto (fun j => (k j : ℝ) / T p j) atTop (𝓝 σ') →
      (G (path v) θ ≠ 0 → At p ω a v I θ) →
      (∀ᶠ j in atTop, G (path v) θ ≠ 0 → max (i j) (k j) < I j ∨ I j < min (i j) (k j)) →
      ∀ᶠ j in atTop, Small ε (p.placement ω j '' exploredCell (p.finite j ω) a (min (i j) (k j)) (max (i j) (k j) + 1)) := by
  obtain ⟨s, hs, hsm⟩ := hM a ε hε
  obtain ⟨δ, hδ, hiso⟩ := isolate v θ (half_pos hs)
  refine ⟨min (δ / 2) (s / 8), by positivity, fun σ σ' hσ hσ' i k I hi hk hI hav => ?_⟩
  have m1 := min_le_left (δ / 2) (s / 8)
  have m2 := min_le_right (δ / 2) (s / 8)
  have hT := T_atTop g.scale
  have hr : 0 < min (δ / 2) (s / 8) := by positivity
  filter_upwards [hsm, big_near g hv hs hδ hiso hI, hav,
    hT.eventually_gt_atTop 0, Metric.tendsto_nhds.1 hi _ hr, Metric.tendsto_nhds.1 hk _ hr,
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT).eventually_lt_const (show 0 < s / 4 by positivity)]
    with N h1 h2 h3 h4 h5 h6 h7
  rw [Real.dist_eq] at h5 h6
  rw [abs_lt] at h5 h6 hσ hσ'
  refine h1 _ _ ?_ fun i' e hi1 hi2 he => ?_
  · have key : ((max (i N) (k N) + 1 : ℕ) : ℝ) - (min (i N) (k N) : ℕ) ≤ (s / T p N * T p N) * T p N := by
      rw [div_mul_cancel₀ _ h4.ne']
      rw [← div_le_iff₀ h4, Nat.cast_add, Nat.cast_one, sub_div, add_div]
      rcases le_total (i N) (k N) with h | h
      · rw [max_eq_right h, min_eq_left h]; linarith
      · rw [max_eq_left h, min_eq_right h]; linarith
    rwa [div_mul_cancel₀ _ h4.ne'] at key
  · by_contra hc
    have hb : |(i' : ℝ) / F05.peelingTime (p.scale N) - θ| ≤ δ := by
      have a1 : ((min (i N) (k N) : ℕ) : ℝ) / T p N ≤ (i' : ℝ) / T p N := by gcongr
      have a2 : (i' : ℝ) / T p N ≤ ((max (i N) (k N) : ℕ) : ℝ) / T p N := by gcongr; omega
      change |(i' : ℝ) / T p N - θ| ≤ δ
      rw [abs_le]
      rcases le_total (i N) (k N) with h | h
      · rw [max_eq_right h] at a2; rw [min_eq_left h] at a1; constructor <;> linarith
      · rw [max_eq_left h] at a2; rw [min_eq_right h] at a1; constructor <;> linarith
    obtain ⟨b1, b2⟩ := h2 i' e he hb (not_le.1 hc)
    rcases h3 b1 with h | h <;> omega

/-- The child number k is cut off at the jump at the time τ k. -/
structure Births (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (τ : ℕ → ℝ≥0) (I : ℕ → ℕ → ℕ) : Prop where
  jump : ∀ k, G (path v) (τ k) ≠ 0
  step : ∀ k, At p ω a v (I k) (τ k)
  cut : ∀ k, ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[I k j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) (P873.child a k) = some (detachedCaller (p.finite j ω).2.1 c e)
  inj : Function.Injective τ
  all : ∀ s, G (path v) s ≠ 0 → ∃ k, τ k = s

/-- Finitely many births such that every interval of length δ before the lifetime holds one. -/
theorem net_exists {τ : ℕ → ℝ≥0} (hG : ∀ u t : ℝ≥0, u < t → (t : ℝ) ≤ (life v).toReal → ∃ k, τ k ∈ Ioo u t) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ F : Finset ℕ, ∀ u : ℝ≥0, ((u + δ : ℝ≥0) : ℝ) ≤ (life v).toReal → ∃ f ∈ F, u < τ f ∧ τ f < u + δ := by
  set η := δ / 3 with hη
  have h0 : 0 < η := by positivity
  have e3 : δ = η + η + η := by rw [hη]; field_simp; norm_num
  have h1 : ∀ i : ℕ, ∃ k, ((((i + 1 : ℕ) * η : ℝ≥0) : ℝ) ≤ (life v).toReal) → τ k ∈ Ioo (i * η) ((i + 1 : ℕ) * η) := fun i => by
    by_cases h : (((i + 1 : ℕ) * η : ℝ≥0) : ℝ) ≤ (life v).toReal
    · obtain ⟨k, hk⟩ := hG (i * η) ((i + 1 : ℕ) * η) (by gcongr; omega) h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using h1
  obtain ⟨N, hN⟩ := exists_nat_gt ((life v).toReal / η)
  refine ⟨(Finset.range (N + 1)).image f, fun u hu => ?_⟩
  set i := ⌈u / η⌉₊ with hi
  have h2 : u ≤ i * η := (div_le_iff₀ h0).1 (Nat.le_ceil _)
  have h3 : (i : ℝ≥0) * η < u + η := by
    have := Nat.ceil_lt_add_one (zero_le (a := u / η))
    calc (i : ℝ≥0) * η < (u / η + 1) * η := by gcongr
      _ = u + η := by rw [add_mul, div_mul_cancel₀ _ h0.ne', one_mul]
  have h4 : ((i + 1 : ℕ) : ℝ≥0) * η < u + δ := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, e3]
    calc (i : ℝ≥0) * η + η < u + η + η := by gcongr
      _ ≤ u + (η + η + η) := by rw [← add_assoc, ← add_assoc]; exact le_self_add
  have h5 : (((i + 1 : ℕ) * η : ℝ≥0) : ℝ) ≤ (life v).toReal := (NNReal.coe_le_coe.2 h4.le).trans hu
  obtain ⟨h6, h7⟩ := hf i h5
  refine ⟨f i, Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩, h2.trans_lt h6, h7.trans h4⟩
  have h8 : ((i : ℕ) : ℝ) < N := by
    refine lt_of_le_of_lt ((le_div_iff₀ (by exact_mod_cast h0)).2 (le_trans ?_ h5)) hN
    push_cast
    have : (0 : ℝ) ≤ η := η.2
    nlinarith
  have : i < N := by exact_mod_cast h8
  omega

/-- **Children of one stretch are close**, in the finite maps. -/
theorem finite_close (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) {τ I} (B : Births p ω a v τ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, ∀ k ∉ F, ∀ k' ∉ F, (∀ f ∈ F, τ f < τ k ↔ τ f < τ k') →
      ∀ᶠ j in atTop, ∀ x ∈ finitePrimaryCell p ω j (P873.child a k), ∀ y ∈ finitePrimaryCell p ω j (P873.child a k'), dist x y < ε := by
  have hN := P1160.node_good H.good hv
  have hlast : ∀ k, (τ k : ℝ) < (life v).toReal := fun k => hN.last _ (B.jump k)
  choose δ hδ hrun using run_two H.base hv H.sweep hε
  -- finitely many centers
  set K : Set ℝ≥0 := Icc 0 (life v).toReal.toNNReal with hK
  have hKc : IsCompact K := isCompact_Icc
  obtain ⟨C, hC⟩ := hKc.elim_finite_subcover (fun θ : ℝ≥0 => Metric.ball θ (δ θ)) (fun θ => Metric.isOpen_ball)
    fun θ _ => mem_iUnion.2 ⟨θ, Metric.mem_ball_self (hδ θ)⟩
  obtain ⟨ρ, hρ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun θ : C => Metric.ball (θ : ℝ≥0) (δ θ)) hKc (fun θ => Metric.isOpen_ball)
    (fun u hu => by obtain ⟨θ, h1, h2⟩ := mem_iUnion₂.1 (hC hu); exact mem_iUnion.2 ⟨⟨θ, h1⟩, h2⟩)
  obtain ⟨F₁, hF₁⟩ := net_exists (v := v) (τ := τ) (fun u t h1 h2 => by
    obtain ⟨σ, h3, h4⟩ := hN.jumps h1 h2
    obtain ⟨k, rfl⟩ := B.all σ h4
    exact ⟨k, h3⟩) (δ := ρ.toNNReal) (Real.toNNReal_pos.2 hρ)
  have hkid : ∀ θ : ℝ≥0, ∃ k, G (path v) θ ≠ 0 → τ k = θ := fun θ => by
    by_cases h : G (path v) θ = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk⟩ := B.all θ h; exact ⟨k, fun _ => hk⟩
  choose q hq using hkid
  refine ⟨F₁ ∪ C.image q, ?_⟩
  have main : ∀ k ∉ F₁ ∪ C.image q, ∀ k' ∉ F₁ ∪ C.image q, (∀ f ∈ F₁ ∪ C.image q, τ f < τ k ↔ τ f < τ k') → τ k ≤ τ k' →
      ∀ᶠ j in atTop, Small ε (p.placement ω j '' exploredCell (p.finite j ω) a (min (I k j) (I k' j)) (max (I k j) (I k' j) + 1)) := by
    intro k hk k' hk' he hle
    have hlt : τ k' < τ k + ρ.toNNReal := by
      by_contra h
      obtain ⟨f, h1, h2, h3⟩ := hF₁ (τ k) ((NNReal.coe_le_coe.2 (not_lt.1 h)).trans (hlast k').le)
      exact absurd ((he f (Finset.mem_union_left _ h1)).2 (h3.trans_le (not_lt.1 h))) (not_lt.2 h2.le)
    obtain ⟨⟨θ, hθC⟩, hθ⟩ := hL (τ k) ⟨zero_le, by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg]; exact (hlast k).le⟩
    have d1 : |(τ k : ℝ) - θ| < δ θ := by
      have := hθ (Metric.mem_ball_self hρ); rwa [Metric.mem_ball, NNReal.dist_eq] at this
    have d2 : |(τ k' : ℝ) - θ| < δ θ := by
      have h1 : τ k' ∈ Metric.ball (τ k) ρ := by
        have h2 := NNReal.coe_lt_coe.2 hlt
        rw [NNReal.coe_add, Real.coe_toNNReal _ hρ.le] at h2
        rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
        constructor <;> linarith [NNReal.coe_le_coe.2 hle]
      have := hθ h1; rwa [Metric.mem_ball, NNReal.dist_eq] at this
    refine hrun θ (τ k) (τ k') d1 d2 (I k) (I k') (I (q θ)) (at_tendsto H.base hv (B.step k)) (at_tendsto H.base hv (B.step k')) (fun h0 => ?_) ?_
    · have := B.step (q θ); rwa [hq θ h0] at this
    · by_cases h0 : G (path v) θ = 0
      · exact .of_forall fun j h => absurd h0 h
      have hqF : q θ ∈ F₁ ∪ C.image q := Finset.mem_union_right _ (Finset.mem_image.2 ⟨θ, hθC, rfl⟩)
      have n1 : θ ≠ τ k := fun h => hk (B.inj ((hq θ h0).trans h) ▸ hqF)
      have n2 : θ ≠ τ k' := fun h => hk' (B.inj ((hq θ h0).trans h) ▸ hqF)
      have h1 := he _ hqF
      rw [hq θ h0] at h1
      have hA := at_tendsto H.base hv (B.step (q θ))
      rw [hq θ h0] at hA
      have ev : ∀ {i i' : ℕ → ℕ} {s s' : ℝ≥0}, Tendsto (fun j => (i j : ℝ) / T p j) atTop (𝓝 s) → Tendsto (fun j => (i' j : ℝ) / T p j) atTop (𝓝 s') →
          s < s' → ∀ᶠ j in atTop, i j < i' j := fun h h' hs => lt_ev H.base tendsto_id h h' (NNReal.coe_lt_coe.2 hs)
      rcases lt_or_gt_of_ne n1 with h | h
      · filter_upwards [ev hA (at_tendsto H.base hv (B.step k)) h, ev hA (at_tendsto H.base hv (B.step k')) (h1.1 h)] with j h3 h4 _
        exact .inr (lt_min h3 h4)
      · have h' : τ k' < θ := lt_of_le_of_ne (not_lt.1 fun h2 => absurd (h1.2 h2) (not_lt.2 h.le)) n2.symm
        filter_upwards [ev (at_tendsto H.base hv (B.step k)) hA h, ev (at_tendsto H.base hv (B.step k')) hA h'] with j h3 h4 _
        exact .inl (max_lt h3 h4)
  have fin : ∀ k k', (∀ᶠ j in atTop, Small ε (p.placement ω j '' exploredCell (p.finite j ω) a (min (I k j) (I k' j)) (max (I k j) (I k' j) + 1))) →
      ∀ᶠ j in atTop, ∀ x ∈ finitePrimaryCell p ω j (P873.child a k), ∀ y ∈ finitePrimaryCell p ω j (P873.child a k'), dist x y < ε := by
    intro k k' h
    filter_upwards [h, B.cut k, B.cut k'] with j h1 ⟨e, c, q1, q2, q3⟩ ⟨e', c', q1', q2', q3'⟩ x hx y hy
    rw [kid_cell q3] at hx
    rw [kid_cell q3'] at hy
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hy
    exact h1 _ (mem_image_of_mem _ ⟨_, e, min_le_left _ _, Nat.lt_succ_of_le (le_max_left _ _), q1, .inl hz⟩)
      _ (mem_image_of_mem _ ⟨_, e', min_le_right _ _, Nat.lt_succ_of_le (le_max_right _ _), q1', .inl hz'⟩)
  intro k hk k' hk' he
  rcases le_total (τ k) (τ k') with h | h
  · exact fin k k' (main k hk k' hk' he h)
  · exact (fin k' k (main k' hk' k hk (fun f hf => (he f hf).symm) h)).mono fun j hj x hx y hy => by rw [dist_comm]; exact hj y hy x hx

/-- **Children of one stretch are close**, in the limit. -/
theorem limit_close (H : P1471.Spot p ω) (hv : (p.limit ω).tree a = .inr v) {τ I} (B : Births p ω a v τ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, ∀ k ∉ F, ∀ k' ∉ F, (∀ f ∈ F, τ f < τ k ↔ τ f < τ k') →
      ∀ x ∈ closure ((p.limit ω).cell (P873.child a k)), ∀ y ∈ closure ((p.limit ω).cell (P873.child a k')), dist x y < ε := by
  have h7 : 0 < ε / 7 := by positivity
  obtain ⟨F, hF⟩ := finite_close H.fine hv B h7
  obtain ⟨A, hA⟩ := H.mesh _ h7
  refine ⟨F ∪ (A.finite_toSet.preimage (f := fun k => P873.child a k) fun k _ k' _ h => P1696.child_inj h).toFinset, fun k hk k' hk' he x hx y hy => ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, mem_preimage, Finset.mem_coe] at hk hk'
  have pt : ∀ k, P873.child a k ∉ A → ∀ x ∈ closure ((p.limit ω).cell (P873.child a k)), ∀ᶠ j in atTop,
      ∃ z ∈ finitePrimaryCell p ω j (P873.child a k), dist x z < 3 * (ε / 7) := by
    intro k hk x hx
    obtain ⟨x', h1, h2⟩ := Metric.mem_closure_iff.1 hx _ h7
    filter_upwards [H.near (P873.child a k) _ h7, H.fine.full (P873.child a k)] with j h3 ⟨d, hd, _⟩
    have hd : finiteCaller (p.finite j ω) (P873.child a k) = some d := hd
    obtain ⟨r, hr⟩ := cell_nonempty d.disk
    have hz : p.placement ω j r ∈ finitePrimaryCell p ω j (P873.child a k) := by unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hr
    obtain ⟨w, hw, h4⟩ := h3 _ hz
    refine ⟨_, hz, ?_⟩
    have h5 := hA _ hk (P1160.present_all H.fine.good _) x' h1 w hw
    rw [dist_comm] at h4
    linarith [dist_triangle4 x x' w (p.placement ω j r)]
  obtain ⟨j, h1, ⟨z, hz, h2⟩, z', hz', h3⟩ := ((hF k hk.1 k' hk'.1 fun f hf => he f (Finset.mem_union_left _ hf)).and
    ((pt k hk.2 x hx).and (pt k' hk'.2 y hy))).exists
  have h4 := h1 z hz z' hz'
  rw [dist_comm] at h3
  linarith [dist_triangle4 x z z' y]

end CriticalFK.P2143
#print axioms CriticalFK.P2143.limit_close
