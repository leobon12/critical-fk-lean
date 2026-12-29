import CriticalFK.P1153Kid

/-! P1153: `P872.Gap1`, the convergence of one node. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01
open P872 (Cut InteriorSeeds CutsGood CutsStabilize)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A request of the contract, for a child which occurs again and again. -/
theorem requested (hn : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a)))
    (hr : ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
      (∃ v, (p.limit ω).tree (a ++ [i]) = .inr v) →
      ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ), 0 < ε ∧ 0 < ε' ∧ 0 < η ∧
        (∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧ ∀ᶠ j in atTop,
        (∀ e ∈ requestTrace (p.finite j ω) a,
          η * p.scale j ≤ |(stepSize e.step : ℝ) - ε * p.scale j|) ∧
        ∃ s e c, requestJump (p.finite j ω) a (p.scale j) ε face rank = some (s, e) ∧
          requestJump (p.finite j ω) a (palmBlue (p.finite j ω)) ε' face rank' = some (s, e) ∧
          0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime (p.scale j) ∧
          finiteCaller (p.finite j ω) a = some c ∧
          finiteCaller (p.finite j ω) (a ++ [i]) = some (detachedCaller (p.finite j ω).2.1 c e))
    (a : S12.Address) (i : ℕ)
    (h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (P873.child a i) = some c) :
    Requested p ω a i := by
  obtain ⟨i', h1, h2⟩ := P873.child_eq_append a i
  have hpres : ∃ v, (p.limit ω).tree (a ++ [i']) = .inr v := by
    rw [← h1]
    rcases ht : (p.limit ω).tree (P873.child a i) with ⟨⟩ | v
    · obtain ⟨j, ⟨c, hc⟩, hj⟩ := (h.and_eventually ((P872.present_ae (hn _)).1 ht)).exists
      rw [hc] at hj; cases hj
    · exact ⟨v, rfl⟩
  obtain ⟨f, ε, ε', r, r', t, η, k1, -, k2, -, k3⟩ := hr a i' h2 hpres
  refine ⟨f, ε, r, η, k1, k2, k3.mono ?_⟩
  rintro j ⟨k4, s, e, c, k5, -, -, -, k6, k7⟩
  obtain ⟨q1, q2⟩ := P873.requestJump_some k5
  exact ⟨k4, s, e, c, q1, q2, k6, h1 ▸ k7⟩

/-- The unit `palmBlue`: a cutoff there which selects the same steps. -/
theorem blue_cutoff {a : S12.Address} {κ : ℚ} (hP : Tendsto p.scale atTop atTop) (hκ : (0:ℝ) < κ)
    {L : ℝ} (hL : 0 < L)
    (hb : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 L))
    {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
      η ≤ abs ((stepSize e.step : ℝ) / p.scale j - κ)) :
    ∃ q : ℚ, 0 < q ∧ ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
      ((q : ℝ) * palmBlue (p.finite j ω) < stepSize e.step ↔
        (κ : ℝ) * p.scale j < stepSize e.step) := by
  have h0 : 0 < min η κ := lt_min hη hκ
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (κ - min η κ / 2) / L < κ / L from
    div_lt_div_of_pos_right (by linarith) hL)
  have q0 : (0:ℝ) < q :=
    (div_pos (by linarith [min_le_right η (κ : ℝ)]) hL).trans q1
  rw [div_lt_iff₀ hL] at q1
  rw [lt_div_iff₀ hL] at q2
  refine ⟨q, by exact_mod_cast q0, ?_⟩
  have hq := hb.const_mul (q : ℝ)
  filter_upwards [h, hq.eventually_const_lt (show (κ : ℝ) - η < q * L by
    linarith [min_le_left η (κ : ℝ)]), hq.eventually_lt_const (show (q : ℝ) * L < κ + η by linarith),
    hP.eventually_gt_atTop 0] with j h1 h2 h3 h4 e he
  have h5 := h1 e he
  rw [← mul_div_assoc, div_lt_iff₀ h4] at h3
  rw [← mul_div_assoc, lt_div_iff₀ h4] at h2
  set y : ℝ := (stepSize e.step : ℝ)
  have hy : y = y / p.scale j * p.scale j := by field_simp
  rcases le_abs.mp h5 with h6 | h6
  · have h7 := mul_le_mul_of_nonneg_right (show (κ : ℝ) + η ≤ y / p.scale j by linarith) h4.le
    rw [← hy] at h7
    have h8 : (κ : ℝ) * p.scale j < (κ + η) * p.scale j := mul_lt_mul_of_pos_right (by linarith) h4
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · have h7 := mul_le_mul_of_nonneg_right (show y / p.scale j ≤ (κ : ℝ) - η by linarith) h4.le
    rw [← hy] at h7
    have h8 : ((κ : ℝ) - η) * p.scale j < κ * p.scale j := mul_lt_mul_of_pos_right (by linarith) h4
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **One node at one sample.** -/
theorem stabilize (hP : Tendsto p.scale atTop atTop)
    (hn : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a)))
    (hb : RingBalance p ω) {L : ℝ} (hL : 0 < L)
    (hblue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 L))
    (hreq : ∀ a i, (∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (P873.child a i) = some c) →
      Requested p ω a i)
    {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hlife : life v ≠ ⊤) {t s : ℝ}
    (ht : 0 < t) (htv : ENNReal.ofReal t < life v) (hs : 0 < s) : CutsStabilize p ω a t s := by
  obtain ⟨hcall, hlen, -⟩ := node_parts hP hv (hn a) hlife
  set Λ := (life v).toReal
  have htΛ : t < Λ := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hlife).mp htv
  set g := G (path v)
  set K : ℝ≥0 := (Λ + 2).toNNReal
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R :=
    fun ε hε => matched_ev hP hv (hn a) hlife hb hε
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite := fun η hη => finite_big _ K hη
  obtain ⟨κ, hκ, hκs, hne⟩ := cutoff_exists hfin hs
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' hne
  have C : Ctx p ω a g K κ J ε₀ := ⟨hP, hM, hε₀, hS⟩
  have hJ0 : ∀ τ ∈ J, 0 < τ := by
    intro τ hτ
    refine pos_iff_ne_zero.mpr ?_
    rintro rfl
    have := (((hS _ le_rfl).mem 0).mp hτ).2
    rw [show g 0 = 0 from G_zero _, abs_zero] at this
    linarith
  -- a step below all distances
  obtain ⟨σ₁, hσ₁, hsep⟩ := margin (J ×ˢ J) fun z => (z.2 : ℝ) - z.1
  set σ := min (min s σ₁) (Λ - t) / 8 with hσd
  have hmin : 0 < min (min s σ₁) (Λ - t) := lt_min (lt_min hs hσ₁) (by linarith)
  have hσ : 0 < σ := by positivity
  have e1 : min (min s σ₁) (Λ - t) ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min s σ₁) (Λ - t) ≤ σ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min s σ₁) (Λ - t) ≤ Λ - t := min_le_right _ _
  obtain ⟨cuts, α, β, lo, hi, hAt, hlist, hlast, htlo, hβ⟩ := cuts_exist C hσ
    (by linarith : 4 * σ ≤ s) (fun τ hτ τ' hτ' h => by
      have := hsep (τ, τ') (Finset.mem_product.mpr ⟨hτ, hτ'⟩)
        (sub_pos.mpr (by exact_mod_cast h))
      simp only at this
      linarith) hJ0 ht.le
  -- the numbers of the children
  have hkid : ∀ n : ℕ, ∃ i : ℕ, ∀ (f : Bool) (r : ℕ), cuts[n]? = some (Cut.jump f r) → ∀ᶠ j in atTop, ∃ i₀ e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i₀ ∧
      (requestTrace (p.finite j ω) a)[i₀]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a i) =
        some (detachedCaller (p.finite j ω).2.1 c e) := by
    intro n
    by_cases h : ∃ f r, cuts[n]? = some (Cut.jump f r)
    · obtain ⟨f, r, hfr⟩ := h
      obtain ⟨τ, hτ, rfl, rfl⟩ := (hlist _ (List.mem_of_getElem? hfr)).2 f r rfl
      obtain ⟨i, hi⟩ := kid_exists C hfin hκ' hb hcall (hreq a) hτ
      refine ⟨i, fun f' r' h' => ?_⟩
      cases hfr.symm.trans h'
      exact hi
    · exact ⟨0, fun f r hfr => absurd ⟨f, r, hfr⟩ h⟩
  choose kid hkid using hkid
  -- the unit of the blue length
  have hη : 0 < ε₀ / 2 := by positivity
  have hgap : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
      ε₀ / 2 ≤ abs ((stepSize e.step : ℝ) / p.scale j - κ) := by
    filter_upwards [hM _ hη] with j ⟨R, M⟩ e he
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    exact size_gap M (fun τ hτ => by linarith [(hS _ le_rfl).gap τ hτ]) hi
  obtain ⟨q, hq, hqev⟩ := blue_cutoff hP hκ' hL hblue hη hgap
  -- the rings are bounded
  obtain ⟨B, hB⟩ := ((hfin 1 one_pos).toFinset.image fun τ => |g τ|).exists_le
  have hring : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs,
      e.step = .face side runs → (runs.length : ℝ) ≤ (max B 1 + 1) * p.scale j := by
    filter_upwards [hM 1 one_pos, hP.eventually_gt_atTop 0] with j ⟨R, M⟩ hPj e he side runs hf
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    obtain ⟨τ, hτ⟩ := M.all i (List.getElem?_eq_some_iff.mp hi).1
    have h1 := abs_le.mp (M.size hτ hi)
    have h2 : |g τ| ≤ max B 1 := by
      by_cases h : 1 ≤ |g τ|
      · exact (hB _ (Finset.mem_image_of_mem _
          ((hfin 1 one_pos).mem_toFinset.mpr ⟨(M.dom hτ).2, h⟩))).trans (le_max_left _ _)
      · exact (not_le.mp h).le.trans (le_max_right _ _)
    have h3 : (runs.length : ℝ) ≤ stepSize e.step := by
      rw [hf]; exact_mod_cast le_max_left runs.length runs.sum
    exact h3.trans ((div_le_iff₀ hPj).mp (by linarith))
  refine ⟨κ, q, cuts, kid, max B 1 + 1, hκ, hκs, hq, by positivity, ⟨lo, hi, hlast, htlo⟩,
    fun c hc => (hlist c hc).1, hAt.cutsGood (by linarith) (C.time_ev 0) hlen, ?_⟩
  have hk : ∀ᶠ j in atTop, ∀ n ∈ Finset.range cuts.length, ∀ f r, cuts[n]? = some (Cut.jump f r) →
      ∃ i₀ e c, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i₀ ∧
        (requestTrace (p.finite j ω) a)[i₀]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
        finiteCaller (p.finite j ω) (P873.child a (kid n)) =
          some (detachedCaller (p.finite j ω).2.1 c e) := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    by_cases h : ∃ f r, cuts[n]? = some (Cut.jump f r)
    · obtain ⟨f, r, hfr⟩ := h
      filter_upwards [hkid n f r hfr] with j hj f' r' h'
      cases hfr.symm.trans h'
      exact hj
    · exact Eventually.of_forall fun j f r hfr => absurd ⟨f, r, hfr⟩ h
  filter_upwards [hqev, hring, hk] with j h1 h2 h3
  exact ⟨fun e he => ⟨h1 e he, h2 e he⟩, fun n f r hn =>
    h3 n (Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1) f r hn⟩

/-- **The target.** -/
theorem Gap1_of : P872.Gap1 := by
  intro Ω _ p hp
  have hlab := P872.labels_of_marked hp
  have hexp := P872.mesh_of_marked hp
  have hreq : PrimaryRequests p := hp.1.2.2.2.2.2.2.2.2.2.2.1
  have hP := hp.1.1
  have hroot := hp.1.2.2.1.2.2.1
  filter_upwards [hlab, hexp, hreq, hroot] with ω h1 h2 h3 h4 a v hv t s ht htv hs
  have hn := fun a => (h1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := h4
  exact stabilize hP hn h2.2.2.2.1 hL (blue_limit hP hr (hn [])) (requested hn h3) hv
    (h2.2.1 a 1 one_pos v hv).1 ht htv hs

end CriticalFK.P1153
