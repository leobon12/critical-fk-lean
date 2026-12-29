import CriticalFK.P328Exits

/-! P328, part 4: tightness of the retimed laws from the measurability and the modulus. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P328
open CriticalFK.S15

/-- Paths in `K` with a prescribed modulus form a compact set. -/
theorem compact_modulus {K : Set ℂ} (hK : IsCompact K) (d e : ℕ → ℝ) (hd : ∀ k, 0 < d k)
    (he : Tendsto e atTop (𝓝 0)) :
    IsCompact {γ : Curve ℂ | (∀ u, γ u ∈ K) ∧
      ∀ k, ∀ u v : Time, |(u:ℝ) - v| < d k → dist (γ u) (γ v) ≤ e k} := by
  have hcont : ∀ g : Time → ℂ, (∀ k, ∀ u v : Time, |(u:ℝ) - v| < d k → dist (g u) (g v) ≤ e k) →
      Continuous g := by
    intro g hg
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds hε)).exists
    exact ⟨d k, hd k, fun a ha => (hg k a b ha).trans_lt hk⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have hcl : IsClosed {g : Time → ℂ | ∀ k, ∀ u v : Time, |(u:ℝ) - v| < d k →
        dist (g u) (g v) ≤ e k} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_iInter fun _ => isClosed_le
          ((continuous_apply u).dist (continuous_apply v)) continuous_const
    convert (isCompact_univ_pi fun _ : Time => hK).inter_right hcl using 1
    ext g
    constructor
    · rintro ⟨γ, h, rfl⟩
      exact ⟨fun u _ => h.1 u, h.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g, hcont g h2⟩, ⟨fun u => h1 u trivial, h2⟩, rfl⟩
  · intro u
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds hε)).exists
    exact ⟨d k, hd k, fun v hv γ => (γ.2.2 k u v (by rw [abs_sub_comm]; exact hv)).trans_lt hk⟩

/-- One bound for the number of exits at one scale, good for all laws at once. -/
theorem uniform_count (Q : ℕ → Measure (Curve ℂ)) (hQ : ∀ j, IsProbabilityMeasure (Q j))
    {s : ℝ} (hs : 0 < s) (hT : Measurable fun γ : Curve ℂ => terminalExit γ s)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, ∫⁻ γ, exitCount γ s ∂Q j ≤ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ j, Q j {γ | M < (completeExits γ s).card} ≤ ε := by
  have hanti : ∀ j {M N : ℕ}, M ≤ N → Q j {γ | N < (completeExits γ s).card} ≤
      Q j {γ | M < (completeExits γ s).card} := fun j M N h =>
    measure_mono fun γ hγ => lt_of_le_of_lt h hγ
  obtain ⟨C, hC, hev⟩ := hb
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  have hA : ∃ M : ℕ, ∀ j ≥ j₀, Q j {γ | M < (completeExits γ s).card} ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hεt
    · exact ⟨0, fun _ _ => le_top⟩
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hC.ne hε.ne').ne
    have hM0 : (M : ℝ≥0∞) ≠ 0 := (bot_le.trans_lt hM).ne'
    refine ⟨M, fun j hj => ?_⟩
    have hg : Measurable fun γ : Curve ℂ => ((terminalExit γ s - 1 : ℕ) : ℝ≥0∞) :=
      (measurable_from_top (f := fun n : ℕ => ((n - 1 : ℕ) : ℝ≥0∞))).comp hT
    have h1 := mul_meas_ge_le_lintegral (μ := Q j) hg (M : ℝ≥0∞)
    have h2 : ∫⁻ γ, ((terminalExit γ s - 1 : ℕ) : ℝ≥0∞) ∂Q j ≤ C := by
      refine (lintegral_mono fun γ => ?_).trans (hj₀ j hj)
      refine le_trans ?_ (card_le_exitCount γ hs)
      have := (card_bounds γ hs).2
      exact_mod_cast (by omega : terminalExit γ s - 1 ≤ (completeExits γ s).card)
    have h3 : Q j {γ | M < (completeExits γ s).card} ≤
        Q j {γ | (M : ℝ≥0∞) ≤ ((terminalExit γ s - 1 : ℕ) : ℝ≥0∞)} := by
      refine measure_mono fun γ hγ => ?_
      have h4 : M < (completeExits γ s).card := hγ
      have := (card_bounds γ hs).1
      show (M : ℝ≥0∞) ≤ ((terminalExit γ s - 1 : ℕ) : ℝ≥0∞)
      exact_mod_cast (by omega : M ≤ terminalExit γ s - 1)
    refine h3.trans ?_
    rw [ENNReal.div_lt_iff (Or.inl hε.ne') (Or.inl hεt)] at hM
    refine (ENNReal.mul_le_mul_iff_right hM0 (ENNReal.natCast_ne_top M)).1 ?_
    exact (h1.trans h2).trans hM.le
  have hB : ∀ j, ∃ M : ℕ, Q j {γ | M < (completeExits γ s).card} ≤ ε := by
    intro j
    have hlim := tendsto_measure_iInter_atTop (μ := Q j)
      (s := fun M : ℕ => {γ : Curve ℂ | M < terminalExit γ s})
      (fun M => (measurableSet_lt measurable_const hT).nullMeasurableSet)
      (fun M N h γ hγ => lt_of_le_of_lt h hγ) ⟨0, measure_ne_top _ _⟩
    have he : (⋂ M : ℕ, {γ : Curve ℂ | M < terminalExit γ s}) = ∅ := by
      ext γ
      simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨terminalExit γ s, lt_irrefl _⟩
    rw [he, measure_empty] at hlim
    obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact ⟨M, (measure_mono fun γ hγ => lt_of_lt_of_le hγ (card_bounds γ hs).1).trans hM.le⟩
  obtain ⟨M, hM⟩ := hA
  choose N hN using hB
  refine ⟨max M ((Finset.range j₀).sup N), fun j => ?_⟩
  rcases lt_or_ge j j₀ with h | h
  · exact (hanti j ((Finset.le_sup (f := N) (Finset.mem_range.2 h)).trans
      (le_max_right _ _))).trans (hN j)
  · exact (hanti j (le_max_left _ _)).trans (hM j h)

theorem tight_of_regular_modulus (h1 : S15.U8_5_clock_regular) (h2 : S15.U8_5_clock_modulus) :
    S15.U8_5_clock_tight := by
  intro Q K δ hK hδ hQ hb
  have hp : ∀ j, IsProbabilityMeasure (Q j) := fun j => (hQ j).1
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨ε', hε', hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hs : ∀ k : ℕ, (0:ℝ) < (2 : ℝ)^(-(k : ℤ)) := fun k => by positivity
  choose M hM using fun k : ℕ =>
    uniform_count Q hp (hs k) (h1.1 _ (hs k)).2 (hb _ (hs k)) (hε' k)
  have he : Tendsto (fun k : ℕ => 4 * (2 : ℝ)^(-(k : ℤ))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4
    simpa [zpow_neg, inv_pow] using this
  have hcomp := compact_modulus hK
    (fun k => (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) / (M k + 1)) _ (fun k => by positivity) he
  refine ⟨_, hcomp, ?_⟩
  rintro ν ⟨j, rfl⟩
  rw [Measure.map_apply h1.2.1 hcomp.isClosed.measurableSet.compl]
  have hnull : Q j {γ | range γ ⊆ K ∧
      δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}ᶜ = 0 := by
    have hm : IsClosed {γ : Curve ℂ | range γ ⊆ K ∧
        δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} := by
      refine IsClosed.inter ?_ (isClosed_le continuous_const
        ((continuous_eval_const _).dist (continuous_eval_const _)))
      have : {γ : Curve ℂ | range γ ⊆ K} = ⋂ u : Time, (fun γ : Curve ℂ => γ u) ⁻¹' K := by
        ext γ
        simp [range_subset_iff]
      change IsClosed {γ : Curve ℂ | range γ ⊆ K}
      rw [this]
      exact isClosed_iInter fun u => hK.isClosed.preimage (continuous_eval_const u)
    exact (prob_compl_eq_zero_iff hm.measurableSet).2 (hQ j).2
  have hsub : retimedPath ⁻¹' {γ : Curve ℂ | (∀ u, γ u ∈ K) ∧ ∀ k : ℕ, ∀ u v : Time,
      |(u:ℝ) - v| < (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) / (M k + 1) →
        dist (γ u) (γ v) ≤ 4 * (2 : ℝ)^(-(k : ℤ))}ᶜ ⊆
      {γ | range γ ⊆ K ∧ δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}ᶜ ∪
        ⋃ k : ℕ, {γ | M k < (completeExits γ ((2 : ℝ)^(-(k : ℤ)))).card} := by
    intro γ hγ
    by_contra hc
    rw [mem_union, not_or, mem_iUnion, not_exists, mem_compl_iff, not_not] at hc
    refine hγ ⟨fun u => ?_, fun k => h2 γ k (M k) (not_lt.1 (hc.2 k))⟩
    obtain ⟨-, -, -, -, -, -, f, -, -, hf⟩ := h1.2.2 γ
    rw [hf]
    exact hc.1.1 (mem_range_self _)
  calc Q j _ ≤ _ := measure_mono hsub
    _ ≤ 0 + ∑' k, ε' k := (measure_union_le _ _).trans (add_le_add hnull.le
        ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => hM k j)))
    _ ≤ ε := by rw [zero_add]; exact hsum.le

end CriticalFK.P328
