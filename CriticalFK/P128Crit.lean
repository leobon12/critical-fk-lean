import CriticalFK.P128Law
import CriticalFK.S04Statements2
import MoT.S11ZA2D

/-! P128. Inverse moments of the coarse mass for ALL centres in `[-1,1]`, for `γ` near two and at
`γ = 2` (Fatou, along a subsequence, from the definition of the critical boundary measure). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04

/-- The critical boundary measure of the pinned field: measurable, and a limit. -/
lemma crit_spec (hloc : CriticalFK.S04.U4_2_local_chaos) :
    Measurable (boundaryCritical hWin univ) ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun γ => pinnedLaw {h | ε < |∫ x, f x ∂boundaryBelow γ univ (restrictField hWin h) -
        ∫ x, f x ∂boundaryCritical hWin univ (restrictField hWin h)|}) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have hr : Measurable (restrictField hWin : PlaneField → HField) :=
    Lib.N2_3R.measurable_restrictField fun _ _ => mem_univ _
  have : IsProbabilityMeasure pinnedLaw := pinned_gauss.prob
  obtain ⟨h1, h2⟩ := (hloc.1 hWin univ flat_univ).1
  obtain ⟨-, h4⟩ := h2 _ inferInstance pinned_edge
  refine ⟨h1, fun f hf hc ε hε => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h4 f hf hc (subset_univ _) ε hε) (fun _ => zero_le) fun γ => ?_
  exact Measure.le_map_apply hr.aemeasurable {g : HField | ε <
    |∫ x, f x ∂boundaryBelow γ univ g - ∫ x, f x ∂boundaryCritical hWin univ g|}

/-- A tent between two intervals. -/
lemma exists_tent {a a' b' b : ℝ} (h1 : a < a') (h2 : b' < b) :
    ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ Ioo a' b', f x = 1) ∧ ∀ x, x ∉ Ioo a b → f x = 0 := by
  obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact (isCompact_Icc (a := a') (b := b'))
    (isOpen_Ioo (a := a) (b := b)).isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩)
  refine ⟨f, f.continuous, ?_, fun x => (hf x).1, fun x => (hf x).2,
    fun x hx => hf1 (Ioo_subset_Icc_self hx), fun x hx => hf0 hx⟩
  exact HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun x hx =>
    hf0 fun h => hx (Ioo_subset_Icc_self h)

lemma neg_rpow_anti {q : ℝ} (hq : 0 < q) {x y : ℝ≥0∞} (h : x ≤ y) : y ^ (-q) ≤ x ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hq.le)

/-- The coarse mass is measurable, at `γ = 2` too. -/
lemma measurable_coarse (hloc : CriticalFK.S04.U4_2_local_chaos) (γ t x a b : ℝ) :
    Measurable (coarseMass γ t x a b) := by
  have hr : Measurable (restrictField hWin : PlaneField → HField) :=
    Lib.N2_3R.measurable_restrictField fun _ _ => mem_univ _
  have h1 : Measurable fun g : HField => boundaryInitial γ univ g
      (Ioo (x + a * Real.exp (-t)) (x + b * Real.exp (-t))) := by
    by_cases h : γ = 2
    · simp only [boundaryInitial, ite_eq_left h]
      exact (Measure.measurable_coe measurableSet_Ioo).comp (crit_spec hloc).1
    · simp only [boundaryInitial, ite_eq_right h, boundaryBelow, Measure.smul_apply, smul_eq_mul]
      exact ((Measure.measurable_coe measurableSet_Ioo).comp
        (S03A2M.edge_borel γ flat_univ).1).const_mul _
  exact (h1.comp hr).div
    (((((P95.measurable_average t x).sub_const _).const_mul _).exp).ennreal_ofReal)

lemma below_finite {γ : ℝ} (hγ : γ < 2) (g : HField) {K : Set ℝ} (hK : IsCompact K) :
    boundaryBelow γ univ g K < ⊤ := by
  simp only [boundaryBelow, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ)))
    (S11ZA2.edgeLen_fin γ univ g hK (subset_univ _))

/-- **Fatou at `γ = 2`**: a bound below two for a smaller interval passes to the critical mass. -/
lemma coarse_two (hloc : CriticalFK.S04.U4_2_local_chaos) {γ₀ q t x lam a a' b' b : ℝ} (hγ₀ : γ₀ < 2)
    (hq : 0 < q) (h1 : a < a') (h2 : b' < b) {C : ℝ≥0∞}
    (hb : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, coarseMass γ t x a' b' h ^ (-q) ∂gaussianTilt lam t x ≤ C) :
    ∫⁻ h, coarseMass 2 t x a b h ^ (-q) ∂gaussianTilt lam t x ≤ C := by
  have he := Real.exp_pos (-t)
  obtain ⟨f, hf, hfc, hf0, hf1, hfi, hfo⟩ := exists_tent
    (show x + a * Real.exp (-t) < x + a' * Real.exp (-t) by nlinarith)
    (show x + b' * Real.exp (-t) < x + b * Real.exp (-t) by nlinarith)
  let Z : ℝ → PlaneField → ℝ := fun γ h => ∫ x, f x ∂boundaryBelow γ univ (restrictField hWin h)
  let Z₂ : PlaneField → ℝ := fun h => ∫ x, f x ∂boundaryCritical hWin univ (restrictField hWin h)
  let N : ℝ → PlaneField → ℝ := fun γ h =>
    Real.exp ((γ / 2) * (semicircleAverage h t x - Q γ * t))
  have hm : TendstoInMeasure pinnedLaw Z (𝓝[<] (2 : ℝ)) Z₂ := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((crit_spec hloc).2 f hf hfc (ε / 2) (by linarith)) (fun _ => zero_le) fun γ => ?_
    refine measure_mono fun h hh => ?_
    have : ε ≤ |Z γ h - Z₂ h| := hh
    change ε / 2 < |Z γ h - Z₂ h|
    linarith
  obtain ⟨g, hg, hae⟩ := hm.exists_seq_tendsto_ae'
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hg.eventually (Ioo_mem_nhdsLT hγ₀))
  have hgM : ∀ n, g (n + M) ∈ Ioo γ₀ 2 := fun n => hM _ (Nat.le_add_left _ _)
  have hNc : ∀ h, Tendsto (fun γ => N γ h) (𝓝[<] (2 : ℝ)) (𝓝 (N 2 h)) := fun h => by
    have : ContinuousAt (fun γ => N γ h) 2 := by
      have hQ : ContinuousAt Q 2 := by
        have : Q = fun γ : ℝ => 2 / γ + γ / 2 := rfl
        rw [this]
        exact (continuousAt_const.div continuousAt_id two_ne_zero).add
          (continuousAt_id.div_const 2)
      exact Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.div_const 2).mul (continuousAt_const.sub (hQ.mul continuousAt_const)))
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  -- below two: the small interval is dominated by the tent
  have hlow : ∀ γ < 2, ∀ h, coarseMass γ t x a' b' h ≤ ENNReal.ofReal (Z γ h / N γ h) := by
    intro γ hγ h
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _), coarseMass]
    refine ENNReal.div_le_div_right ?_ _
    simp only [boundaryInitial, ite_eq_right hγ.ne]
    set μ := boundaryBelow γ univ (restrictField hWin h) with hμ
    have hint : Integrable f μ := by
      have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => below_finite hγ _ hK⟩
      exact hf.integrable_of_hasCompactSupport hfc
    rw [show ENNReal.ofReal (Z γ h) = ∫⁻ y, ENNReal.ofReal (f y) ∂μ from
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0), ← lintegral_indicator_one measurableSet_Ioo]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ioo (x + a' * Real.exp (-t)) (x + b' * Real.exp (-t))
    · simp [indicator_of_mem hy, hfi y hy]
    · simp [indicator_of_notMem hy]
  -- at two: the tent is dominated by the large interval
  have hup : ∀ h, ENNReal.ofReal (Z₂ h / N 2 h) ≤ coarseMass 2 t x a b h := by
    intro h
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _), coarseMass]
    refine ENNReal.div_le_div_right ?_ _
    simp only [boundaryInitial, ite_eq_left]
    set μ := boundaryCritical hWin univ (restrictField hWin h) with hμ
    by_cases hint : Integrable f μ
    · rw [show ENNReal.ofReal (Z₂ h) = ∫⁻ y, ENNReal.ofReal (f y) ∂μ from
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0), ← lintegral_indicator_one measurableSet_Ioo]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Ioo (x + a * Real.exp (-t)) (x + b * Real.exp (-t))
      · simpa [indicator_of_mem hy] using hf1 y
      · simp [hfo y hy]
    · rw [show Z₂ h = 0 from integral_undef hint]; simp
  have hae' := (tilt_ac lam t x).ae_le hae
  calc ∫⁻ h, coarseMass 2 t x a b h ^ (-q) ∂gaussianTilt lam t x
      ≤ ∫⁻ h, liminf (fun n => coarseMass (g (n + M)) t x a' b' h ^ (-q)) atTop
          ∂gaussianTilt lam t x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae'] with h hh
        have hl : Tendsto (fun n => ENNReal.ofReal (Z (g (n + M)) h / N (g (n + M)) h) ^ (-q)) atTop
            (𝓝 (ENNReal.ofReal (Z₂ h / N 2 h) ^ (-q))) := by
          have := (hh.div ((hNc h).comp hg) (Real.exp_pos _).ne').comp (tendsto_add_atTop_nat M)
          exact ((ENNReal.continuous_rpow_const (y := -q)).tendsto _).comp
            ((ENNReal.continuous_ofReal.tendsto _).comp this)
        refine (neg_rpow_anti hq (hup h)).trans (hl.liminf_eq.symm.le.trans ?_)
        exact liminf_le_liminf (Eventually.of_forall fun n =>
          neg_rpow_anti hq (hlow _ (hgM n).2 h))
    _ ≤ liminf (fun n => ∫⁻ h, coarseMass (g (n + M)) t x a' b' h ^ (-q) ∂gaussianTilt lam t x) atTop :=
        lintegral_liminf_le fun n => (measurable_coarse hloc _ t x a' b').pow_const _
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ (hgM n))

/-- **Inverse moments of the charged mass**, for all centres in `[-1,1]` and all scales. -/
theorem charged_inverse (hloc : CriticalFK.S04.U4_2_local_chaos)
    (hct : CriticalFK.S04.U4_2_coarse_tilt) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2, ∀ n : ℕ, ∀ x ∈ enlargedInterval,
      ∫⁻ h, coarseMass γ ((n : ℝ) + 4) x 32 33 h ^ (-q) ∂gaussianTilt 1 ((n : ℝ) + 4) x ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hC, hb⟩ := hct q 1 (1/2) 33 hq zero_le_one (by norm_num) (by norm_num)
  refine ⟨γ₀, hγ₀, C, hC, fun γ hγ n x hx => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hs0 := Real.exp_pos (-((n : ℝ) + 4))
  have hs : Real.exp (-((n : ℝ) + 4)) ≤ 1/16 := by
    have h1 : Real.exp (-((n : ℝ) + 4)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : (16 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    refine h1.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have key : ∀ η ∈ Ioo γ₀ 2, ∫⁻ h, coarseMass η ((n : ℝ) + 4) x (129/4) (131/4) h ^ (-q)
      ∂gaussianTilt 1 ((n : ℝ) + 4) x ≤ C := fun η hη => by
    have hη0 : 0 < η := (Real.sqrt_pos.2 (by norm_num)).trans (hγ₀.1.trans hη.1)
    rw [coarse_law ⟨hη0, hη.2⟩ hx (by linarith) 1 (by linarith) (by linarith)]
    exact (hb η ⟨hη.1, hη.2.le⟩ _ (by linarith) 0 (by constructor <;> norm_num) (129/4) (131/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)).2
  rcases hγ.2.eq_or_lt with h | h
  · rw [h]
    exact coarse_two hloc hγ₀.2 hq (by norm_num) (by norm_num) key
  · refine (lintegral_mono fun h => neg_rpow_anti hq ?_).trans (key γ ⟨hγ.1, h⟩)
    refine ENNReal.div_le_div_right (measure_mono (Ioo_subset_Ioo ?_ ?_)) _ <;> linarith

end CriticalFK.P128
