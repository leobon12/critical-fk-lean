import CriticalFK.P443Cont
import CriticalFK.P443Walk
import CriticalFK.P163WeakTransfer
import CriticalFK.F04ExpectationContinuity
import CriticalFK.S08StatementsCauchy

/-! P443: limit of the blended conditioned walks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P443
open CriticalFK.P33

lemma density_tendsto {a : ℕ → ℝ} {a₀ : ℝ} (h0 : 0 < a₀) (ha : Tendsto a atTop (𝓝 a₀))
    {x : ℕ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => S12.cauchyPairDensity (a n) (x n)) atTop
      (𝓝 (S12.cauchyPairDensity a₀ x₀)) := by
  have hc : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => S12.cauchyPairDensity p.1 p.2) (a₀, x₀) := by
    unfold S12.cauchyPairDensity F05.cauchyDensity
    refine ContinuousAt.mul ?_ ?_ <;>
    · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      dsimp only
      positivity
  exact hc.tendsto.comp (ha.prodMk_nhds hx)

lemma measurable_density (a : ℝ) : Measurable (S12.cauchyPairDensity a) := by
  unfold S12.cauchyPairDensity F05.cauchyDensity
  fun_prop

lemma duration_tendsto {P t : ℕ → ℝ} {T : ℝ} (h1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop)
    (hT : 0 < T) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => duration (P n) (S12.stepCount (P n) (t n))) atTop (𝓝 T) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨P₀, H⟩ := eventually_duration (half_pos hε)
  filter_upwards [hP.eventually (eventually_ge_atTop P₀), ht.eventually (lt_mem_nhds hT),
    (Metric.tendsto_nhds.1 ht) _ (half_pos hε)] with n a1 a2 a3
  have a4 := H (P n) a1 (h1 n) (t n) a2.le
  rw [Real.dist_eq] at a3 ⊢
  have := abs_sub_le (duration (P n) (S12.stepCount (P n) (t n))) (t n) T
  linarith

lemma cut_tendsto {P : ℕ → ℝ} {N : ℕ → ℕ} {T δ : ℝ} (hδ1 : δ ≤ 1) (h1 : ∀ n, 1 < P n)
    (hP : Tendsto P atTop atTop) (hd : Tendsto (fun n => duration (P n) (N n)) atTop (𝓝 T)) :
    Tendsto (fun n => duration (P n) (cutStep δ (N n))) atTop (𝓝 ((1 - δ / 2) * T)) := by
  have h2 : Tendsto (fun n => (F05.peelingTime (P n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_peelingTime.comp hP)
  have up := hd.const_mul (1 - δ / 2)
  have lo := up.sub h2
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun n => ?_) fun n => ?_
  · have hT := peelingTime_pos (h1 n)
    have a := (Nat.lt_floor_add_one ((1 - δ / 2) * (N n : ℝ))).le
    change (1 - δ / 2) * (N n / F05.peelingTime (P n)) - (F05.peelingTime (P n))⁻¹ ≤
      (cutStep δ (N n) : ℝ) / F05.peelingTime (P n)
    rw [le_div_iff₀ hT, sub_mul, inv_mul_cancel₀ hT.ne', mul_assoc, div_mul_cancel₀ _ hT.ne']
    change _ ≤ (cutStep δ (N n) : ℝ) + 1 at a
    linarith
  · have hT := peelingTime_pos (h1 n)
    change (cutStep δ (N n) : ℝ) / F05.peelingTime (P n) ≤ (1 - δ / 2) * (N n / F05.peelingTime (P n))
    rw [div_le_iff₀ hT, mul_assoc, div_mul_cancel₀ _ hT.ne']
    exact cutStep_le hδ1 _

/-- The unconditioned walk from zero converges to the raw pair. -/
lemma raw_weak (h : S08.L5_10e) {P : ℕ → ℝ} (h1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop) :
    S03.WeakLimit (fun n => S08.rawSequenceLaw.map (S08.rawSequencePath (P n) 0))
      S08.rawVectorLaw := by
  have hw := h.2.2.2.2.1 P h1 hP (fun _ => 0) 0 tendsto_const_nhds
  have e : S08.translateVector 0 = id := by
    funext p
    refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
    change S08.translateVector 0 p u = p u
    rw [P162.vector_eq_pair, P162.translateVector_eval, zero_add, ← P162.vector_eq_pair]
  rwa [S08.rawLimitLaw, e, Measure.map_id] at hw

lemma raw_continuous (s : ℝ≥0) : ∀ᵐ p ∂S08.rawVectorLaw, ContinuousAt (fun u => p u) s := by
  refine ThickPoints.Ha.ae_map_of_ae P162.measurable_vectorVersion ?_
  filter_upwards [F04.Markov.raw_ae_continuousAt P162.rawCauchy_spec s] with x hx
  have e : (fun u => S08.vectorVersion x u) = fun u => P162.pairVector (x.val u) :=
    funext fun u => version_apply x u
  rw [e]
  exact P162.continuous_pairVector.continuousAt.comp hx

/-- Convergence of the blended conditioned walks. -/
theorem blend_limit {w : ℤ → ℝ} (h : LogTail w) (h5 : S08.L5_10e)
    (hμ : ∀ n, S08.rawSequenceLaw.map (head n) = wordLaw w n)
    {P t : ℕ → ℝ} {z : ℕ → S12.IntegerEndpoint} {T : ℝ≥0} {Z : ℝ × ℝ}
    (h1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop) (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 (T + T : ℝ≥0)))
    (hz : Tendsto (fun n => S12.scaledEndpoint (P n) (z n)) atTop (𝓝 Z))
    {δ : ℝ} (h0 : 0 < δ) (hδ1 : δ ≤ 1) {F : S08.VectorPath → ℝ} (hF : Continuous F) {M : ℝ}
    (hM : ∀ p, |F p| ≤ M) :
    Tendsto (fun n => ∫ p, F (blend (ramp δ) 1
        (P162.pairVector (S12.scaledEndpoint (P n) (z n))) p) ∂pathBridge w (P n) (t n) (z n)) atTop
      (𝓝 (∫ p, F (blend (ramp δ) 1 (P162.pairVector Z) p) ∂P442.bridgeLaw T Z)) := by
  let : PseudoMetricSpace S08.VectorPath := PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (GMCTilings.CadlagPath.edist_le_one x y))
  have := h5.1
  have := P162.rawVector_probability
  set τ : ℝ≥0 := T + T with hτd
  have hτ : 0 < τ := by positivity
  have hτ' : (0 : ℝ) < τ := hτ
  let N : ℕ → ℕ := fun n => S12.stepCount (P n) (t n)
  let d : ℕ → ℝ := fun n => duration (P n) (N n)
  let e : ℕ → ℝ := fun n => duration (P n) (cutStep δ (N n))
  let x : ℕ → ℝ × ℝ := fun n => S12.scaledEndpoint (P n) (z n)
  have hx : Tendsto x atTop (𝓝 Z) := hz
  have hd : Tendsto d atTop (𝓝 τ) := duration_tendsto h1 hP hτ' ht
  have he : Tendsto e atTop (𝓝 ((1 - δ / 2) * τ)) := cut_tendsto hδ1 h1 hP hd
  have hde : Tendsto (fun n => d n - e n) atTop (𝓝 (δ / 2 * τ)) := by
    have := hd.sub he
    rwa [show (τ : ℝ) - (1 - δ / 2) * τ = δ / 2 * τ by ring] at this
  have hq := P442.dens_pos hτ' Z
  have hqx := density_tendsto hτ' hd hx
  let q := S12.cauchyPairDensity τ Z
  let C : ℝ := 1 / (δ / 4 * τ) ^ 2 / (q / 2)
  have hC : 0 < C := by positivity
  let r : ℕ → ℝ × ℝ → ℝ := fun n y =>
    S12.cauchyPairDensity (d n - e n) (x n - y) / S12.cauchyPairDensity (d n) (x n)
  let g : ℕ → ℝ × ℝ → ℝ := fun n y => max 0 (min C (r n y))
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_const.max (measurable_const.min
      (((measurable_density _).comp (measurable_const.sub measurable_id)).div_const _))
  have hgC : ∀ n y, |g n y| ≤ C := fun n y => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hC.le (min_le_left _ _)
  have hlow : δ / 4 * τ < δ / 2 * τ := by nlinarith
  have hgr : ∀ᶠ n in atTop, ∀ y, g n y = r n y := by
    filter_upwards [hde.eventually (lt_mem_nhds hlow), hqx.eventually (lt_mem_nhds (half_lt_self hq)),
      hd.eventually (lt_mem_nhds hτ')] with n a1 a2 a3 y
    have a4 : 0 < d n - e n := lt_trans (by positivity) a1
    have b1 : 0 ≤ r n y := div_nonneg (P442.dens_pos a4 _).le (P442.dens_pos a3 _).le
    have b2 : r n y ≤ C :=
      div_le_div₀ (by positivity) (pairDensity_le (by positivity) a1.le _) (by positivity) a2.le
    change max 0 (min C (r n y)) = r n y
    rw [min_eq_right b2, max_eq_right b1]
  have hWC : ∀ y, weight τ Z δ y ≤ C := fun y =>
    div_le_div₀ (by positivity) (pairDensity_le (by positivity) hlow.le _) (by positivity)
      (half_le_self hq.le)
  -- limit of the unconditioned expectations
  have hc0 : (cutTime δ τ : ℝ) = (1 - δ / 2) * τ := coe_cutTime hδ1 τ
  have hW : Measurable fun p : S08.VectorPath => weight τ Z δ (S08.vectorEval p (cutTime δ τ)) :=
    (continuous_weight hτ' Z h0).measurable.comp (P33.measurable_vectorEval _)
  have he' : Tendsto (fun n => (e n).toNNReal) atTop (𝓝 (cutTime δ τ)) := by
    have := (continuous_real_toNNReal.tendsto _).comp he
    rwa [← hc0, Real.toNNReal_coe] at this
  have hd' : Tendsto (fun n => (d n).toNNReal) atTop (𝓝 τ) := by
    have := (continuous_real_toNNReal.tendsto _).comp hd
    rwa [Real.toNNReal_coe] at this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (GMCTilings.stepPath 1 fun _ => 0))
  have hprob : ∀ n, IsProbabilityMeasure (S08.rawSequenceLaw.map (S08.rawSequencePath (P n) 0)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff
      (P162.measurable_rawSequencePath _ _).aemeasurable).2 inferInstance
  have main := P163.weak_bounded_varying (raw_weak h5 h1 hP)
    (f := fun n p => g n (S08.vectorEval p (e n).toNNReal) *
      F (blend (ramp δ) (d n).toNNReal (P162.pairVector (x n)) p))
    (g := fun p => weight τ Z δ (S08.vectorEval p (cutTime δ τ)) *
      F (blend (ramp δ) τ (P162.pairVector Z) p))
    (fun n => ((hgm n).comp (P33.measurable_vectorEval _)).mul
      (hF.measurable.comp (measurable_blend _ _ _)))
    (hW.mul (hF.measurable.comp (measurable_blend _ _ _))) (C * M)
    (fun n p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgC _ _) (hM _) (abs_nonneg _) hC.le) (by
    filter_upwards [raw_continuous (cutTime δ τ)] with p hp
    intro y hy
    refine Tendsto.mul ?_ ((hF.tendsto _).comp (tendsto_blend (ramp_nonneg δ) (ramp_le_one δ)
      (by positivity) (ramp_lipschitz h0) hy hτ hd'
      ((P162.continuous_pairVector.tendsto Z).comp hx)))
    have b1 := tendsto_eval hy he' hp
    have hcE : Continuous (fun v : E2 => (v 0, v 1)) := by fun_prop
    have b2 : Tendsto (fun n => S08.vectorEval (y n) (e n).toNNReal) atTop
        (𝓝 (S08.vectorEval p (cutTime δ τ))) := (hcE.tendsto _).comp b1
    have b3 : Tendsto (fun n => r n (S08.vectorEval (y n) (e n).toNNReal)) atTop
        (𝓝 (weight τ Z δ (S08.vectorEval p (cutTime δ τ)))) :=
      (density_tendsto (by positivity) hde (hx.sub b2)).div hqx hq.ne'
    refine b3.congr' ?_
    filter_upwards [hgr] with n hn
    exact (hn _).symm)
  rw [blend_integral h0 hδ1 hT Z hF.measurable]
  -- the exact change of measure
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨P₀, HP⟩ := prefix_likelihood_limit h (a := τ / 2) (A := 2 * τ) (by positivity)
    (by linarith) (isCompact_closedBall Z 1) (δ := δ / 2) (by positivity)
    (ε := ε / (2 * (M + 1))) (by positivity)
  obtain ⟨c, P₁, hc, G⟩ := joint_mass_ge h (a := τ / 2) (A := 2 * τ) (by positivity)
    (by linarith) (isCompact_closedBall Z 1)
  filter_upwards [(Metric.tendsto_nhds.1 main) _ (half_pos hε), hgr,
    hP.eventually (eventually_ge_atTop P₀), hP.eventually (eventually_ge_atTop P₁),
    hd.eventually (lt_mem_nhds (half_lt_self hτ')),
    hd.eventually (gt_mem_nhds (show (τ : ℝ) < 2 * τ by linarith)),
    hx.eventually (Metric.closedBall_mem_nhds Z one_pos)] with n c1 c2 c3 c4 c5 c6 c7
  have hP0 : 0 < P n := by linarith [h1 n]
  have hN : 0 < N n := by
    rcases Nat.eq_zero_or_pos (N n) with h00 | h00
    · exfalso
      have : d n = 0 := by simp [d, h00, duration]
      rw [this] at c5; linarith
    · exact h00
  have hmass : 0 < endMass w (N n) (z n) :=
    (show 0 < c / P n ^ 2 by positivity).trans_le (G (P n) c4 (h1 n) (N n) ⟨c5.le, c6.le⟩ (z n) c7)
  have key := walk_transfer h hμ h0 hδ1 (h1 n) hN hmass (P162.pairVector (x n)) hF.measurable hM
    (hgm n) (hgC n) (ε := ε / (2 * (M + 1))) (fun y => by
      rw [c2]
      exact (HP (P n) c3 (h1 n) (N n) ⟨c5.le, c6.le⟩ _ (cutStep_le hδ1 _) (z n) c7 y).le)
  have hsmall : ε / (2 * (M + 1)) * M ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [Real.dist_eq] at c1 ⊢
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (key.trans hsmall) c1).trans_eq (add_halves ε))

end CriticalFK.P443
