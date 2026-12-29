import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N5_3FinSplit
import IGBlueprint.S04Path

/-! P210 (Lemma 6.5): a Gaussian identity which holds for the tests off a thin set holds for all
tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ContDiff
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Sobolev InteractingSLE.LocalSets
open IGBlueprint.Lib.N4_5K (gCF)
open QuantumZipper.Thm11Asm (covVec)

/-- Tests cut off near a thin set. -/
theorem cuts {E : Set ℂ} (hE : closure E ∩ H ⊆ E) (hdim : dimH E < ENNReal.ofReal (2 - 2 * (1 / 8))) (φ : HTest) :
    ∃ χ : ℕ → HTest, (∀ k, tsupport (χ k) ⊆ tsupport φ) ∧ (∀ k, Disjoint (tsupport (χ k)) E) ∧
      Tendsto (fun k => ∫ z, (φ z - χ k z) ^ 2) atTop (𝓝 0) ∧
      ∀ T : HField, NegSobolev (1 / 8) T → Tendsto (fun k => T (χ k)) atTop (𝓝 (T φ)) := by
  set K₀ := tsupport φ with hK₀def
  have hK₀ : IsCompact K₀ := φ.hasCompactSupport
  have hK₀U : K₀ ⊆ points hWin := φ.tsupport_subset
  set E₀ := E ∩ K₀
  have hE₀eq : E₀ = closure E ∩ K₀ := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) fun x hx => ⟨?_, hx.2⟩
    exact hE ⟨hx.1, hK₀U hx.2⟩
  have hE₀ : IsCompact E₀ := by rw [hE₀eq]; exact hK₀.inter_left isClosed_closure
  have hs0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hs1 : (1 : ℝ) / 8 < 1 := by norm_num
  have hH : μH[2 - 2 * (1 / 8 : ℝ)] E₀ = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (s := E₀) (d := (2 - 2 * (1 / 8) : ℝ).toNNReal)
      (lt_of_le_of_lt (dimH_mono inter_subset_left) hdim)
    rwa [Real.coe_toNNReal _ (by norm_num)] at h
  obtain ⟨C, hC, hcut⟩ := exists_small_cutoff hs0 hs1 hE₀ hH
  obtain ⟨ζ, -, hζ1⟩ := exists_cutoff_testOn hK₀ hK₀U
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨L, hL⟩ := exists_lipschitz_of_contDiff φ.contDiff φ.hasCompactSupport
  have hM' : ∀ x, |φ x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
  set B := ENNReal.ofReal (M ^ 2) + (ENNReal.ofReal (gagConst (1 / 8)))⁻¹ * (ENNReal.ofReal (2 * M ^ 2) +
    ENNReal.ofReal (2 * max 1 (4 * M ^ 2)) * gagJ (1 / 8) L)
  have hB : B ≠ ⊤ := by
    have hc : ENNReal.ofReal (gagConst (1 / 8)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact gagConst_pos _
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hc) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gagJ_lt_top hs0 hs1 L).ne⟩)⟩
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose v hv hv01 hO hvC using fun k => hcut _ (hδ k)
  have hψ : ∀ k, ContDiff ℝ ∞ (fun x => φ x * v k x) := fun k => φ.contDiff.mul (hv k)
  let ρ : ℕ → HTest := fun k => mulTest ζ (hψ k)
  have hρ : ∀ k x, ρ k x = φ x * v k x := by
    intro k x
    rw [mulTest_apply]
    by_cases hx : x ∈ K₀
    · rw [hζ1 hx, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx]; ring
  have hχ : ∀ k x, (φ - ρ k) x = φ x - φ x * v k x := fun k x => by rw [← hρ]; rfl
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub : ∀ k, tsupport (φ - ρ k : HTest) ⊆ K₀ := fun k =>
    closure_minimal (fun y hy => by
      by_contra h
      apply hy
      show (φ - ρ k) y = 0
      rw [hχ, image_eq_zero_of_notMem_tsupport h]; ring) (isClosed_tsupport _)
  have hfin : ∀ D : ℝ≥0∞, D ≠ ⊤ → Tendsto (fun k : ℕ => D * ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := fun D hD => by
    have h1 := ENNReal.Tendsto.const_mul (a := D) (ENNReal.tendsto_ofReal hlim) (Or.inr hD)
    simpa using h1
  have hsq : ∀ {a : ℕ → ℝ} {D : ℝ≥0∞}, (∀ k, 0 ≤ a k) → D ≠ ⊤ →
      (∀ k, ENNReal.ofReal (a k) ≤ D * ENNReal.ofReal (1 / ((k : ℝ) + 1))) → Tendsto a atTop (𝓝 0) := fun {a D} ha hD h => by
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfin D hD) (fun k => bot_le) h
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    exact (h2.congr fun k => ENNReal.toReal_ofReal (ha k))
  refine ⟨fun k => φ - ρ k, hsub, fun k => ?_, ?_, fun T hT => ?_⟩
  · obtain ⟨O, hO, hE₀O, hvO⟩ := hO k
    refine Set.disjoint_left.2 fun x hx hxE => ?_
    have hxO : x ∈ O := hE₀O ⟨hxE, hsub k hx⟩
    have hzero : ⇑(φ - ρ k) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      rw [hχ, hvO hy, Pi.one_apply, Pi.zero_apply]; ring
    exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hx
  · refine hsq (D := ENNReal.ofReal (M ^ 2) * C) (fun k => integral_nonneg fun _ => sq_nonneg _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) fun k => ?_
    have e1 : (fun z => (φ z - (φ - ρ k) z) ^ 2) = fun z => (φ z * v k z) ^ 2 := by funext z; rw [hχ]; ring
    rw [e1]
    have hc : Continuous fun z => (φ z * v k z) ^ 2 := (hψ k).continuous.pow 2
    have hcs : HasCompactSupport fun z => (φ z * v k z) ^ 2 := φ.hasCompactSupport.mono fun z hz h => hz (by simp [h])
    rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs) (ae_of_all _ fun _ => sq_nonneg _)]
    calc ∫⁻ z, ENNReal.ofReal ((φ z * v k z) ^ 2) ≤ ∫⁻ z, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (v k z ^ 2) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' z) 2
      _ = ENNReal.ofReal (M ^ 2) * l2Sq (v k) := by
          have hvm : Measurable fun z => ENNReal.ofReal (v k z ^ 2) := ENNReal.measurable_ofReal.comp ((hv k).continuous.pow 2).measurable
          exact lintegral_const_mul _ hvm
      _ ≤ ENNReal.ofReal (M ^ 2) * (C * ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
          gcongr
          exact le_self_add.trans (hvC k)
      _ = _ := by ring
  · obtain ⟨CK, hCK, hbd⟩ := hT K₀ hK₀U hK₀
    set A := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ (1 / 8 : ℝ))
    have hsup : ∀ k, tsupport (ρ k) ⊆ K₀ := fun k => by
      rw [show (⇑(ρ k) : ℂ → ℝ) = fun x => φ x * v k x from funext (hρ k)]; exact tsupport_mul_subset_left
    have h1 : Tendsto (fun k => T (ρ k) ^ 2) atTop (𝓝 0) := by
      refine hsq (D := ENNReal.ofReal CK * A * B * C) (fun k => sq_nonneg _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top) hB) hC) fun k => ?_
      calc ENNReal.ofReal (T (ρ k) ^ 2) ≤ ENNReal.ofReal (CK * N4_7.sobIG (1 / 8) (ρ k)) :=
            ENNReal.ofReal_le_ofReal (hbd (ρ k) (hsup k))
        _ = ENNReal.ofReal CK * ENNReal.ofReal (N4_7.sobIG (1 / 8) (fun x => φ x * v k x)) := by
            rw [ENNReal.ofReal_mul hCK.le, show (⇑(ρ k) : ℂ → ℝ) = fun x => φ x * v k x from funext (hρ k)]
        _ ≤ ENNReal.ofReal CK * (A * InteractingSLE.Sobolev.sobolevSq (1 / 8) (fun x => φ x * v k x)) := by
            gcongr
            exact N4_7.sobIG_le (hψ k) φ.hasCompactSupport.mul_right hs0.le
        _ ≤ ENNReal.ofReal CK * (A * (B * (l2Sq (v k) + gagSq (1 / 8) (v k)))) := by
            gcongr
            exact sobolevSq_mul_le φ.contDiff φ.hasCompactSupport (hv k) hM' hL hs0 hs1.le
        _ ≤ ENNReal.ofReal CK * (A * (B * (C * ENNReal.ofReal (1 / ((k : ℝ) + 1))))) := by gcongr; exact hvC k
        _ = _ := by ring
    have h2 : Tendsto (fun k => T (ρ k)) atTop (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.tendsto _).comp h1
      simp only [Real.sqrt_zero] at h3
      exact tendsto_zero_iff_abs_tendsto_zero _ |>.2 (h3.congr fun k => Real.sqrt_sq_eq_abs _)
    have h3 := (tendsto_const_nhds (x := T φ)).sub h2
    rw [sub_zero] at h3
    exact h3.congr fun k => (map_sub T φ (ρ k)).symm

/-- The Green variance is continuous for the `L²` norm on a fixed support. -/
theorem cov_tendsto {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {φ : HTest} {χ : ℕ → HTest} (hs : ∀ k, tsupport (χ k) ⊆ tsupport φ)
    (h : Tendsto (fun k => ∫ z, (φ z - χ k z) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => greenCov V (χ k) (χ k)) atTop (𝓝 (greenCov V φ φ)) := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  obtain ⟨C, hC, hb⟩ := N4_1Field.cov_le_sq r
  have h1 : Tendsto (fun k => ‖covVec V (χ k) - covVec V φ‖) atTop (𝓝 0) := by
    have h2 : ∀ k, ‖covVec V (χ k) - covVec V φ‖ ^ 2 ≤ C * ∫ z, (φ z - χ k z) ^ 2 := fun k => by
      rw [norm_sub_rev, ← covVec_sub hV hVH, ← LocalExt.zeroGFFTestCov_self_eq_norm_sq hV hVH]
      have hsp : Function.support (φ - χ k : HTest) ⊆ Metric.ball 0 r := fun z hz => by
        by_contra hn
        have a1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hn (hr h)
        have a2 : χ k z = 0 := image_eq_zero_of_notMem_tsupport fun h => hn (hr (hs k h))
        exact hz (show φ z - χ k z = 0 by rw [a1, a2, sub_zero])
      refine (hb V hV hVH (φ - χ k) hsp).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact setIntegral_le_integral (N4_1Field.integrable_sq (φ - χ k).continuous (φ - χ k).hasCompactSupport) (ae_of_all _ fun _ => sq_nonneg _)
    have h3 : Tendsto (fun k => ‖covVec V (χ k) - covVec V φ‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) h2 ?_
      simpa using h.const_mul C
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simp only [Real.sqrt_zero] at h4
    exact h4.congr fun k => Real.sqrt_sq (norm_nonneg _)
  have h5 := (tendsto_iff_norm_sub_tendsto_zero.2 h1).norm.pow 2
  refine (h5.congr fun k => ?_).trans (le_of_eq ?_)
  · exact (LocalExt.zeroGFFTestCov_self_eq_norm_sq hV hVH _).symm
  · rw [← LocalExt.zeroGFFTestCov_self_eq_norm_sq hV hVH]

/-- The mean of a bounded function is continuous for the `L²` norm on a fixed support. -/
theorem mean_tendsto {m : ℂ → ℝ} (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ z, |m z| ≤ B) {φ : HTest} {χ : ℕ → HTest}
    (hs : ∀ k, tsupport (χ k) ⊆ tsupport φ) (h : Tendsto (fun k => ∫ z, (φ z - χ k z) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, m z * χ k z) atTop (𝓝 (∫ z, m z * φ z)) := by
  have hint : ∀ ψ : HTest, Integrable fun z => m z * ψ z := fun ψ =>
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).bdd_mul hm (c := B) (ae_of_all _ fun z => by simpa using hB z)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hfin : volume (tsupport φ) ≠ ⊤ := φ.hasCompactSupport.isCompact.measure_ne_top
  set c := (volume (tsupport φ)).toReal with hc
  have key : ∀ k, |∫ z, m z * χ k z - m z * φ z| ≤ B * (Real.sqrt c * Real.sqrt (∫ z, (φ z - χ k z) ^ 2)) := fun k => by
    let g : ℂ → ℝ := (tsupport φ).indicator fun _ => 1
    have hg : MemLp g 2 volume := memLp_indicator_const 2 (isClosed_tsupport _).measurableSet 1 (Or.inr hfin)
    have hd : MemLp (fun z => |φ z - χ k z|) 2 volume :=
      ((φ - χ k).continuous.memLp_of_hasCompactSupport (φ - χ k).hasCompactSupport).norm
    have h1 : |∫ z, m z * χ k z - m z * φ z| ≤ ∫ z, B * (g z * |φ z - χ k z|) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hg.integrable_mul hd).const_mul B) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
      refine mul_le_mul (hB z) ?_ (abs_nonneg _) hB0
      by_cases hz : z ∈ tsupport φ
      · simp [g, hz]
      · have a1 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        have a2 : χ k z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hs k h)
        simp [a1, a2]
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (f := g) (g := fun z => |φ z - χ k z|) (ae_of_all _ fun z => by simp only [g, indicator]; positivity) (ae_of_all _ fun z => abs_nonneg _)
      (by simpa using hg) (by simpa using hd)
    refine h2.trans (le_of_eq ?_)
    have e1 : ∫ z, g z ^ (2 : ℝ) = c := by
      have : (fun z => g z ^ (2 : ℝ)) = (tsupport φ).indicator fun _ => 1 := by
        funext z; by_cases hz : z ∈ tsupport φ <;> simp [g, hz]
      rw [this, integral_indicator (isClosed_tsupport _).measurableSet]; simp [hc, Measure.real]
    have e2 : ∫ z, |φ z - χ k z| ^ (2 : ℝ) = ∫ z, (φ z - χ k z) ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show |φ z - χ k z| ^ (2 : ℝ) = _
      rw [Real.rpow_two, sq_abs]
    rw [e1, e2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (?_ : Tendsto (fun k => B * (Real.sqrt c * Real.sqrt (∫ z, (φ z - χ k z) ^ 2))) atTop (𝓝 0))
  · rw [Real.dist_eq, ← integral_sub (hint _) (hint _)]; exact key k
  · have h4 := (Real.continuous_sqrt.tendsto _).comp h
    simp only [Real.sqrt_zero] at h4
    simpa using (h4.const_mul (Real.sqrt c)).const_mul B

/-- **From the tests off a thin set to all tests.** -/
theorem gauss_all {P : Measure HField} [IsProbabilityMeasure P] (hN : ∀ᵐ h ∂P, NegSobolev (1 / 8) h) {W : Window} (hW : (W : Set ℂ) ⊆ H)
    (hdim : dimH (H \ (W : Set ℂ)) < ENNReal.ofReal (2 - 2 * (1 / 8))) {m : ℂ → ℝ} (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ z, |m z| ≤ B)
    (h : ∀ φ : HTest, tsupport φ ⊆ W → ∫ T, Complex.exp (Complex.I * (T φ : ℂ)) ∂P = gCF W m φ) (φ : HTest) :
    ∫ T, Complex.exp (Complex.I * (T φ : ℂ)) ∂P = gCF W m φ := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := cuts (E := H \ (W : Set ℂ)) (by
    rintro z ⟨hz, hzH⟩
    refine ⟨hzH, fun hzW => ?_⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hz _ W.isOpen hzW
    exact hy'.2 hy) hdim φ
  have h5 : Tendsto (fun k => ∫ T, Complex.exp (Complex.I * (T (χ k) : ℂ)) ∂P) atTop (𝓝 (∫ T, Complex.exp (Complex.I * (T φ : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_) (integrable_const _) (fun k => ae_of_all _ fun T => ?_) ?_
    · exact (Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp (N25_2.measurable_eval (χ k))).const_mul _)).aestronglyMeasurable
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hN] with T hT
      exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp (h4 T hT)).const_mul _)
  have h6 : Tendsto (fun k => gCF W m (χ k)) atTop (𝓝 (gCF W m φ)) := by
    have a := mean_tendsto hm hB h1 h3
    have b := cov_tendsto W.isOpen hW h1 h3
    unfold gCF
    exact (Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp a).const_mul _).sub
      ((Complex.continuous_ofReal.tendsto _).comp (b.const_mul _)))
  refine tendsto_nhds_unique h5 (h6.congr fun k => (h (χ k) fun z hz => ?_).symm)
  by_contra hn
  exact Set.disjoint_left.1 (h2 k) hz ⟨(χ k).tsupport_subset hz, hn⟩

end CriticalFK.P210
