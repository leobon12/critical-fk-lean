import CriticalFK.P25ChordMean
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N4_7Reg
import InteractingSLE.WangWu.BridgeTrace

/-! P25, existence: a field of negative Sobolev regularity whose characters off a thin set are
Gaussian has these characters at every test, also through the set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib IGBlueprint.Lib.N4_7 InteractingSLE.Sobolev InteractingSLE.LocalSets
open IGBlueprint.Lib.N4_5K (gCF)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P25

/-- Tests off a thin set which approximate a given test, for every field of negative regularity. -/
theorem cut_seq {K : Set ℂ} (hK : IsOpen (H \ K)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdim : dimH (H ∩ K) < ENNReal.ofReal (2 - 2 * s)) (Φ : HTest) :
    ∃ ψ : ℕ → HTest, (∀ n, tsupport (ψ n : ℂ → ℝ) ⊆ H \ K) ∧ (∀ n z, |Φ z - ψ n z| ≤ |Φ z|) ∧
      (∀ᵐ z, Tendsto (fun n => ψ n z) atTop (𝓝 (Φ z))) ∧
      ∀ u : HField, NegSob s u → Tendsto (fun n => u (ψ n)) atTop (𝓝 (u Φ)) := by
  set E₀ := closure (H ∩ K) ∩ tsupport Φ with hE₀def
  have hE₀ : IsCompact E₀ := Φ.hasCompactSupport.isCompact.inter_left isClosed_closure
  have hE₀K : E₀ ⊆ H ∩ K := by
    rintro x ⟨hxc, hx⟩
    have hxH : x ∈ H := Φ.tsupport_subset hx
    refine ⟨hxH, ?_⟩
    by_contra hxK
    obtain ⟨y, hy, hyK⟩ := mem_closure_iff.1 hxc _ hK ⟨hxH, hxK⟩
    exact hy.2 hyK.2
  have hH : μH[2 - 2 * s] E₀ = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (s := E₀) (d := (2 - 2 * s).toNNReal)
      (lt_of_le_of_lt (dimH_mono hE₀K) hdim)
    rwa [Real.coe_toNNReal _ (by linarith)] at h
  obtain ⟨C, hC, hcut⟩ := exists_small_cutoff hs0 hs1 hE₀ hH
  have hr : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose v hv hv01 hvO hvC using fun n : ℕ => hcut ((1 / 2) ^ n) (hr n)
  have h1v : ∀ n, ContDiff ℝ ∞ fun x => 1 - v n x := fun n => contDiff_const.sub (hv n)
  refine ⟨fun n => mulTest Φ (h1v n), fun n z hz => ?_, fun n z => ?_, ?_, fun u hu => ?_⟩
  · have hzΦ : z ∈ tsupport Φ := tsupport_mul_subset_left hz
    refine ⟨Φ.tsupport_subset hzΦ, fun hzK => ?_⟩
    obtain ⟨O, hO, hEO, hOv⟩ := hvO n
    have hzO : z ∈ O := hEO ⟨subset_closure ⟨Φ.tsupport_subset hzΦ, hzK⟩, hzΦ⟩
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [hO.mem_nhds hzO] with y hy
    show Φ y * (1 - v n y) = 0
    rw [hOv hy, Pi.one_apply, sub_self, mul_zero]
  · rw [mulTest_apply, show Φ z - Φ z * (1 - v n z) = Φ z * v n z by ring, abs_mul,
      abs_of_nonneg (hv01 n z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv01 n z).2
  · have h1 : ∑' n, l2Sq (v n) ≠ ⊤ := by
      have h2 : ∑' n, l2Sq (v n) ≤ ∑' n : ℕ, C * ENNReal.ofReal ((1 / 2) ^ n) :=
        ENNReal.tsum_le_tsum fun n => le_self_add.trans (hvC n)
      refine ne_top_of_le_ne_top ?_ h2
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top hC ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hr n).le) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    have hm : ∀ n, Measurable fun x => ENNReal.ofReal (v n x ^ 2) := fun n =>
      ((hv n).continuous.measurable.pow_const 2).ennreal_ofReal
    have h2 : ∫⁻ x, ∑' n, ENNReal.ofReal (v n x ^ 2) ≠ ⊤ := by
      rw [lintegral_tsum fun n => (hm n).aemeasurable]; exact h1
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) h2] with z hz
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have h4 : Tendsto (fun n => v n z ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
    have h5 : Tendsto (fun n => v n z) atTop (𝓝 0) := by
      have h6 := (Real.continuous_sqrt.tendsto 0).comp h4
      simpa [Function.comp_def, Real.sqrt_sq (hv01 _ z).1] using h6
    have h7 := (tendsto_const_nhds (x := (1 : ℝ))).sub h5
    simpa using h7.const_mul (Φ z)
  · obtain ⟨CK, hCK, hbd⟩ := hu _ Φ.tsupport_subset Φ.hasCompactSupport.isCompact
    obtain ⟨M, hM⟩ := Φ.continuous.bounded_above_of_compact_support Φ.hasCompactSupport
    obtain ⟨L, hL⟩ := exists_lipschitz_of_contDiff Φ.contDiff Φ.hasCompactSupport
    have hM' : ∀ x, |Φ x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
    set B := ENNReal.ofReal (M ^ 2) + (ENNReal.ofReal (gagConst s))⁻¹ *
      (ENNReal.ofReal (2 * M ^ 2) + ENNReal.ofReal (2 * max 1 (4 * M ^ 2)) * gagJ s L)
    have hB : B ≠ ⊤ := by
      have hc : ENNReal.ofReal (gagConst s) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact gagConst_pos s
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 hc) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gagJ_lt_top hs0 hs1 L).ne⟩)⟩
    set A := (B * C).toReal
    have key : ∀ n, (u Φ - u (mulTest Φ (h1v n))) ^ 2 ≤
        CK * ((2 * Real.pi) ^ 2 * (4 * Real.pi ^ 2) ^ s * (A * (1 / 2) ^ n)) := fun n => by
      have e : ⇑(Φ - mulTest Φ (h1v n) : HTest) = fun x => Φ x * v n x := funext fun x => by
        show Φ x - Φ x * (1 - v n x) = _
        ring
      rw [← map_sub]
      refine N4_7Inv.sq_le_of_sob hs0.le hCK hbd (χ := Φ - mulTest Φ (h1v n)) ?_
        (mul_nonneg ENNReal.toReal_nonneg (hr n).le) ?_
      · rw [e]; exact tsupport_mul_subset_left
      · rw [e, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.mul_ne_top hB hC)]
        calc InteractingSLE.Sobolev.sobolevSq s (fun x => Φ x * v n x) ≤ B * (l2Sq (v n) + gagSq s (v n)) :=
              sobolevSq_mul_le Φ.contDiff Φ.hasCompactSupport (hv n) hM' hL hs0 hs1.le
          _ ≤ B * (C * ENNReal.ofReal ((1 / 2) ^ n)) := by gcongr; exact hvC n
          _ = B * C * ENNReal.ofReal ((1 / 2) ^ n) := by ring
    have h0 : Tendsto (fun n : ℕ => CK * ((2 * Real.pi) ^ 2 * (4 * Real.pi ^ 2) ^ s *
        (A * (1 / 2) ^ n))) atTop (𝓝 0) := by
      have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A).const_mul
          ((2 * Real.pi) ^ 2 * (4 * Real.pi ^ 2) ^ s)).const_mul CK
      simpa using this
    have h1 := squeeze_zero (fun n => sq_nonneg _) key h0
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h3 : Tendsto (fun n => u Φ - u (mulTest Φ (h1v n))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun n => ?_)
      simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    simpa using (tendsto_const_nhds (x := u Φ)).sub h3

/-- The Gaussian character depends continuously on the test. -/
theorem tendsto_gCF {D : Opens ℂ} (hDH : (D : Set ℂ) ⊆ H) (hnull : ∀ᵐ z, z ∈ H → z ∈ D) {m : ℂ → ℝ}
    (hm : Measurable m) {C : ℝ} (hC : ∀ z ∈ D, |m z| ≤ C) (Φ : HTest) (ψ : ℕ → HTest)
    (hle : ∀ n z, |Φ z - ψ n z| ≤ |Φ z|)
    (hlim : ∀ᵐ z, Tendsto (fun n => ψ n z) atTop (𝓝 (Φ z))) :
    Tendsto (fun n => gCF D m (ψ n)) atTop (𝓝 (gCF D m Φ)) := by
  have h1 := (tendsto_green D.isOpen hDH Φ ψ hle (ae_restrict_of_ae hlim)).2
  have h2 : Tendsto (fun n => ∫ z, m z * ψ n z) atTop (𝓝 (∫ z, m z * Φ z)) := by
    have hb : ∀ n z, |ψ n z| ≤ 2 * |Φ z| := fun n z => by
      have h := abs_sub_abs_le_abs_sub (ψ n z) (Φ z)
      rw [abs_sub_comm] at h
      linarith [hle n z]
    refine tendsto_integral_of_dominated_convergence (fun z => C * (2 * |Φ z|))
      (fun n => (hm.mul (ψ n).continuous.measurable).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · exact ((Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).abs.const_mul 2
        ).const_mul C
    · filter_upwards [hnull] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hzH : z ∈ H
      · exact mul_le_mul (hC z (hz hzH)) (hb n z) (abs_nonneg _)
          ((abs_nonneg _).trans (hC z (hz hzH)))
      · have h0 : Φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzH (Φ.tsupport_subset h)
        have h3 : ψ n z = 0 := by
          have := hb n z; rw [h0, abs_zero, mul_zero] at this
          exact abs_nonpos_iff.1 this
        rw [h0, h3]; simp
    · filter_upwards [hlim] with z hz using hz.const_mul _
  unfold gCF
  refine (Complex.continuous_exp.tendsto _).comp ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp h2 |>.const_mul Complex.I).sub
    ((Complex.continuous_ofReal.tendsto _).comp (h1.const_mul _))

/-- **Through the set.** -/
theorem thru {D : Opens ℂ} {K : Set ℂ} (hD : (D : Set ℂ) = H \ K) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hdim : dimH (H ∩ K) < ENNReal.ofReal (2 - 2 * s)) {m : ℂ → ℝ}
    (hm : Measurable m) {C : ℝ} (hC : ∀ z ∈ D, |m z| ≤ C) {μ : Measure HField}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ u ∂μ, NegSob s u)
    (hchar : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ D →
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = gCF D m Φ) (Φ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = gCF D m Φ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := cut_seq (hD ▸ D.isOpen) hs0 hs1 hdim Φ
  have hnull : ∀ᵐ z, z ∈ H → z ∈ D := by
    have h0 : volume (H ∩ K) = 0 := InteractingSLE.volume_eq_zero_of_dimH_lt_two
      (hdim.trans_le (by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        exact ENNReal.ofReal_le_ofReal (by linarith)))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
    rw [← SetLike.mem_coe, hD]
    exact ⟨hzH, fun hK => hz ⟨hzH, hK⟩⟩
  have hDH : (D : Set ℂ) ⊆ H := hD ▸ sdiff_subset
  refine tendsto_nhds_unique (f := fun n => gCF D m (ψ n)) (l := atTop) ?_
    (tendsto_gCF hDH hnull hm hC Φ ψ h2 h3)
  have h5 : ∀ n, gCF D m (ψ n) = ∫ u, Complex.exp (Complex.I * (u (ψ n) : ℂ)) ∂μ := fun n =>
    (hchar (ψ n) (by rw [hD]; exact h1 n)).symm
  simp only [h5]
  have hme : ∀ χ : HTest, Measurable fun u : HField => Complex.exp (Complex.I * (u χ : ℂ)) := fun χ =>
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply χ)))
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hme _).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun u => ?_) ?_
  · rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  · filter_upwards [hμ] with u hu
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (h4 u hu)).const_mul _)

end CriticalFK.P25
