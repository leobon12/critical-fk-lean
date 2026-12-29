import CriticalFK.P603Disk

/-! P603, the free field on the punctured disk: radial Brownian motion plus lateral field; Gaussian fields in conformal charts; rotations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.S03F1 MoT.S03F3 CriticalFK.S49

/-! ## Gaussian fields in a chart -/

/-- A Gaussian field read in a conformal chart, without the term `Q log|f'|`. -/
theorem comp_gauss {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}
    (hh : IsGauss U K P h) : IsGauss V K' P fun ω => comp V f (h ω) := by
  refine ⟨hh.prob, (measurable_comp hf).comp_aemeasurable hh.meas, fun φ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have e (ω : Ω) : comp V f (h ω) φ = h ω ψ := by
    unfold comp
    rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
    simp
  have hp := fun g : ℂ → ℝ => hψ.integral hf.diff hf.inj hf.maps g
  simp only [e]
  rw [hh.char ψ]
  congr 1
  have b2 : ∀ z, ∫ w, K z w * ψ z * ψ w = (∫ w, K z (f w) * φ w) * ψ z := fun z => by
    rw [hp fun w => K z w * ψ z, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  unfold pair
  simp only [b2]
  rw [hp fun z => ∫ w, K z (f w) * φ w]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume z] with w hw
  by_cases hz : z ∈ points V
  · by_cases hw' : w ∈ points V
    · rw [hk z hz w hw' hw.symm]; ring
    · rw [test_off φ hw']; ring
  · rw [test_off φ hz]; ring

theorem comp_law {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) {μ : Measure (Fld U)} (hμ : IsGaussField U K μ) :
    IsGaussField V K' (μ.map (comp V f)) := by
  have := hμ.1
  exact (isGauss_iff_law (measurable_comp hf).aemeasurable).1 (comp_gauss hf hk (isGauss_id.2 hμ))

theorem gauss_unique {U : Window} {K : ℂ → ℂ → ℝ} {μ ν : Measure (Fld U)} (h : IsGaussField U K μ) (h' : IsGaussField U K ν) : μ = ν := by
  have := h.1
  have := h'.1
  exact fld_law_ext fun φ => by rw [h.2 φ, h'.2 φ]

/-! ## The radial part -/

/-- The radial field of a path in the time `-log|u|`. -/
def radF (b : MoT.HalfPath) (u : ℂ) : ℝ := b (-Real.log ‖u‖).toNNReal

theorem cont_logp : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) :=
  continuous_norm.continuousOn.log fun _ hu => (mem_p.1 hu).1.ne'

theorem cont_radF (b : MoT.HalfPath) : ContinuousOn (radF b) (points pWin) :=
  b.continuous.comp_continuousOn (continuous_real_toNNReal.comp_continuousOn cont_logp.neg)

def radP (b : MoT.HalfPath) : PField := regular pWin (radF b)

theorem radP_apply (b : MoT.HalfPath) (φ : Test pWin) : radP b φ = ∫ z, radF b z * φ z :=
  MoT.S03S2.reg_apply (MoT.S03S2.loc_cont (cont_radF b)) φ

theorem measurable_radP : Measurable radP := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [radP_apply]
  have h : Measurable fun p : MoT.HalfPath × ℂ => radF p.1 p.2 * φ p.2 := by
    have h1 : Measurable fun p : MoT.HalfPath × ℂ => p.1 (-Real.log ‖p.2‖).toNNReal :=
      (continuous_eval : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2).measurable.comp
        (measurable_fst.prodMk (Real.measurable_log.comp measurable_snd.norm).neg.real_toNNReal)
    exact h1.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem covB_neg {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) : covB 1 s t = -max s t := by
  unfold covB
  rw [abs_of_nonpos hs, abs_of_nonpos ht]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

theorem char_radP (φ : Test pWin) : ∫ b, cis (radP b φ) ∂MoT.wiener =
    charGaussian 0 (pair (fun z w => covB 1 (Real.log ‖z‖) (Real.log ‖w‖)) φ φ) := by
  have H := gpath_rad (v := 1) zero_le_one
  obtain ⟨M, R, hR⟩ := test_bdf φ
  have h1 := H.char_int (ν := (volume : Measure ℂ)) measurable_logn hR.meas hR.log_int
  have hm : Measurable fun X : C(ℝ, ℝ) => cis (∫ z, X (Real.log ‖z‖) * φ z) := by
    refine continuous_cis.measurable.comp ?_
    have h : Measurable fun p : C(ℝ, ℝ) × ℂ => p.1 (Real.log ‖p.2‖) * φ p.2 :=
      (measurable_evalP.comp (measurable_fst.prodMk (measurable_logn.comp measurable_snd))).mul (φ.continuous.measurable.comp measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  unfold radLaw at h1
  rw [integral_map (measurable_radPath 1).aemeasurable hm.aestronglyMeasurable] at h1
  have p2 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided MoT.wiener :=
    (measurePreserving_snd (μ := MoT.wiener) (ν := MoT.wiener)).comp twoSided_pair
  have h0 : ∀ᵐ w : MoT.HalfPath ∂MoT.wiener, w 0 = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have mr : Measurable fun b => cis (radP b φ) := continuous_cis.measurable.comp ((measurable_eval φ).comp measurable_radP)
  rw [← p2.map_eq, integral_map p2.measurable.aemeasurable mr.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [p2.quasiMeasurePreserving.ae h0] with b hb
  rw [radP_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : z ∈ points pWin
  · have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (mem_p.1 hz).2.le
    congr 1
    show b.2.1 0 (-Real.log ‖z‖).toNNReal = √1 * ((b.1 (Real.log ‖z‖).toNNReal - b.1 0) + (b.2.1 0 (-Real.log ‖z‖).toNNReal - b.2.1 0 0))
    rw [hb, Real.toNNReal_of_nonpos hl, Real.sqrt_one]; ring
  · rw [test_off φ hz, mul_zero, mul_zero]

/-! ## The free field -/

/-- Radial and lateral part together. -/
def glue (p : MoT.HalfPath × PField) : PField := p.2 + radP p.1

theorem measurable_glue : Measurable glue := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((measurable_eval φ).comp measurable_snd).add ((measurable_eval φ).comp (measurable_radP.comp measurable_fst))

/-- The free field on the punctured disk with free boundary and mean zero on the circle. -/
def freeP : Measure PField := (MoT.wiener.prod halfLat).map glue

instance : IsProbabilityMeasure freeP := by unfold freeP; infer_instance

theorem ker_covB : Ker pWin fun z w => covB 1 (Real.log ‖z‖) (Real.log ‖w‖) := by
  refine ⟨fun z w => by unfold covB; rw [abs_sub_comm]; ring, fun φ ψ => ?_⟩
  have hc : ContinuousOn (fun p : ℂ × ℂ => covB 1 (Real.log ‖p.1‖) (Real.log ‖p.2‖)) (points pWin ×ˢ points pWin) := by
    have a := cont_logp.comp (continuousOn_fst (s := points pWin ×ˢ points pWin)) fun _ h => h.1
    have b := cont_logp.comp (continuousOn_snd (s := points pWin ×ˢ points pWin)) fun _ h => h.2
    exact ((a.abs.add b.abs).sub (a.sub b).abs).const_mul _
  have hk : IsCompact (tsupport φ ×ˢ tsupport ψ) := φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1
    ((((hc.mono (prod_mono φ.tsupport_subset ψ.tsupport_subset)).mul (φ.continuous.comp continuous_fst).continuousOn).mul
      (ψ.continuous.comp continuous_snd).continuousOn).integrableOn_compact hk)
  by_contra h
  rcases not_and_or.1 h with h | h
  · exact hp (by simp only [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_mul])
  · exact hp (by simp only [image_eq_zero_of_notMem_tsupport h, mul_zero])

theorem ker_latD : Ker pWin latD := by
  have h1 := Ker.mono (V := pWin) le_top (MoT.S03J1.ker_latC (⊤ : Window))
  have e : latD = fun z w => latC z w + mixK z w := by funext z w; unfold latD latC mixK; ring
  rw [e]
  refine ⟨fun z w => by rw [h1.symm, ker_mix.symm], fun φ ψ => ((h1.int φ ψ).add (ker_mix.int φ ψ)).congr
    (Eventually.of_forall fun p => ?_)⟩
  simp only [Pi.add_apply]; ring

theorem gauss_free : IsGaussField pWin kerD freeP := by
  have : IsProbabilityMeasure (MoT.wiener.prod halfLat) := inferInstance
  refine (isGauss_iff_law measurable_glue.aemeasurable).1 ⟨this, measurable_glue.aemeasurable, fun φ => ?_⟩
  have e1 : ∀ p : MoT.HalfPath × PField, cis (glue p φ) = cis (radP p.1 φ) * cis (p.2 φ) := fun p => by
    rw [← cis_add, add_comm]; rfl
  simp only [e1]
  rw [integral_prod_mul (fun b => cis (radP b φ)) (fun Y : PField => cis (Y φ)), char_radP, gauss_halfLat.2 φ, charGaussian_mul]
  congr 1
  refine (pair_add_ker ker_covB ker_latD (Eventually.of_forall fun p h1 h2 => ?_) φ φ).symm
  have a := mem_p.1 h1
  have b := mem_p.1 h2
  rw [covB_neg (Real.log_nonpos a.1.le a.2.le) (Real.log_nonpos b.1.le b.2.le)]
  have hm : Real.log (max ‖p.1‖ ‖p.2‖) = max (Real.log ‖p.1‖) (Real.log ‖p.2‖) := by
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log a.1 h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log b.1 h)]
  unfold latD kerD
  rw [hm]; ring

/-! ## Rotations -/

theorem conf_rot {c : ℂ} (hc : ‖c‖ = 1) : Conf (fun u => c * u) pWin pWin := by
  have h0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc]; exact one_pos)
  refine ⟨(differentiable_id.const_mul c).differentiableOn, fun _ _ _ _ h => mul_left_cancel₀ h0 h, fun u hu => ?_⟩
  rw [mem_p] at hu ⊢
  simpa [norm_mul, hc] using hu

theorem kerD_rot {c : ℂ} (hc : ‖c‖ = 1) (z w : ℂ) : kerD (c * z) (c * w) = kerD z w := by
  have h : c * star c = 1 := by
    have := Complex.mul_conj c
    rw [Complex.normSq_eq_norm_sq, hc] at this
    simpa using this
  unfold kerD
  rw [← mul_sub, norm_mul, hc, one_mul, star_mul, show c * z * (star w * star c) = (c * star c) * (z * star w) by ring, h, one_mul]

theorem mp_rot {c : ℂ} (hc : ‖c‖ = 1) : MeasurePreserving (comp pWin fun u => c * u) freeP freeP :=
  ⟨measurable_comp (conf_rot hc), gauss_unique (comp_law (conf_rot hc) (fun z _ w _ _ => kerD_rot hc z w) gauss_free) gauss_free⟩

end CriticalFK.P603
