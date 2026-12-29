import CriticalFK.P223Edge
import CriticalFK.P201Good

/-! P223: almost surely no cell of a two-valued set contains a set which touches the rim. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric QuantumZipper
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10

theorem norm_charG_sub (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v - cis m‖ ≤ v := by
  have e : charGaussian m v - cis m = cis m * ((Real.exp (-(v / 2)) - 1 : ℝ) : ℂ) := by
    unfold charGaussian cis
    rw [show Complex.I * (m : ℂ) - (v : ℂ) / 2 = (m : ℂ) * Complex.I + ((-(v / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    push_cast; ring
  rw [e, norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 (show -(v / 2) ≤ 0 by linarith)])]
  linarith [Real.add_one_le_exp (-(v / 2))]

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_one_sub_cis_sq (x : ℝ) : ‖1 - cis x‖ ^ 2 = 2 * (1 - (cis x).re) := by
  have h1 : (cis x).re = Real.cos x := by unfold cis; exact Complex.exp_ofReal_mul_I_re x
  have h2 : (cis x).im = Real.sin x := by unfold cis; exact Complex.exp_ofReal_mul_I_im x
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h1, h2, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

variable {U : Window} {K : Set ℂ} {m a b : ℝ} {F : Fld U → Layer}

/-- The character of a test with small variance is almost the one of its mean, on every event. -/
theorem char_near (hU : ZBAdmissible U) (φ : Test U) {c v : ℝ} (hc : m * ∫ z, φ z = c)
    (hv : greenCov (points U) φ φ ≤ v) {E : Set (Fld U)} (hE : MeasurableSet E) :
    ‖(∫ T in E, cis (T φ) ∂gffLaw U fun _ => m) - ((gffLaw U fun _ => m).real E : ℂ) * cis c‖ ≤ Real.sqrt (2 * v) := by
  have hP := P202.isProbability_gff hU m
  set P := gffLaw U fun _ => m
  have hv0 : 0 ≤ greenCov (points U) φ φ := Lib.N26_1Fin.greenCov_nonneg hU le_rfl φ
  have mc : Measurable fun T : Fld U => cis (T φ) := P212.meas_char φ
  have i0 : Integrable (fun T : Fld U => cis (T φ)) P :=
    Integrable.of_bound mc.aestronglyMeasurable 1 (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  -- the centered variable
  set X : Fld U → ℂ := fun T => 1 - cis (T φ - c)
  have eX : ∀ T, cis (T φ) - cis c = -(cis c * X T) := fun T => by
    show _ = -(cis c * (1 - cis (T φ - c)))
    have : cis (T φ) = cis c * cis (T φ - c) := by rw [← cis_add]; ring_nf
    rw [this]; ring
  have mX : Measurable X := measurable_const.sub (P211.meas_cis.comp ((measurable_distOn_apply φ).sub_const c))
  have bX : ∀ T, ‖X T‖ ≤ 2 := fun T => (norm_sub_le _ _).trans (by
    rw [norm_one, Lib.N27_1Fin.norm_cis_one]; norm_num)
  have iX : Integrable X P := Integrable.of_bound mX.aestronglyMeasurable 2 (ae_of_all _ bX)
  have h1 : ∫ T, X T ∂P = 1 - cis (-c) * charGaussian c (greenCov (points U) φ φ) := by
    have h2 := P202.gff_char_const hU m φ
    rw [hc] at h2
    show ∫ T, (1 - cis (T φ - c)) ∂P = _
    have mc' : Measurable fun T : Fld U => cis (T φ - c) :=
      P211.meas_cis.comp ((measurable_distOn_apply φ).sub_const c)
    have i1 : Integrable (fun T : Fld U => cis (T φ - c)) P :=
      Integrable.of_bound mc'.aestronglyMeasurable 1 (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
    rw [integral_sub (integrable_const _) i1]
    rw [integral_const, probReal_univ, one_smul, ← h2, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun T => ?_)
    show cis (T φ - c) = cis (-c) * cis (T φ)
    rw [← cis_add]; ring_nf
  have h2 : ‖∫ T, X T ∂P‖ ≤ v := by
    have e : (1 : ℂ) - cis (-c) * charGaussian c (greenCov (points U) φ φ) =
        -(cis (-c) * (charGaussian c (greenCov (points U) φ φ) - cis c)) := by
      have : cis (-c) * cis c = 1 := by rw [← cis_add]; simp [cis]
      linear_combination -this
    rw [h1, e, norm_neg, norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]
    exact (norm_charG_sub c hv0).trans hv
  have h3 : ∫ T, ‖X T‖ ^ 2 ∂P ≤ 2 * v := by
    have : ∫ T, ‖X T‖ ^ 2 ∂P = 2 * (∫ T, X T ∂P).re := by
      rw [← RCLike.re_eq_complex_re, ← integral_re iX, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      show ‖1 - cis (T φ - c)‖ ^ 2 = 2 * (1 - cis (T φ - c)).re
      rw [norm_one_sub_cis_sq, Complex.sub_re, Complex.one_re]
    rw [this]
    linarith [Complex.re_le_norm (∫ T, X T ∂P)]
  have h4 : ∫ T, ‖X T‖ ∂P ≤ Real.sqrt (2 * v) := by
    refine Real.le_sqrt_of_sq_le ((le_trans ?_ h3))
    have hm : MemLp (fun T => ‖X T‖) 2 P := MemLp.of_bound mX.norm.aestronglyMeasurable 2 (ae_of_all _ fun T => by
      rw [norm_norm]; exact bX T)
    have := variance_nonneg (fun T => ‖X T‖) P
    rw [variance_eq_sub hm] at this
    have e : ∫ T, ((fun T => ‖X T‖) ^ 2) T ∂P = ∫ T, ‖X T‖ ^ 2 ∂P := rfl
    linarith
  have e : (∫ T in E, cis (T φ) ∂P) - (P.real E : ℂ) * cis c = ∫ T in E, -(cis c * X T) ∂P := by
    simp_rw [← eX]
    rw [integral_sub i0.integrableOn (integrable_const _).integrableOn]
    simp [Measure.real]
  rw [e]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ h4)
  have e2 : ∀ T, ‖-(cis c * X T)‖ = ‖X T‖ := fun T => by
    rw [norm_neg, norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]
  simp_rw [e2]
  exact setIntegral_le_integral iX.norm (ae_of_all _ fun T => norm_nonneg _)

/-- One cell and one label. -/
theorem one_label (hU : ZBAdmissible U) (ho : Outside U) (hKo : IsOpen K) (hK : K ⊆ points U) (ht : Touch U K)
    (hF : TwoValuedMap U m a b F) {l : ℝ} (hl : l ≠ m) (n : ℕ) :
    gffLaw U (fun _ => m) (F ⁻¹' {A | CellIndex U A n ∧ A.label n = l ∧ K ⊆ points (cell U A n)}) = 0 := by
  have hP := P202.isProbability_gff hU m
  set P := gffLaw U fun _ => m
  set B : Set Layer := {A | CellIndex U A n ∧ A.label n = l ∧ K ⊆ points (cell U A n)}
  have mB : MeasurableSet B := (P214.measurableSet_indexAt U n).inter
    (((P202.measurable_label_apply n) (measurableSet_singleton l)).inter
      ((P214.measurable_cellAt U n) (P201.meas_sub hKo)))
  obtain ⟨-, hc⟩ := P212.map_spec hF
  set t : ℝ := Real.pi / (l - m)
  have hlm : l - m ≠ 0 := sub_ne_zero.2 hl
  have ht0 : t ≠ 0 := div_ne_zero Real.pi_ne_zero hlm
  have key : ∀ ε > 0, 2 * P.real (F ⁻¹' B) ≤ Real.sqrt (2 * ε) + ε := by
    intro ε hε
    obtain ⟨ψ, h1, h2, h3⟩ := small_test hU ho hK ht (show 0 < ε / t ^ 2 by positivity)
    have e1 : ∫ z, (t • ψ : Test U) z = t := by
      show ∫ z, t * ψ z = t
      rw [integral_const_mul, h2, mul_one]
    have e2 : greenCov (points U) (t • ψ : Test U) (t • ψ : Test U) ≤ ε := by
      rw [Lib.N26_1Fin.greenCov_smul_left hU le_rfl, Lib.N26_1Fin.greenCov_comm hU le_rfl,
        Lib.N26_1Fin.greenCov_smul_left hU le_rfl]
      have := (lt_div_iff₀ (show 0 < t ^ 2 by positivity)).1 h3
      nlinarith
    have g1 := char_near (m := m) hU (t • ψ) (c := m * t) (by rw [e1]) e2 (hF.1 mB)
    have g2 := hc B mB (t • ψ)
    have g3 : ∀ T ∈ F ⁻¹' B, ‖P212.lawC U (t • ψ) (F T) - cis (l * t)‖ ≤ ε := by
      intro T hT
      have hT : CellIndex U (F T) n ∧ (F T).label n = l ∧ K ⊆ points (cell U (F T) n) := hT
      have a1 : ∫ z, layerMean U (F T) z * (t • ψ : Test U) z = l * t := by
        refine Eq.trans ?_ ((integral_const_mul l _).trans (congrArg (l * ·) e1))
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show layerMean U (F T) z * (t * ψ z) = l * (t * ψ z)
        by_cases hz : ψ z = 0
        · rw [hz]; ring
        · rw [P202.layerMean_of_mem (hT.2.2 (h1 (subset_tsupport _ hz))), hT.2.1]
      set A : Window := ⟨points U \ (F T).trace, P202.off_open U (F T)⟩
      have hA : A ≤ U := fun z hz => hz.1
      have v0 : 0 ≤ greenCov (points U \ (F T).trace) (t • ψ : Test U) (t • ψ : Test U) :=
        Lib.N26_1Fin.greenCov_nonneg hU hA _
      have v1 : greenCov (points U \ (F T).trace) (t • ψ : Test U) (t • ψ : Test U) ≤ ε :=
        (Lib.N26_1Fin.greenCov_le hU hA _).trans e2
      unfold P212.lawC
      rw [a1]
      exact (norm_charG_sub _ v0).trans v1
    have i1 : IntegrableOn (fun T => P212.lawC U (t • ψ) (F T)) (F ⁻¹' B) P := by
      refine Integrable.of_bound ((P212.aesm_lawC _ _).comp_measurable hF.1).restrict (1 + ε) ?_
      refine (ae_restrict_iff' (hF.1 mB)).2 (ae_of_all _ fun T hT => ?_)
      have := norm_add_le (P212.lawC U (t • ψ) (F T) - cis (l * t)) (cis (l * t))
      rw [sub_add_cancel, Lib.N27_1Fin.norm_cis_one] at this
      linarith [g3 T hT]
    have g4 : ‖(∫ T in F ⁻¹' B, P212.lawC U (t • ψ) (F T) ∂P) - (P.real (F ⁻¹' B) : ℂ) * cis (l * t)‖ ≤ ε := by
      have e : (∫ T in F ⁻¹' B, P212.lawC U (t • ψ) (F T) ∂P) - (P.real (F ⁻¹' B) : ℂ) * cis (l * t) =
          ∫ T in F ⁻¹' B, (P212.lawC U (t • ψ) (F T) - cis (l * t)) ∂P := by
        rw [integral_sub i1 (integrable_const _).integrableOn]; simp [Measure.real]
      rw [e]
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) g3).trans ?_
      exact mul_le_of_le_one_right hε.le measureReal_le_one
    have g5 : cis (l * t) = -cis (m * t) := by
      have : l * t = m * t + Real.pi := by
        show l * (Real.pi / (l - m)) = m * (Real.pi / (l - m)) + Real.pi
        field_simp; ring
      rw [this, cis_add]
      have : cis Real.pi = -1 := by unfold cis; exact Complex.exp_pi_mul_I
      rw [this]; ring
    rw [← g2, g5] at g4
    have g6 := norm_sub_le ((∫ T in F ⁻¹' B, cis (T (t • ψ)) ∂P) - (P.real (F ⁻¹' B) : ℂ) * -cis (m * t))
      ((∫ T in F ⁻¹' B, cis (T (t • ψ)) ∂P) - (P.real (F ⁻¹' B) : ℂ) * cis (m * t))
    have e3 : ((∫ T in F ⁻¹' B, cis (T (t • ψ)) ∂P) - (P.real (F ⁻¹' B) : ℂ) * -cis (m * t)) -
      ((∫ T in F ⁻¹' B, cis (T (t • ψ)) ∂P) - (P.real (F ⁻¹' B) : ℂ) * cis (m * t)) =
        ((2 * P.real (F ⁻¹' B) : ℝ) : ℂ) * cis (m * t) := by push_cast; ring
    rw [e3, norm_mul, Lib.N27_1Fin.norm_cis_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at g6
    linarith
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt (2 * ε) + ε) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => Real.sqrt (2 * ε) + ε := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, Real.sqrt_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  exact (measureReal_eq_zero_iff).1 (le_antisymm (by linarith) measureReal_nonneg)

/-- **No cell contains a set which touches the rim.** -/
theorem no_big_cell (hU : ZBAdmissible U) (ho : Outside U) (hKo : IsOpen K) (hK : K ⊆ points U) (ht : Touch U K)
    (hF : TwoValuedMap U m a b F) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ T ∂gffLaw U (fun _ => m), ∀ n, CellIndex U (F T) n → ¬ K ⊆ points (cell U (F T) n) := by
  have h1 := fun n => measure_eq_zero_iff_ae_notMem.1 (one_label hU ho hKo hK ht hF (l := m - a) (by linarith [ha] |> fun h : m - a < m => h.ne) n)
  have h2 := fun n => measure_eq_zero_iff_ae_notMem.1 (one_label hU ho hKo hK ht hF (l := m + b) (by linarith [hb] |> fun h : m < m + b => h.ne') n)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, (P212.map_spec hF).1] with T t1 t2 t3 n hn hk
  rcases t3.2.2.2 n hn with h | h
  · exact t1 n ⟨hn, h, hk⟩
  · exact t2 n ⟨hn, h, hk⟩

end CriticalFK.P223
