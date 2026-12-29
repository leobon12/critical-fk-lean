import MoT.S03A12C
import MoT.S24N8AD
import MoT.S03S2A

/-! P603, a change of normalization of a Gaussian field with a free constant.
If two Gaussian fields have covariances which differ by `p z + p w`, then with the measure `e^{α u} du` on the constant they give the
same measure, up to the deterministic function `-α p`. The constant factor is one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.S03F1 MoT.S03A5 MoT.S03A12

variable {U : Window}

theorem lint_ex_gauss (v : ℝ≥0) : ∫⁻ x, ex x ∂gaussianReal 0 v = ex (v / 2) := by
  have h := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) (by simp) 1
  have hi : Integrable (fun x : ℝ => Real.exp x) (gaussianReal 0 v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  unfold ex
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (Real.exp_pos x).le)]
  congr 1
  unfold mgf at h
  simpa using h

theorem tilt_const {K : ℂ → ℂ → ℝ} (hK : Ker U K) {μ : Measure (Fld U)} (hμ : IsGaussField U K μ) (φ : Test U)
    (hl : LocallyIntegrableOn (potL K φ) (points U)) {G : Fld U → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, ex (h φ) * G h ∂μ = ex (pair K φ φ / 2) * ∫⁻ h, G (h + regular U (potL K φ)) ∂μ := by
  have hp := hμ.1
  obtain ⟨c, hc⟩ := tilt_shift hK (fun _ _ _ _ => rfl) hμ φ hl
  have h1 := hc (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h1
  have H := (isGauss_iff_gau.1 (isGauss_id.2 hμ)).law hK (φ := φ) trivial
  have h2 : ∫⁻ h : Fld U, ex (h φ) ∂μ = ex (pair K φ φ / 2) := by
    have h3 := lintegral_map (μ := μ) measurable_ex (measurable_eval φ)
    rw [← h3]
    have h4 : μ.map (fun h : Fld U => h φ) = gaussianReal 0 (pair K φ φ).toNNReal := H.2
    rw [h4, lint_ex_gauss, Real.coe_toNNReal _ H.1]
  rw [hc G hG, ← h1, h2]

/-- The field minus its value on the test `ρ`. -/
def norm0 (ρ : Test U) (h : Fld U) : Fld U := shift h (-(h ρ))

theorem measurable_norm0 (ρ : Test U) : Measurable (norm0 ρ) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [norm0, shift_eval]
  exact (measurable_eval φ).add ((measurable_eval ρ).neg.mul_const _)

theorem measurable_shift2 : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_eval]
  exact ((measurable_eval φ).comp measurable_fst).add (measurable_snd.mul_const _)

theorem shift_shift' (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine MoT.S03S2.fext fun φ => ?_
  simp only [shift_eval]; ring

theorem shift_zero' (h : Fld U) : shift h 0 = h := by
  refine MoT.S03S2.fext fun φ => ?_
  simp only [shift_eval]; ring

theorem shift_add_reg (h : Fld U) (a : ℝ) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U)) :
    shift (h + regular U f) a = h + regular U fun z => f z + a := by
  unfold shift
  rw [MoT.S03S2.reg_add hf (MoT.S03S2.loc_cont continuousOn_const), add_assoc]

theorem shift_add' (h k : Fld U) (a : ℝ) : shift (h + k) a = shift h a + k := by
  unfold shift; abel

/-- The centered test. -/
def cen (ρ φ : Test U) : Test U := φ - (∫ z, φ z) • ρ

theorem norm0_apply (ρ : Test U) (h : Fld U) (φ : Test U) : norm0 ρ h φ = h (cen ρ φ) := by
  unfold norm0 cen
  rw [shift_eval, map_sub, map_smul, smul_eq_mul]; ring

theorem int_cen {ρ : Test U} (hρ : ∫ z, ρ z = 1) (φ : Test U) : ∫ z, cen ρ φ z = 0 := by
  show ∫ z, (φ z - (∫ z, φ z) * ρ z) = 0
  rw [integral_sub (integrable_test φ) ((integrable_test ρ).const_mul _), integral_const_mul, hρ]; ring

/-- Kernels which differ by `p z + p w` agree on tests of mass zero. -/
theorem pair_eq {K₁ K₂ : ℂ → ℂ → ℝ} (h2 : Ker U K₂) {p : ℂ → ℝ} (hp : ContinuousOn p (points U))
    (he : ∀ z ∈ points U, ∀ w ∈ points U, z ≠ w → K₁ z w = K₂ z w + p z + p w) (φ ψ : Test U) :
    pair K₁ φ ψ = pair K₂ φ ψ + (∫ z, p z * φ z) * (∫ w, ψ w) + (∫ z, φ z) * ∫ w, p w * ψ w := by
  have iφ := integrable_test φ
  have iψ := integrable_test ψ
  have jφ : Integrable fun z => p z * φ z := Lib.N4_6FieldCompose.integrable_mul_test hp φ
  have jψ : Integrable fun z => p z * ψ z := Lib.N4_6FieldCompose.integrable_mul_test hp ψ
  have I2 := h2.int φ ψ
  have a1 : ∀ᵐ z ∂(volume : Measure ℂ), ∫ w, K₁ z w * φ z * ψ w =
      (∫ w, K₂ z w * φ z * ψ w) + (p z * φ z) * (∫ w, ψ w) + φ z * ∫ w, p w * ψ w := by
    filter_upwards [I2.prod_right_ae] with z hz
    by_cases hzV : z ∈ points U
    · have h3 : (fun w => K₁ z w * φ z * ψ w) =ᵐ[volume] fun w =>
          (K₂ z w * φ z * ψ w + (p z * φ z) * ψ w) + φ z * (p w * ψ w) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw
        by_cases hwV : w ∈ points U
        · rw [he z hzV w hwV fun h => hw h.symm]; ring
        · rw [test_off ψ hwV]; ring
      rw [integral_congr_ae h3, integral_add (f := fun w => K₂ z w * φ z * ψ w + (p z * φ z) * ψ w)
        (hz.add (iψ.const_mul _)) (jψ.const_mul _), integral_add hz (iψ.const_mul _), integral_const_mul, integral_const_mul]
    · simp [test_off φ hzV]
  unfold pair
  rw [integral_congr_ae a1, integral_add (f := fun z => (∫ w, K₂ z w * φ z * ψ w) + (p z * φ z) * (∫ w, ψ w))
    (I2.integral_prod_left.add (jφ.mul_const _)) (iφ.mul_const _), integral_add I2.integral_prod_left (jφ.mul_const _),
    integral_mul_const, integral_mul_const]

theorem potL_eq {K₁ K₂ : ℂ → ℂ → ℝ} {p : ℂ → ℝ} (hp : ContinuousOn p (points U))
    (hl : ∀ z ∈ points U, LocallyIntegrableOn (fun w => K₂ w z) (points U))
    (he : ∀ z ∈ points U, ∀ w ∈ points U, z ≠ w → K₁ z w = K₂ z w + p z + p w) {ρ : Test U} (hρ : ∫ z, ρ z = 1)
    {z : ℂ} (hz : z ∈ points U) : potL K₁ ρ z = potL K₂ ρ z + p z + ∫ w, p w * ρ w := by
  have jρ : Integrable fun z => p z * ρ z := Lib.N4_6FieldCompose.integrable_mul_test hp ρ
  have i2 := MoT.S03S2.int_test (hl z hz) ρ
  have h3 : (fun w => K₁ w z * ρ w) =ᵐ[volume] fun w => (K₂ w z * ρ w + p z * ρ w) + p w * ρ w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw
    by_cases hwV : w ∈ points U
    · rw [he w hwV z hz fun h => hw h]; ring
    · rw [test_off ρ hwV]; ring
  unfold potL
  rw [integral_congr_ae h3, integral_add (f := fun w => K₂ w z * ρ w + p z * ρ w) (i2.add ((integrable_test ρ).const_mul _)) jρ,
    integral_add i2 ((integrable_test ρ).const_mul _), integral_const_mul, hρ, mul_one]

theorem int_potL {K : ℂ → ℂ → ℝ} (hK : Ker U K) (ρ : Test U) : ∫ z, potL K ρ z * ρ z = pair K ρ ρ := by
  unfold potL pair
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [hK.symm w z]; ring

/-- Integrals against `e^{α u} du`. -/
theorem lint_sub (α c : ℝ) (f : ℝ → ℝ≥0∞) : ∫⁻ u, ex (α * u) * f (u + c) = ex (-(α * c)) * ∫⁻ u, ex (α * u) * f u := by
  rw [← lintegral_const_mul' _ _ (ex_ne_top _), ← lintegral_add_right_eq_self (μ := volume) (fun u => ex (-(α * c)) * (ex (α * u) * f u)) c]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc, ← ex_add]
  congr 2; ring

/-- **The normal form** of a Gaussian field with the measure `e^{α u} du` on the constant. -/
theorem canon {K : ℂ → ℂ → ℝ} (hK : Ker U K) (hc : ∀ φ : Test U, LocallyIntegrableOn (potL K φ) (points U))
    {μ : Measure (Fld U)} (hμ : IsGaussField U K μ) {ρ : Test U} (hρ : ∫ z, ρ z = 1) (α : ℝ) {Ψ : Fld U → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift h u) ∂μ =
      ∫⁻ u : ℝ, ex (α * u) * (ex (α ^ 2 * pair K ρ ρ / 2) *
        ∫⁻ n, Ψ (shift (n + regular U fun z => -α * potL K ρ z + α * pair K ρ ρ) u) ∂μ.map (norm0 ρ)) := by
  have hp := hμ.1
  have m2 := hΨ.comp (measurable_shift2 (U := U))
  have m2' : Measurable fun p : Fld U × ℝ => Ψ (shift p.1 p.2) := m2
  have me : Measurable fun u : ℝ => ex (α * u) := measurable_ex.comp (measurable_const_mul α)
  have mρ : Measurable fun h : Fld U => ex (h ((-α) • ρ)) := measurable_ex.comp (measurable_eval _)
  have mN := measurable_norm0 (U := U) ρ
  -- the constant of `h` goes into `u`
  have s1 : ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift h u) ∂μ =
      ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, ex (h ((-α) • ρ)) * Ψ (shift (norm0 ρ h) u) ∂μ := by
    have a1 : ∀ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift h u) ∂μ = ∫⁻ h, ex (α * u) * Ψ (shift h u) ∂μ := fun u =>
      (lintegral_const_mul' _ _ (ex_ne_top _)).symm
    have a2 : ∀ u : ℝ, ex (α * u) * ∫⁻ h, ex (h ((-α) • ρ)) * Ψ (shift (norm0 ρ h) u) ∂μ =
        ∫⁻ h, ex (α * u) * (ex (h ((-α) • ρ)) * Ψ (shift (norm0 ρ h) u)) ∂μ := fun u =>
      (lintegral_const_mul' _ _ (ex_ne_top _)).symm
    simp only [a1, a2]
    have b1 : Measurable fun p : ℝ × Fld U => ex (α * p.1) * Ψ (shift p.2 p.1) :=
      (me.comp measurable_fst).mul (m2'.comp (measurable_snd.prodMk measurable_fst))
    have b2 : Measurable fun p : ℝ × Fld U => ex (α * p.1) * (ex (p.2 ((-α) • ρ)) * Ψ (shift (norm0 ρ p.2) p.1)) :=
      (me.comp measurable_fst).mul ((mρ.comp measurable_snd).mul (m2'.comp ((mN.comp measurable_snd).prodMk measurable_fst)))
    refine (lintegral_lintegral_swap b1.aemeasurable).trans (Eq.trans ?_ (lintegral_lintegral_swap b2.aemeasurable).symm)
    refine lintegral_congr fun h => ?_
    have c1 := lint_sub α (h ρ) fun u => Ψ (shift (norm0 ρ h) u)
    have c2 : ∀ u, Ψ (shift (norm0 ρ h) (u + h ρ)) = Ψ (shift h u) := fun u => by
      unfold norm0; rw [shift_shift']; congr 2; ring
    simp only [c2] at c1
    rw [c1, ← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine lintegral_congr fun u => ?_
    rw [map_smul, smul_eq_mul, show -α * h ρ = -(α * h ρ) by ring, mul_left_comm]
  rw [s1]
  refine lintegral_congr fun u => ?_
  congr 1
  have mG : Measurable fun h : Fld U => Ψ (shift (norm0 ρ h) u) := m2'.comp (mN.prodMk measurable_const)
  rw [tilt_const hK hμ _ (hc _) mG]
  have e1 : pair K ((-α) • ρ : Test U) ((-α) • ρ : Test U) = α ^ 2 * pair K ρ ρ := by rw [pair_smul_smul hK]; ring
  have e2 : potL K ((-α) • ρ : Test U) = fun z => -α * potL K ρ z := by
    funext z
    unfold potL
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show K w z * (-α * ρ w) = _
    ring
  rw [e1]
  congr 1
  have mG' : Measurable fun n : Fld U => Ψ (shift (n + regular U fun z => -α * potL K ρ z + α * pair K ρ ρ) u) :=
    m2'.comp ((Lib.N25_2.measurable_add_fld _).prodMk measurable_const)
  rw [lintegral_map mG' mN]
  refine lintegral_congr fun h => congrArg (fun k => Ψ (shift k u)) ?_
  have hl := hc ((-α) • ρ)
  rw [e2] at hl ⊢
  have e3 : (regular U fun z => -α * potL K ρ z) ρ = -α * pair K ρ ρ := by
    rw [MoT.S03S2.reg_apply hl, ← int_potL hK ρ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  unfold norm0
  rw [MoT.S03S2.add_app, e3, ← shift_add_reg _ _ hl, ← shift_add', shift_shift']
  congr 1; ring

theorem law_norm0 {K₁ K₂ : ℂ → ℂ → ℝ} (h2 : Ker U K₂) {p : ℂ → ℝ} (hp : ContinuousOn p (points U))
    (he : ∀ z ∈ points U, ∀ w ∈ points U, z ≠ w → K₁ z w = K₂ z w + p z + p w) {μ₁ μ₂ : Measure (Fld U)}
    (H1 : IsGaussField U K₁ μ₁) (H2 : IsGaussField U K₂ μ₂) {ρ : Test U} (hρ : ∫ z, ρ z = 1) :
    μ₁.map (norm0 ρ) = μ₂.map (norm0 ρ) := by
  have p1 := H1.1
  have p2 := H2.1
  have mN := measurable_norm0 (U := U) ρ
  refine fld_law_ext fun φ => ?_
  have mc : Measurable fun g : Fld U => cis (g φ) := continuous_cis.measurable.comp (measurable_eval φ)
  rw [integral_map mN.aemeasurable mc.aestronglyMeasurable, integral_map mN.aemeasurable mc.aestronglyMeasurable]
  simp only [norm0_apply]
  have e : pair K₁ (cen ρ φ) (cen ρ φ) = pair K₂ (cen ρ φ) (cen ρ φ) := by
    rw [pair_eq h2 hp he, int_cen hρ]; ring
  have f1 := H1.2 (cen ρ φ)
  have f2 := H2.2 (cen ρ φ)
  unfold pair at e
  rw [f1, f2, e]

/-- **Change of the normalization**: with `e^{α u} du` on the constant, the field with covariance `K₂ + p ⊕ p` is the field with
covariance `K₂` plus the function `-α p`. -/
theorem renorm {K₁ K₂ : ℂ → ℂ → ℝ} (h1 : Ker U K₁) (h2 : Ker U K₂)
    (hc₁ : ∀ φ : Test U, LocallyIntegrableOn (potL K₁ φ) (points U)) (hc₂ : ∀ φ : Test U, LocallyIntegrableOn (potL K₂ φ) (points U))
    (hl : ∀ z ∈ points U, LocallyIntegrableOn (fun w => K₂ w z) (points U)) {p : ℂ → ℝ} (hp : ContinuousOn p (points U))
    (he : ∀ z ∈ points U, ∀ w ∈ points U, z ≠ w → K₁ z w = K₂ z w + p z + p w) {μ₁ μ₂ : Measure (Fld U)}
    (H1 : IsGaussField U K₁ μ₁) (H2 : IsGaussField U K₂ μ₂) (hρ : ∃ ρ : Test U, ∫ z, ρ z = 1) (α : ℝ)
    {Ψ : Fld U → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift h u) ∂μ₁ =
      ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift (h + regular U fun z => -α * p z) u) ∂μ₂ := by
  obtain ⟨ρ, hρ⟩ := hρ
  set P := ∫ w, p w * ρ w with hP
  have hlp : LocallyIntegrableOn (fun z => -α * p z) (points U) := MoT.S03S2.loc_cont (continuousOn_const.mul hp)
  have hV : pair K₁ ρ ρ = pair K₂ ρ ρ + 2 * P := by
    rw [pair_eq h2 hp he, hρ]; ring
  have mΨ2 : Measurable fun h : Fld U => Ψ (h + regular U fun z => -α * p z) := hΨ.comp (Lib.N25_2.measurable_add_fld _)
  have c1 := canon h1 hc₁ H1 hρ α hΨ
  have c2 := canon h2 hc₂ H2 hρ α mΨ2
  have e2 : ∀ (h : Fld U) (u : ℝ), Ψ (shift h u + regular U fun z => -α * p z) = Ψ (shift (h + regular U fun z => -α * p z) u) :=
    fun h u => by rw [shift_add']
  simp only [e2] at c2
  rw [c1, c2, law_norm0 h2 hp he H1 H2 hρ]
  set ν := μ₂.map (norm0 ρ)
  let g : ℝ → ℝ≥0∞ := fun u => ∫⁻ n, Ψ (shift (n + (regular U fun z => -α * potL K₂ ρ z + α * pair K₂ ρ ρ) + regular U fun z => -α * p z) u) ∂ν
  have e3 : ∀ u, ∫⁻ n, Ψ (shift (n + regular U fun z => -α * potL K₁ ρ z + α * pair K₁ ρ ρ) u) ∂ν = g (u + α * P) := fun u => by
    refine lintegral_congr fun n => congrArg Ψ ?_
    have hl2 : LocallyIntegrableOn (fun z => -α * potL K₂ ρ z + α * pair K₂ ρ ρ) (points U) :=
      ((hc₂ ρ).smul (-α)).add (MoT.S03S2.loc_cont continuousOn_const)
    have hs : LocallyIntegrableOn (fun z => -α * potL K₂ ρ z + α * pair K₂ ρ ρ + -α * p z) (points U) := hl2.add hlp
    have hl1 : LocallyIntegrableOn (fun z => -α * potL K₁ ρ z + α * pair K₁ ρ ρ) (points U) :=
      ((hc₁ ρ).smul (-α)).add (MoT.S03S2.loc_cont continuousOn_const)
    rw [add_assoc n, ← MoT.S03S2.reg_add hl2 hlp, shift_add_reg _ _ hl1, shift_add_reg _ _ hs]
    congr 1
    refine MoT.S03S2.reg_congr fun z hz => ?_
    show -α * potL K₁ ρ z + α * pair K₁ ρ ρ + u = -α * potL K₂ ρ z + α * pair K₂ ρ ρ + -α * p z + (u + α * P)
    rw [potL_eq hp hl he hρ hz, hV]; ring
  simp only [e3]
  have t1 : ∀ u, ex (α * u) * (ex (α ^ 2 * pair K₁ ρ ρ / 2) * g (u + α * P)) = ex (α ^ 2 * pair K₁ ρ ρ / 2) * (ex (α * u) * g (u + α * P)) :=
    fun u => mul_left_comm _ _ _
  have t2 : ∀ u, ex (α * u) * (ex (α ^ 2 * pair K₂ ρ ρ / 2) * g u) = ex (α ^ 2 * pair K₂ ρ ρ / 2) * (ex (α * u) * g u) :=
    fun u => mul_left_comm _ _ _
  show ∫⁻ u, ex (α * u) * (_ * g (u + α * P)) = ∫⁻ u, ex (α * u) * (_ * g u)
  simp only [t1, t2]
  rw [lintegral_const_mul' _ _ (ex_ne_top _), lintegral_const_mul' _ _ (ex_ne_top _), lint_sub, ← mul_assoc, ← ex_add]
  congr 2
  rw [hV]; ring

theorem ker_pp {K : ℂ → ℂ → ℝ} (hK : Ker U K) {p : ℂ → ℝ} (hp : ContinuousOn p (points U)) :
    Ker U fun z w => K z w + p z + p w := by
  refine ⟨fun z w => by rw [hK.symm]; ring, fun φ ψ => ?_⟩
  have jφ : Integrable fun z => p z * φ z := Lib.N4_6FieldCompose.integrable_mul_test hp φ
  have jψ : Integrable fun z => p z * ψ z := Lib.N4_6FieldCompose.integrable_mul_test hp ψ
  refine (((hK.int φ ψ).add (jφ.mul_prod (integrable_test ψ))).add ((integrable_test φ).mul_prod jψ)).congr
    (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply]; ring

/-- `renorm` for a kernel `-log|z-w| + g` with `g` continuous. -/
theorem renorm_bulk {g : ℂ → ℂ → ℝ} (hK : Ker U (MoT.Anc.bulkKer g)) (hg : MoT.Anc.Cont2 g (points U)) {p : ℂ → ℝ}
    (hp : ContinuousOn p (points U)) {μ₁ μ₂ : Measure (Fld U)}
    (H1 : IsGaussField U (fun z w => MoT.Anc.bulkKer g z w + p z + p w) μ₁) (H2 : IsGaussField U (MoT.Anc.bulkKer g) μ₂)
    (hρ : ∃ ρ : Test U, ∫ z, ρ z = 1) (α : ℝ) {Ψ : Fld U → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift h u) ∂μ₁ =
      ∫⁻ u : ℝ, ex (α * u) * ∫⁻ h, Ψ (shift (h + regular U fun z => -α * p z) u) ∂μ₂ := by
  have hg' : MoT.Anc.Cont2 (fun z w => g z w + p z + p w) (points U) :=
    (hg.add (hp.comp continuousOn_fst fun _ h => h.1)).add (hp.comp continuousOn_snd fun _ h => h.2)
  have e : (fun z w => MoT.Anc.bulkKer g z w + p z + p w) = MoT.Anc.bulkKer fun z w => g z w + p z + p w := by
    funext z w; unfold MoT.Anc.bulkKer; ring
  refine renorm (ker_pp hK hp) hK (fun φ => ?_) (fun φ => MoT.S03S2.loc_cont (cont_bulk hg φ)) (fun z hz => loc_bulk hg hz) hp
    (fun _ _ _ _ _ => rfl) H1 H2 hρ α hΨ
  rw [e]
  exact MoT.S03S2.loc_cont (cont_bulk hg' φ)

end CriticalFK.P603
