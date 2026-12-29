import MoT.S03A2MA

/-!
# P86, part 5: the integrals `X s = ∫ f(x) edgeDens(s, x) dx` for one field

`app_eq`: the integral of a test against the averaged approximant is the mean of `X` over `n < s < 2n` (Fubini).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03A2
open scoped ENNReal Real

namespace CriticalFK.P86

variable {U : Window} {J : Set ℝ} {γ : ℝ}

theorem dens_nonneg (γ : ℝ) (h : Fld U) (s x : ℝ) : 0 ≤ edgeDens γ h s x := by
  rw [← edgeS_D]; exact (edgeS γ).D_nonneg h s x

theorem dens_meas (γ : ℝ) (h : Fld U) : Measurable fun p : ℝ × ℝ => edgeDens γ h p.1 p.2 := by
  simp only [← edgeS_D]; exact (edgeS γ).meas_D h

theorem dens_meas2 (γ : ℝ) (U : Window) : Measurable fun p : (Fld U × ℝ) × ℝ => edgeDens γ p.1.1 p.2 p.1.2 := by
  simp only [← edgeS_D]; exact (edgeS γ).meas_D2 U

/-- `X s`. -/
def X (γ : ℝ) (h : Fld U) (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, f x * edgeDens γ h s x

/-- From the scale `s₁` on the tests at the points of `K` fit into `U`. -/
def From (U : Window) (γ s₁ : ℝ) (K : Set ℝ) : Prop := ∀ s, s₁ ≤ s → ∀ x ∈ K, (s, x) ∈ (edgeS γ).ok U

theorem exists_from (hJ : FlatEdge U J) (γ : ℝ) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) : ∃ s₁, From U γ s₁ K :=
  eventually_atTop.1 ((edgeS_fits γ hJ).2 K hK hKJ)

theorem dens_eq_mol {K : Set ℝ} {s₁ : ℝ} (H : From U γ s₁ K) (h : Fld U) {s x : ℝ} (hs : s₁ ≤ s) (hx : x ∈ K) :
    edgeDens γ h s x = S03A1B.edgeMolDens γ edgeBump h s x := by
  have h1 := H s hs x hx
  have h2 : Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points U := by
    have h3 : Metric.closedBall (up s x) (Real.exp (-(s + Real.log 3))) ⊆ points U := h1
    rwa [exp_log3] at h3
  unfold edgeDens S03A1B.edgeMolDens
  exact ite_eq_left h2

theorem X_eq_mol {f : ℝ → ℝ} {s₁ : ℝ} (H : From U γ s₁ (tsupport f)) (h : Fld U) {s : ℝ} (hs : s₁ ≤ s) :
    X γ h f s = ∫ x, f x * S03A1B.edgeMolDens γ edgeBump h s x := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · simp only [dens_eq_mol H h hs hx]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]

variable {f : ℝ → ℝ} {s₁ : ℝ}

theorem int_box (hf : Continuous f) (hfc : HasCompactSupport f) (H : From U γ s₁ (tsupport f)) (h : Fld U) {a : ℝ} (ha : s₁ ≤ a) (b : ℝ) :
    Integrable (fun p : ℝ × ℝ => f p.2 * edgeDens γ h p.1 p.2) ((volume.restrict (Icc a b)).prod volume) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => f p.2 * edgeDens γ h p.1 p.2) (Icc a b ×ˢ tsupport f) := by
    refine (hf.comp continuous_snd).continuousOn.mul ?_
    simp only [← edgeS_D]
    exact ((edgeS γ).cont_D h).mono fun p hp => H p.1 (ha.trans hp.1.1) p.2 hp.2
  have h2 := h1.integrableOn_compact (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod hfc.isCompact)
  rw [IntegrableOn, ← Measure.prod_restrict] at h2
  have e : (volume.restrict (Icc a b)).prod ((volume : Measure ℝ).restrict (tsupport f)) =
      ((volume.restrict (Icc a b)).prod volume).restrict (univ ×ˢ tsupport f) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e] at h2
  refine (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ tsupport f) ?_).1 h2
  refine fun p hp => ⟨mem_univ _, ?_⟩
  by_contra hn
  exact hp (by simp only [image_eq_zero_of_notMem_tsupport hn, zero_mul])

theorem X_int (hf : Continuous f) (hfc : HasCompactSupport f) (H : From U γ s₁ (tsupport f)) (h : Fld U) {a : ℝ} (ha : s₁ ≤ a) (b : ℝ) :
    IntegrableOn (X γ h f) (Icc a b) := (int_box hf hfc H h ha b).integral_prod_left

theorem slice_int (hf : Continuous f) (hfc : HasCompactSupport f) (H : From U γ s₁ (tsupport f)) (h : Fld U) {s : ℝ} (hs : s₁ ≤ s) :
    Integrable fun x => f x * edgeDens γ h s x := by
  have h1 : ContinuousOn (fun x => f x * edgeDens γ h s x) (tsupport f) := by
    refine hf.continuousOn.mul ?_
    rw [show edgeDens γ h s = fun x => (edgeS γ).D h s x from funext fun x => (edgeS_D γ h s x).symm]
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => (edgeS γ).D h p.1 p.2) (f := fun x : ℝ => (s, x)) (t := (edgeS γ).ok U)
      ((edgeS γ).cont_D h) (Continuous.prodMk_right s).continuousOn fun x hx => H s hs x hx
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 (h1.integrableOn_compact hfc.isCompact)
  by_contra hn
  exact hp (by simp only [image_eq_zero_of_notMem_tsupport hn, zero_mul])

theorem app_eq (hf : Continuous f) (hfc : HasCompactSupport f) (H : From U γ s₁ (tsupport f)) (h : Fld U) {n : ℕ} (hn : s₁ ≤ n) :
    ∫ x, f x ∂edgeApp γ h n = (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), X γ h f s := by
  have hle : (n : ℝ) ≤ 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have e1 : edgeApp γ h n = volume.withDensity fun x => ENNReal.ofReal ((edgeS γ).den h n x) := by
    unfold edgeApp Sch.den; simp only [edgeS_D]
  rw [e1, integral_dens ((edgeS γ).meas_den h n) ((edgeS γ).den_nonneg h n)]
  have hi := (int_box hf hfc H h hn (2 * n)).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (le_refl volume))
  have h2 := integral_integral_swap (f := fun s x => f x * edgeDens γ h s x) hi
  rw [intervalIntegral.integral_of_le hle]
  unfold X
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Sch.den, edgeS_D, intervalIntegral.integral_of_le hle]
  rw [integral_const_mul]; ring

theorem X_enorm {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (h : Fld U) (s : ℝ) :
    ‖X γ h f s‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x in tsupport f, ENNReal.ofReal (edgeDens γ h s x) := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (isClosed_tsupport f).measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx, enorm_mul, Real.enorm_of_nonneg (dens_nonneg γ h s x)]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul, enorm_zero]

theorem meas_param {A : Type*} [MeasurableSpace A] {G : (A × ℝ) × ℝ → ℝ} (hG : Measurable G) (hf : Continuous f) :
    Measurable fun p : A × ℝ => ∫ x, f x * G ((p.1, x), p.2) := by
  have h2 : Measurable fun q : (A × ℝ) × ℝ => ((q.1.1, q.2), q.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have h1 : Measurable fun q : (A × ℝ) × ℝ => f q.2 * G ((q.1.1, q.2), q.1.2) :=
    (hf.measurable.comp measurable_snd).mul (hG.comp h2)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `X` is measurable in the field and the scale together. -/
theorem X_meas (γ : ℝ) (U : Window) (hf : Continuous f) : Measurable fun p : Fld U × ℝ => X γ p.1 f p.2 :=
  meas_param (dens_meas2 γ U) hf

end CriticalFK.P86
