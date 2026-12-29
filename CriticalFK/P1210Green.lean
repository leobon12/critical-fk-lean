import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.Lib.N21_2FinOut
import CriticalFK.P1152Record

/-! Green variances of whole-plane tests in an open set which may be an
exterior domain and which the tests may cross. The only hypothesis on the set
is `Anch` (Dirichlet energy controls one average). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib.N22_1Fin
namespace CriticalFK.P1210

/-- `Anch` of an admissible window or of a subset of one; the empty set is allowed. -/
theorem anch_of_le {A U : Window} (hU : LQGMetric.ZBAdmissible U) (h : A ≤ U) : Anch A := by
  rcases (U : Set ℂ).eq_empty_or_nonempty with he | hne
  · have hA : (A : Set ℂ) = ∅ := subset_empty_iff.1 (he ▸ (h : (A : Set ℂ) ⊆ U))
    obtain ⟨ζ, hζ⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor (U := (⊤ : Window)) ⟨0, trivial⟩
    refine ⟨ζ, 0, le_rfl, hζ, fun f hf => ?_⟩
    have hs : tsupport f = ∅ := subset_empty_iff.1 (hA ▸ hf.2.2)
    rw [tsupport_eq_empty_iff] at hs
    simp [hs]
  · exact (anch_of_adm hU hne).mono h

theorem green_nonneg {A : Window} (hA : Anch A) (φ : PlaneTest) : 0 ≤ greenCov (points A) φ φ := by
  have h : greenCov (points A) φ φ = ‖rz A φ‖ ^ 2 := gc_self hA φ
  rw [h]
  exact sq_nonneg _

/-- Uniform convergence with supports in one ball. -/
theorem green_tendsto {A : Window} (hA : Anch A) {χ : ℕ → PlaneTest} {φ : PlaneTest} {b : ℕ → ℝ} {R : ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hdv : ∀ i z, |χ i z - φ z| ≤ b i)
    (hoff : ∀ i, ∀ z ∉ Metric.closedBall (0 : ℂ) R, χ i z = 0)
    (hφ : ∀ z ∉ Metric.closedBall (0 : ℂ) R, φ z = 0) :
    Tendsto (fun i => greenCov (points A) (χ i) (χ i)) atTop (𝓝 (greenCov (points A) φ φ)) := by
  rcases (A : Set ℂ).eq_empty_or_nonempty with he | hne
  · have he' : points A = ∅ := he
    simp only [he', Lib.N29_8Plane.greenCov_empty]
    exact tendsto_const_nhds
  obtain ⟨C, hC, hCb⟩ := hA.local_bound R
  set V : ℝ := (volume (Metric.closedBall (0 : ℂ) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hBc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hB : MeasurableSet (Metric.closedBall (0 : ℂ) R) := Metric.isClosed_closedBall.measurableSet
  have hbound : ∀ i, ‖rz A (χ i) - rz A φ‖ ^ 2 ≤ b i ^ 2 * V * C := by
    intro i
    set d : PlaneTest := χ i - φ with hd
    have hdv' : ∀ z, |d z| ≤ b i := hdv i
    have hd0 : ∀ z ∉ Metric.closedBall (0 : ℂ) R, d z = 0 := fun z hz => by
      show χ i z - φ z = 0
      rw [hoff i z hz, hφ z hz, sub_self]
    rw [← rz_sub hA hne, ← gc_self hA]
    refine gc_le hA hne (by positivity) fun f => ?_
    have hfc : Continuous f.1 := f.2.1.continuous
    have h1 : ∫ z, f.1 z * d z = ∫ z in Metric.closedBall (0 : ℂ) R, f.1 z * d z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      rw [hd0 z hz, mul_zero]
    have i2 : IntegrableOn (fun z => d z ^ 2) (Metric.closedBall (0 : ℂ) R) :=
      (d.continuous.pow 2).continuousOn.integrableOn_compact hBc
    have h2 := LQGMetric.MarkovVer2.sq_integral_mul_le
      (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
      ((hfc.pow 2).continuousOn.integrableOn_compact hBc) i2
      ((hfc.mul d.continuous).continuousOn.integrableOn_compact hBc)
    have h3 : ∫ z in Metric.closedBall (0 : ℂ) R, d z ^ 2 ≤ b i ^ 2 * V := by
      have := setIntegral_mono_on (g := fun _ => b i ^ 2) i2
        (integrableOn_const hBc.measure_lt_top.ne) hB fun z _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdv' z) 2
      refine this.trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [h1]
    calc _ ≤ _ := h2
      _ ≤ (C * En A f.1) * (b i ^ 2 * V) :=
        mul_le_mul (hCb f.1 f.2) h3 (integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg hC (en_nonneg _ _))
      _ = b i ^ 2 * V * C * En A f.1 := by ring
  have h1 : Tendsto (fun i => ‖rz A (χ i) - rz A φ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) hbound ?_
    simpa using ((hb.pow 2).mul_const V).mul_const C
  have h2 : Tendsto (fun i => rz A (χ i)) atTop (𝓝 (rz A φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
  refine ((h2.norm).pow 2).congr' (Eventually.of_forall fun i => ?_) |>.trans (le_of_eq ?_)
  · exact (gc_self hA (χ i)).symm
  · rw [← gc_self hA]; rfl

/-- The countable tests of the plane. -/
def gen (j : ℕ × ℕ) : PlaneTest := Lib.N29_7Fin.gen ⊤ j

/-- One sequence of listed tests, good for every field and every anchored window. -/
theorem exists_gen (φ : PlaneTest) : ∃ j : ℕ → ℕ × ℕ,
    (∀ g : PlaneField, Tendsto (fun i => g (gen (j i))) atTop (𝓝 (g φ))) ∧
    ∀ A : Window, Anch A → Tendsto (fun i => greenCov (points A) (gen (j i)) (gen (j i))) atTop
      (𝓝 (greenCov (points A) φ φ)) := by
  obtain ⟨n, k, b, hb, hφ, hoff, hdv, hlim⟩ :=
    Lib.N29_7Fin.exists_gen_in ⊤ φ (fun _ _ => trivial)
  obtain ⟨r, hr⟩ :=
    (LQGMetric.exhaustK (⊤ : Window) n).isCompact.isBounded.subset_closedBall 0
  exact ⟨fun i => (n, k i), hlim, fun A hA => green_tendsto hA hb hdv
    (fun i z hz => hoff i z fun h => hz (hr h)) fun z hz => hφ z fun h => hz (hr h)⟩

/-- The variance is a Borel function of the window, with no ambient window. -/
theorem measurable_green (φ ψ : ℂ → ℝ) :
    Measurable fun W : Window => greenCov (points W) φ ψ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun W => W.isOpen)
    (fun _ hK => Lib.N2_3.measurableSet_subset_window hK) φ ψ

end CriticalFK.P1210
