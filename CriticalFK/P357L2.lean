import CriticalFK.P357Bump
import CriticalFK.P357Ball

/-! U8.6c, first clause: the tested log-mass readers converge in mean square, for every test on the
plane. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (TestC logCov)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356

abbrev Q : Measure PlaneField := S01.wholePlaneLaw

instance Q_prob : IsProbabilityMeasure Q := P52.wholePlane_probability

/-- The error, jointly in the field and the point. -/
def W (η : ℝ) (p : PlaneField × ℂ) : ℝ :=
  S16.logBallReader (S01.criticalChaos p.1) m0 η p.2 - p.1 (bmp η p.2)

theorem bmp_cont {η : ℝ} (hη : 0 < η) (h : PlaneField) : Continuous fun x => h (bmp η x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨Y, hY, he⟩ := QLE.Eb.exists_cont (U := ⊤) (q := x) (theta_mol hη) one_pos (subset_univ _) h
  refine hY.continuousAt.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  exact (he y hy).symm

theorem measurable_pair : Measurable fun p : PlaneField × ℂ => (S01.criticalChaos p.1, p.2) := by
  have a : Measurable fun h : PlaneField => S01.criticalChaos h := P53.measurable_criticalChaos ⊤
  exact (a.comp measurable_fst).prodMk measurable_snd

theorem measurable_reader (m η : ℝ) : Measurable fun p : PlaneField × ℂ =>
    S16.logBallReader (S01.criticalChaos p.1) m η p.2 :=
  Measurable.comp (g := fun p : Measure ℂ × ℂ => S16.logBallReader p.1 m η p.2)
    (f := fun p : PlaneField × ℂ => (S01.criticalChaos p.1, p.2))
    (measurable_logBall m η) measurable_pair

theorem measurable_smooth {η : ℝ} (hη : 0 < η) :
    Measurable fun p : PlaneField × ℂ => p.1 (bmp η p.2) := by
  have h2 : Measurable (Function.uncurry fun (x : ℂ) (h : PlaneField) => h (bmp η x)) :=
    measurable_uncurry_of_continuous_of_measurable (fun h => bmp_cont hη h) fun x =>
      LQGMetric.measurable_distOn_apply _
  exact h2.comp measurable_swap

theorem measurable_W {η : ℝ} (hη : 0 < η) : Measurable (W η) :=
  (measurable_reader m0 η).sub (measurable_smooth hη)

theorem W_ae {η : ℝ} (hη : 0 < η) (x : ℂ) :
    ∀ᵐ h ∂Q, W η (h, x) = err (S16.zoomReader h η x) := by
  filter_upwards [reader_eq hη x] with h hh
  rw [W]; simp only [hh]; ring

/-- The second moment of the error. -/
def K : ℝ := ∫ Y, err Y ^ 2 ∂refLaw

theorem K_nonneg : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _

theorem W_memLp {η : ℝ} (hη : 0 < η) (x : ℂ) : MemLp (fun h => W η (h, x)) 2 Q :=
  (err_memLp.comp_measurePreserving (zoom_preserving hη x)).ae_eq
    ((W_ae hη x).mono fun _ hh => hh.symm)

theorem W_sq {η : ℝ} (hη : 0 < η) (x : ℂ) : ∫ h, W η (h, x) ^ 2 ∂Q = K := by
  have h1 : ∫ h, W η (h, x) ^ 2 ∂Q = ∫ h, err (S16.zoomReader h η x) ^ 2 ∂Q :=
    integral_congr_ae ((W_ae hη x).mono fun h hh => by simp only [hh])
  have h2 := integral_map (μ := Q) (measurable_zoomReader hη x).aemeasurable
    (f := fun Y => err Y ^ 2) (measurable_err.pow_const 2).aestronglyMeasurable
  rw [ref_eq hη x] at h2
  exact h1.trans h2.symm

/-- The covariance of the errors at two points. -/
def cor (η : ℝ) (p : ℂ × ℂ) : ℝ := ∫ h, W η (h, p.1) * W η (h, p.2) ∂Q

theorem abs_le_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem prod_int {η : ℝ} (hη : 0 < η) (p : ℂ × ℂ) :
    Integrable (fun h => W η (h, p.1) * W η (h, p.2)) Q :=
  (W_memLp hη p.1).integrable_mul (W_memLp hη p.2)

theorem abs_int_le {η : ℝ} (hη : 0 < η) (p : ℂ × ℂ) :
    ∫ h, |W η (h, p.1) * W η (h, p.2)| ∂Q ≤ K := by
  have i := fun x => (W_memLp hη x).integrable_sq
  calc _ ≤ ∫ h, (W η (h, p.1) ^ 2 + W η (h, p.2) ^ 2) / 2 ∂Q :=
        integral_mono (prod_int hη p).abs (((i _).add (i _)).div_const 2) fun h => abs_le_sq _ _
    _ = K := by
        rw [integral_div, integral_add (i _) (i _), W_sq hη, W_sq hη]; ring

theorem cor_le {η : ℝ} (hη : 0 < η) (p : ℂ × ℂ) : |cor η p| ≤ K :=
  (abs_integral_le_integral_abs).trans (abs_int_le hη p)

theorem cor_tendsto {p : ℂ × ℂ} (hp : p.1 ≠ p.2) :
    Tendsto (fun η => cor η p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : range ((↑) : Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe]; exact self_mem_nhdsWithin
  refine (tendsto_comap'_iff hr).1 ?_
  have h1 := decor (Q := Q) (l := comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ)))
    (X := fun η : Ioi (0 : ℝ) => fun h => S16.zoomReader h η.1 p.1)
    (Y := fun η : Ioi (0 : ℝ) => fun h => S16.zoomReader h η.1 p.2)
    (fun η => zoom_preserving η.2 p.1) (fun η => zoom_preserving η.2 p.2) (fun φ ψ a b => ?_)
    err_memLp err_memLp
  · rw [err_mean, mul_zero] at h1
    refine h1.congr fun η => ?_
    refine (integral_congr_ae ?_).symm
    filter_upwards [W_ae η.2 p.1, W_ae η.2 p.2] with h a b
    show W _ _ * W _ _ = _
    rw [a, b]
  · have hb : ∀ (φ : Test S16.unitWindow) (a : ℝ), Bornology.IsBounded (range (wave φ a)) := by
      intro φ a
      refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact abs_wave_le φ a h
    exact (tendsto_comap'_iff (m := fun η : ℝ => ∫ h, wave φ a (S16.zoomReader h η p.1) *
      wave ψ b (S16.zoomReader h η p.2) ∂Q) hr).2
        (zoom_decor hp (measurable_wave φ a) (measurable_wave ψ b) (hb φ a) (hb ψ b))

variable {φ : ℂ → ℝ}

theorem abs_int (hφ : Continuous φ) (hc : HasCompactSupport φ) : Integrable fun z => |φ z| :=
  (hφ.integrable_of_hasCompactSupport hc).abs

theorem pair_abs_int (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : ℂ × ℂ => |φ p.1| * |φ p.2|) (volume.prod volume) :=
  (abs_int hφ hc).mul_prod (abs_int hφ hc)

/-- The error against a test is integrable in the field and the point. -/
theorem err_int {η : ℝ} (hη : 0 < η) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : PlaneField × ℂ => φ p.2 * W η p) (Q.prod volume) := by
  have hm : Measurable fun p : PlaneField × ℂ => φ p.2 * W η p :=
    (hφ.measurable.comp measurable_snd).mul (measurable_W hη)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x =>
    ((W_memLp hη x).integrable one_le_two).const_mul (φ x), ?_⟩
  refine ((abs_int hφ hc).mul_const (1 + K)).mono'
    hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have i1 := (W_memLp hη x).integrable one_le_two
  have i2 := (W_memLp hη x).integrable_sq
  calc _ = |φ x| * ∫ h, |W η (h, x)| ∂Q := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun h => by
          show ‖φ x * W η (h, x)‖ = _
          rw [Real.norm_eq_abs, abs_mul])
    _ ≤ |φ x| * (1 + K) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc _ ≤ ∫ h, (1 + W η (h, x) ^ 2) ∂Q :=
              integral_mono i1.abs ((integrable_const _).add i2) fun h => by
                show |W η (h, x)| ≤ 1 + W η (h, x) ^ 2
                nlinarith [sq_nonneg (|W η (h, x)| - 1), sq_abs (W η (h, x)),
                  abs_nonneg (W η (h, x))]
          _ = 1 + K := by
              rw [integral_add (integrable_const _) i2, W_sq hη]; simp

theorem pair_int {η : ℝ} (hη : 0 < η) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : PlaneField × ℂ × ℂ =>
      (φ p.2.1 * W η (p.1, p.2.1)) * (φ p.2.2 * W η (p.1, p.2.2)))
      (Q.prod (volume.prod volume)) := by
  have hm : Measurable fun p : PlaneField × ℂ × ℂ =>
      (φ p.2.1 * W η (p.1, p.2.1)) * (φ p.2.2 * W η (p.1, p.2.2)) :=
    ((hφ.measurable.comp measurable_snd.fst).mul
      ((measurable_W hη).comp (measurable_fst.prodMk measurable_snd.fst))).mul
    ((hφ.measurable.comp measurable_snd.snd).mul
      ((measurable_W hη).comp (measurable_fst.prodMk measurable_snd.snd)))
  have e : ∀ (h : PlaneField) (p : ℂ × ℂ), (φ p.1 * W η (h, p.1)) * (φ p.2 * W η (h, p.2)) =
      (φ p.1 * φ p.2) * (W η (h, p.1) * W η (h, p.2)) := fun h p => by ring
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun p => ?_, ?_⟩
  · simp only [e]; exact (prod_int hη p).const_mul _
  refine ((pair_abs_int hφ hc).mul_const K).mono'
    hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc _ = |φ p.1| * |φ p.2| * ∫ h, |W η (h, p.1) * W η (h, p.2)| ∂Q := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun h => by
          show ‖(φ p.1 * W η (h, p.1)) * (φ p.2 * W η (h, p.2))‖ = _
          rw [e, Real.norm_eq_abs, abs_mul, abs_mul])
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_int_le hη p) (by positivity)

/-- The error against a test. -/
def tst (φ : ℂ → ℝ) (η : ℝ) (h : PlaneField) : ℝ := ∫ x, φ x * W η (h, x)

theorem tst_sq (η : ℝ) (h : PlaneField) : tst φ η h ^ 2 =
    ∫ p : ℂ × ℂ, (φ p.1 * W η (h, p.1)) * (φ p.2 * W η (h, p.2)) ∂volume.prod volume := by
  rw [integral_prod_mul (fun x => φ x * W η (h, x)) fun x => φ x * W η (h, x), sq]; rfl

theorem tst_sq_int {η : ℝ} (hη : 0 < η) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun h => tst φ η h ^ 2) Q := by
  simp only [tst_sq]; exact (pair_int hη hφ hc).integral_prod_left

theorem tst_eq {η : ℝ} (hη : 0 < η) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ h, tst φ η h ^ 2 ∂Q = ∫ p : ℂ × ℂ, (φ p.1 * φ p.2) * cor η p ∂volume.prod volume := by
  simp only [tst_sq]
  rw [integral_integral_swap (pair_int hη hφ hc)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show ∫ h, (φ p.1 * W η (h, p.1)) * (φ p.2 * W η (h, p.2)) ∂Q =
    (φ p.1 * φ p.2) * ∫ h, W η (h, p.1) * W η (h, p.2) ∂Q
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun h => by ring)

theorem ae_ne : ∀ᵐ p : ℂ × ℂ ∂volume.prod volume, p.1 ≠ p.2 := by
  have hd : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae hd).2 (ae_of_all _ fun x => ?_)
  have h0 : ∀ᵐ z : ℂ, z ≠ x := by simp [ae_iff, measure_singleton]
  exact h0.mono fun z hz => hz.symm

/-- **The errors average out.** -/
theorem tst_tendsto (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun η => ∫ h, tst φ η h ^ 2 ∂Q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun η => ∫ p : ℂ × ℂ, (φ p.1 * φ p.2) * cor η p ∂volume.prod volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℂ × ℂ, (0 : ℝ) ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℂ × ℂ => |φ p.1| * |φ p.2| * K) ?_ ?_ ((pair_abs_int hφ hc).mul_const K) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hm : Measurable fun q : PlaneField × ℂ × ℂ => W η (q.1, q.2.1) * W η (q.1, q.2.2) :=
        ((measurable_W hη).comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((measurable_W hη).comp (measurable_fst.prodMk measurable_snd.snd))
      exact (((hφ.comp continuous_fst).mul (hφ.comp continuous_snd)).measurable.mul
        hm.stronglyMeasurable.integral_prod_left'.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (cor_le hη p) (by positivity)
    · filter_upwards [ae_ne] with p hp
      simpa only [mul_zero] using (cor_tendsto hp).const_mul (φ p.1 * φ p.2)
  rw [integral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (tst_eq hη hφ hc).symm

end CriticalFK.P357
