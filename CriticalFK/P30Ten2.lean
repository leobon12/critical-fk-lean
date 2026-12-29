import CriticalFK.P30Ten1
import CriticalFK.S16StatementsConformal

/-! P30: the second limit (small rectangles at a point of differentiability), the readings of the
three clauses of U8.5c, and the recovery of the distortion tensor. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- A similarity of the plane does not change the modulus. -/
theorem extremalLength_similar {q q' : Quadrilateral ℂ} (hq : q.Jordan) {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ s, q'.map s = a * q.map s + b) : extremalLength volume (q'.crossings true) =
      extremalLength volume (q.crossings true) := by
  have key : ∀ W : Set Square, q'.map '' W = (fun z => a * z + b) '' (q.map '' W) := fun W => by
    rw [image_image]; exact image_congr fun s _ => h s
  have hi : Function.Injective fun z : ℂ => a * z + b := fun z w h =>
    mul_left_cancel₀ ha (add_right_cancel h)
  rw [crossings_true, crossings_true, key, key, key]
  have hU : IsOpen (q.map '' sqO) := isOpen_domain hq
  refine conformal_open hU (by fun_prop) hi.injOn.bijOn_image _ _ (fun γ hγ => hγ.2.2)
    (fun γ hγ => hγ.2.2) (fun γ hγ => ?_) fun η hη => ?_
  · exact ⟨⟨fun t => a * γ t + b, by fun_prop⟩, ⟨mem_image_of_mem _ hγ.1, mem_image_of_mem _ hγ.2.1,
      fun t h0 h1 => mem_image_of_mem _ (hγ.2.2 t h0 h1)⟩, fun _ _ _ => rfl⟩
  · have back : ∀ {W : Set ℂ} {y : ℂ}, y ∈ (fun z => a * z + b) '' W → a⁻¹ * (y - b) ∈ W := by
      rintro W _ ⟨z, hz, rfl⟩
      simpa [inv_mul_cancel_left₀ ha] using hz
    refine ⟨⟨fun t => a⁻¹ * (η t - b), by fun_prop⟩,
      ⟨back hη.1, back hη.2.1, fun t h0 h1 => back (hη.2.2 t h0 h1)⟩, fun t _ _ => ?_⟩
    show η t = a * (a⁻¹ * (η t - b)) + b
    rw [mul_inv_cancel_left₀ ha, sub_add_cancel]

theorem inj_of_det {A : ℂ →L[ℝ] ℂ} (hd : (S16.differentialMatrix A).det ≠ 0) :
    Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hc := crs_map A 1 norm_one
  rw [mul_one] at hc
  rw [← hc] at hd
  have e : A z = z.re • A 1 + z.im • A Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [hz] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e1 e2
  simp only [crs] at hd
  apply Complex.ext
  · refine (mul_eq_zero.1 (?_ : z.re * _ = 0)).resolve_right hd
    linear_combination -(A Complex.I).im * e1 + (A Complex.I).re * e2
  · refine (mul_eq_zero.1 (?_ : z.im * _ = 0)).resolve_right hd
    linear_combination (A 1).im * e1 - (A 1).re * e2

theorem zeta_norm {L : ℝ} (hL : 0 < L) {v : ℂ} (hv : ‖v‖ = 1) (s : Square) :
    ‖zeta L v s‖ ≤ L + 1 := by
  rw [zeta_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hv, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  have h1 : |(s.1 : ℝ) - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [s.1.2.1, s.1.2.2]
  have h2 : |(s.2 : ℝ) - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [s.2.2.1, s.2.2.2]
  nlinarith

/-- **Second limit**: small rectangles at a point of differentiability. -/
theorem tendsto_small {G : ℂ → ℂ} {x : ℂ} {A : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G A x)
    (hd : (S16.differentialMatrix A).det ≠ 0) {L : ℝ} (hL : 0 < L) {v : ℂ} (hv : ‖v‖ = 1)
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) {q : ℕ → Quadrilateral ℂ}
    (hqJ : ∀ k, (q k).Jordan) (hq : ∀ k s, (q k).map s = G (x + (r k : ℂ) * zeta L v s)) :
    Tendsto (fun k => extremalLength volume ((q k).crossings true)) atTop
      (𝓝 (S16.linearRectangleEL A L v)) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have hrc : ∀ k, (r k : ℂ)⁻¹ ≠ 0 := fun k => inv_ne_zero (Complex.ofReal_ne_zero.2 (hr k).ne')
  let q' : ℕ → Quadrilateral ℂ := fun k =>
    ⟨⟨fun s => (r k : ℂ)⁻¹ * (q k).map s + -((r k : ℂ)⁻¹ * G x), by fun_prop⟩⟩
  let q₀ : Quadrilateral ℂ := ⟨⟨fun s => A (zeta L v s), by fun_prop⟩⟩
  have hq₀ : q₀.Jordan := (inj_of_det hd).comp (zeta_inj hL hv0)
  have hq' : ∀ k, (q' k).Jordan := fun k s t h =>
    hqJ k (mul_left_cancel₀ (hrc k) (add_right_cancel h))
  have e0 : S16.linearRectangleEL A L v = extremalLength volume (q₀.crossings true) := by
    obtain ⟨h1, h2, h3⟩ := zeta_image hL v 0 1
    rw [S16.linearRectangleEL, ← h1, ← h2, ← h3, image_image, image_image, image_image,
      crossings_true]
    simp only [Complex.ofReal_one, one_mul, zero_add]; rfl
  rw [e0]
  have hlim : TendstoUniformly (fun k => ((q' k).map : Square → ℂ)) q₀.map atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hη : 0 < ε / (2 * (L + 1)) := by positivity
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hG.isLittleO.def hη)
    have h2 : Tendsto (fun k => r k * (L + 1)) atTop (𝓝 0) := by
      simpa using hr0.mul_const (L + 1)
    filter_upwards [h2.eventually (gt_mem_nhds hδ)] with k hk s
    have hz := zeta_norm hL hv s
    set z := zeta L v s with hzdef
    have hn : ‖(r k : ℂ) * z‖ ≤ r k * (L + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).le]
      exact mul_le_mul_of_nonneg_left hz (hr k).le
    have h3 := h1 (x + (r k : ℂ) * z) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hn.trans_lt hk)
    rw [add_sub_cancel_left] at h3
    have h4 : A ((r k : ℂ) * z) = (r k : ℂ) * A z := by
      rw [← Complex.real_smul, map_smul, Complex.real_smul]
    have h5 : (q' k).map s - q₀.map s =
        (r k : ℂ)⁻¹ * (G (x + (r k : ℂ) * z) - G x - A ((r k : ℂ) * z)) := by
      show (r k : ℂ)⁻¹ * (q k).map s + -((r k : ℂ)⁻¹ * G x) - A z = _
      rw [hq, h4, mul_sub, mul_sub, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hr k).ne')]
      ring
    rw [dist_comm, dist_eq_norm, h5, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hr k).le]
    calc (r k)⁻¹ * ‖G (x + (r k : ℂ) * z) - G x - A ((r k : ℂ) * z)‖
        ≤ (r k)⁻¹ * (ε / (2 * (L + 1)) * (r k * (L + 1))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (inv_nonneg.2 (hr k).le)
          exact mul_le_mul_of_nonneg_left hn hη.le
      _ = ε / 2 := by have := (hr k).ne'; field_simp
      _ < ε := by linarith
  refine (quad_continuity q' q₀ hq' hq₀ hlim true).congr fun k => ?_
  exact extremalLength_similar (hqJ k) (hrc k) fun s => rfl

theorem norm_axis (i : Fin 4) : ‖S16.axis i‖ = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have k : ∀ a b : ℝ, a ^ 2 = 1 → b ^ 2 = 1 →
      ‖((a : ℂ) + (b : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)‖ = 1 := fun a b ha hb => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, Complex.norm_add_mul_I, ha, hb,
      show (1 : ℝ) + 1 = 2 by norm_num, div_self h2.ne']
  fin_cases i
  · exact norm_one
  · exact Complex.norm_I
  · have := k 1 1 (by norm_num) (by norm_num)
    simpa [S16.axis] using this
  · have := k (-1) 1 (by norm_num) (by norm_num)
    simpa [S16.axis] using this

/-- The profile in one direction, for one aspect ratio. -/
theorem limsup_profile {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) {x : ℂ} (hx : g (pt x) ≠ pole)
    (hdiff : DifferentiableAt ℝ (S16.planarVersion g) x)
    (hd : (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det ≠ 0) (N : ℕ) (i : Fin 4) :
    limsup (fun k => S16.rectangleProfile f x k N i) atTop =
      S16.linearRectangleEL (fderiv ℝ (S16.planarVersion g) x) ((N : ℝ) + 1) (S16.axis i) := by
  set L : ℝ := (N : ℝ) + 1 with hLdef
  have hL : 0 < L := by positivity
  set v := S16.axis i
  have hv : ‖v‖ = 1 := norm_axis i
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hopen : IsOpen {z : ℂ | g (pt z) ≠ pole} :=
    (isClosed_singleton (x := (pole : ST2.Sphere))).isOpen_compl.preimage
      (g.continuous.comp isOpenEmbedding_pt.continuous)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hopen x hx
  have h2 : Tendsto (fun k => r k * (L + 1)) atTop (𝓝 0) := by
    simpa using hr0.mul_const (L + 1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hδ))
  have hp : ∀ k s, g (pt (x + (r (k + K) : ℂ) * zeta L v s)) ≠ pole := fun k s => by
    refine hb ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr _).le]
    exact (mul_le_mul_of_nonneg_left (zeta_norm hL hv s) (hr _).le).trans_lt
      (hK _ (Nat.le_add_left _ _))
  let q : ℕ → Quadrilateral ℂ := fun k => ⟨⟨fun s => val (g (pt (x + (r (k + K) : ℂ) *
    zeta L v s))), continuous_iff_continuousAt.2 fun s => ContinuousAt.comp
      (f := fun s => g (pt (x + (r (k + K) : ℂ) * zeta L v s))) (continuousAt_val (hp k s))
      ((g.continuous.comp (isOpenEmbedding_pt.continuous.comp (by fun_prop))).continuousAt)⟩⟩
  have hqJ : ∀ k, (q k).Jordan := fun k s t h => by
    have h1 : val (g (pt (x + (r (k + K) : ℂ) * zeta L v s))) =
      val (g (pt (x + (r (k + K) : ℂ) * zeta L v t))) := h
    have h3 := congrArg pt h1
    rw [pt_val (hp k s), pt_val (hp k t)] at h3
    have h4 := isOpenEmbedding_pt.injective (g.injective h3)
    exact zeta_inj hL hv0 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr _).ne')
      (add_left_cancel h4))
  have hprof : ∀ k, S16.rectangleProfile f x (k + K) N i =
      extremalLength volume ((q k).crossings true) := fun k =>
    (tendsto_reading hfg hL hv0 x (hr (k + K)) (hp k) (q := q k) fun s => rfl).limsup_eq
  have hlim := tendsto_small hdiff.hasFDerivAt hd hL hv (fun k => hr (k + K))
    ((tendsto_add_atTop_iff_nat K).2 hr0) hqJ fun k s => rfl
  refine Tendsto.limsup_eq ((tendsto_add_atTop_iff_nat K).1 ?_)
  exact hlim.congr fun k => (hprof k).symm

/-- The directional reader of the limit. -/
theorem directional_eq {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) {x : ℂ} (hx : g (pt x) ≠ pole)
    (hdiff : DifferentiableAt ℝ (S16.planarVersion g) x)
    (hd : (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det ≠ 0) (i : Fin 4) :
    S16.directionalReader (S16.rectangleProfile f x) i =
      ‖fderiv ℝ (S16.planarVersion g) x (S16.axis i)‖ ^ 2 /
        |(S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det| := by
  rw [S16.directionalReader]
  simp only [fun N => limsup_profile hfg hx hdiff hd N i]
  rw [(linear_limit _ (S16.axis i) hd (norm_axis i)).limsup_eq, ENNReal.toReal_ofReal]
  positivity

theorem recovery {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) {x : ℂ} (hx : g (pt x) ≠ pole)
    (hdiff : DifferentiableAt ℝ (S16.planarVersion g) x)
    (hd : (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det ≠ 0) :
    S16.tensorReader (S16.rectangleProfile f x) = S16.fieldDistortion (S16.planarVersion g) x := by
  have hq := directional_eq hfg hx hdiff hd
  set A := fderiv ℝ (S16.planarVersion g) x with hA
  set D := |(S16.differentialMatrix A).det|
  set a := A 1
  set b := A Complex.I
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  have n : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have a2 : A (S16.axis 2) = (Real.sqrt 2)⁻¹ • (a + b) := by
    rw [← map_add, ← map_smul]; congr 1
    show (1 + Complex.I) / (Real.sqrt 2 : ℂ) = _
    rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]
  have a3 : A (S16.axis 3) = (Real.sqrt 2)⁻¹ • (b - a) := by
    rw [← map_sub, ← map_smul]; congr 1
    show (-1 + Complex.I) / (Real.sqrt 2 : ℂ) = _
    rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]; ring
  have q0 : S16.directionalReader (S16.rectangleProfile f x) 0 = ‖a‖ ^ 2 / D := hq 0
  have q1 : S16.directionalReader (S16.rectangleProfile f x) 1 = ‖b‖ ^ 2 / D := hq 1
  have q2 := hq 2
  have q3 := hq 3
  have hoff : (S16.directionalReader (S16.rectangleProfile f x) 2 -
      S16.directionalReader (S16.rectangleProfile f x) 3) / 2 =
      D⁻¹ * (a.re * b.re + a.im * b.im) := by
    rw [q2, q3, a2, a3, n, n]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    rw [div_eq_mul_inv _ D, div_eq_mul_inv _ D]
    linear_combination (2 * D⁻¹ * (a.re * b.re + a.im * b.im)) * h2
  have ha : ∀ i j, S16.fieldDistortion (S16.planarVersion g) x i j =
      D⁻¹ * ((S16.differentialMatrix A).transpose * S16.differentialMatrix A) i j := fun i j => rfl
  ext i j
  rw [ha]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j
  · show S16.directionalReader (S16.rectangleProfile f x) 0 = D⁻¹ * (a.re * a.re + a.im * a.im)
    rw [q0, n, div_eq_inv_mul]
  · show (S16.directionalReader (S16.rectangleProfile f x) 2 -
      S16.directionalReader (S16.rectangleProfile f x) 3) / 2 = D⁻¹ * (a.re * b.re + a.im * b.im)
    exact hoff
  · show (S16.directionalReader (S16.rectangleProfile f x) 2 -
      S16.directionalReader (S16.rectangleProfile f x) 3) / 2 = D⁻¹ * (b.re * a.re + b.im * a.im)
    rw [hoff]; ring
  · show S16.directionalReader (S16.rectangleProfile f x) 1 = D⁻¹ * (b.re * b.re + b.im * b.im)
    rw [q1, n, div_eq_inv_mul]

/-- The reader is measurable for the germ: a finite part of the radii does not matter. -/
theorem reader_measurable (Ω : Type) (R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞) :
    @Measurable Ω (Matrix (Fin 2) (Fin 2) ℝ) (S16.rectangleGerm R) inferInstance
      (fun ω => S16.tensorReader (R ω)) := by
  have hdir : ∀ i, Measurable fun R : ℕ → ℕ → Fin 4 → ℝ≥0∞ => S16.directionalReader R i := by
    intro i
    refine Measurable.ennreal_toReal (Measurable.limsup fun N => ?_)
    refine Measurable.div_const (Measurable.limsup fun k => ?_) _
    exact ((measurable_pi_apply i).comp ((measurable_pi_apply N).comp (measurable_pi_apply k)))
  have hT : Measurable (S16.tensorReader : (ℕ → ℕ → Fin 4 → ℝ≥0∞) → Matrix (Fin 2) (Fin 2) ℝ) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hdir 0
    · exact ((hdir 2).sub (hdir 3)).div_const 2
    · exact ((hdir 2).sub (hdir 3)).div_const 2
    · exact hdir 1
  intro B hB
  rw [S16.rectangleGerm, MeasurableSpace.measurableSet_iInf]
  intro j
  refine ⟨S16.tensorReader ⁻¹' B, hT hB, ?_⟩
  ext ω
  have key : S16.tensorReader (fun k N i => if (N + 2) * (j + 1) ≤ k + 1 then R ω k N i else 0) =
      S16.tensorReader (R ω) := by
    have : S16.directionalReader (fun k N i => if (N + 2) * (j + 1) ≤ k + 1 then R ω k N i else 0) =
        S16.directionalReader (R ω) := by
      funext i
      simp only [S16.directionalReader]
      congr 2
      funext N
      congr 1
      refine limsup_congr ?_
      filter_upwards [eventually_ge_atTop ((N + 2) * (j + 1))] with k hk
      rw [if_pos (by omega)]
    simp only [S16.tensorReader, this]
  simp only [mem_preimage, key]

/-- The sphere is compact, so the metric of ST3 and the chordal metric have the same uniformity. -/
theorem uniformity_eq : (@PseudoMetricSpace.toUniformSpace ST2.Sphere
      (@MetricSpace.toPseudoMetricSpace ST2.Sphere ST3.sphereMetric)) =
    @PseudoMetricSpace.toUniformSpace ST2.Sphere
      (@MetricSpace.toPseudoMetricSpace ST2.Sphere IGBlueprint.Lib.CurveBorel.sphMetric) :=
  unique_uniformity_of_compact rfl rfl

theorem tensor_recovery : S16.U8_5c := by
  refine ⟨fun A v hd hv => linear_limit A v hd hv, fun f g hfg x hx hdiff hd => ?_,
    reader_measurable⟩
  rw [uniformity_eq] at hfg
  exact recovery hfg hx hdiff hd

end CriticalFK.P30
