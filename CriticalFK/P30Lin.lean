import CriticalFK.P30Quad
import CriticalFK.S16DefsConformal

/-! P30: long rectangles after a linear map: the extremal length per unit of length tends to
`‖A v‖² / |det A|`. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

/-- The point of a rectangle with half sides `L/2`, `1/2` and direction `v`. -/
def rpt (_L : ℝ) (v : ℂ) (s t : ℝ) : ℂ := (s : ℂ) * v + (t : ℂ) * (Complex.I * v)

theorem mem_rect {L : ℝ} {v z : ℂ} : z ∈ S16.rectangle 0 1 L v ↔
    ∃ s ∈ Ioo (-L / 2) (L / 2), ∃ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), z = rpt L v s t := by
  simp [S16.rectangle, rpt]

theorem map_rpt (A : ℂ →L[ℝ] ℂ) (L : ℝ) (v : ℂ) (s t : ℝ) :
    A (rpt L v s t) = s • A v + t • A (Complex.I * v) := by
  rw [rpt, map_add, ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul]

theorem crs_map (A : ℂ →L[ℝ] ℂ) (v : ℂ) (hv : ‖v‖ = 1) :
    crs (A v) (A (Complex.I * v)) = (S16.differentialMatrix A).det := by
  have e1 : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have e2 : Complex.I * v = (-v.im) • (1 : ℂ) + v.re • Complex.I := by
    apply Complex.ext <;> simp
  have hn : v.re * v.re + v.im * v.im = 1 := by
    have := Complex.normSq_eq_norm_sq v
    rw [hv, Complex.normSq_apply] at this; simpa using this
  have f1 : A v = v.re • A 1 + v.im • A Complex.I := by
    conv_lhs => rw [e1]
    rw [map_add, map_smul, map_smul]
  have f2 : A (Complex.I * v) = (-v.im) • A 1 + v.re • A Complex.I := by
    rw [e2, map_add, map_smul, map_smul]
  rw [f1, f2, Matrix.det_fin_two]
  simp only [crs, S16.differentialMatrix, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination ((A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) * hn

/-- The volume of the image of a rectangle. -/
theorem volume_image_rect (A : ℂ →L[ℝ] ℂ) {L : ℝ} (hL : 0 < L) (v : ℂ) :
    volume (A '' S16.rectangle 0 1 L v) ≤
      ENNReal.ofReal (|crs (A v) (A (Complex.I * v))| * L) := by
  let B : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight (A v) + Complex.imCLM.smulRight (A (Complex.I * v))
  have hB : ∀ z, B z = z.re • A v + z.im • A (Complex.I * v) := fun z => rfl
  have hdet : B.det = crs (A v) (A (Complex.I * v)) := by
    have : (B : ℂ →ₗ[ℝ] ℂ).det = crs (A v) (A (Complex.I * v)) := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hB, crs]
      ring
    exact this
  have hsub : A '' S16.rectangle 0 1 L v ⊆ B '' boxO (L / 2) (1 / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_rect.1 hz
    refine ⟨⟨s, t⟩, ⟨⟨by linarith [hs.1], hs.2⟩, by linarith [ht.1], ht.2⟩, ?_⟩
    rw [map_rpt, hB]
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_image_continuousLinearMap,
    show LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) = crs (A v) (A (Complex.I * v)) from hdet]
  refine (mul_le_mul_right (volume_boxO_le (by positivity)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring

theorem isOpen_rect {A : ℂ →L[ℝ] ℂ} {v : ℂ} {L : ℝ} (h : crs (A v) (A (Complex.I * v)) ≠ 0) :
    IsOpen (A '' S16.rectangle 0 1 L v) := by
  have hb : (S16.rectangle 0 1 L v) = (fun p : ℝ × ℝ => rpt L v p.1 p.2) ''
      (Ioo (-L / 2) (L / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext z; rw [mem_rect]; constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact ⟨s, hs, t, ht, rfl⟩
  rw [hb, image_image]
  set a := A v
  set b := A (Complex.I * v)
  -- the coordinates are linear functions of the point
  have : (fun p : ℝ × ℝ => A (rpt L v p.1 p.2)) '' (Ioo (-L / 2) (L / 2) ×ˢ
      Ioo (-1 / 2 : ℝ) (1 / 2)) = (fun z : ℂ => (crs z b / crs a b, crs a z / crs a b)) ⁻¹'
        (Ioo (-L / 2) (L / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext z; constructor
    · rintro ⟨⟨s, t⟩, h1, rfl⟩
      simp only [map_rpt, mem_preimage]
      have e1 : crs (s • a + t • b) b / crs a b = s := by
        rw [div_eq_iff h]; simp [crs]; ring
      have e2 : crs a (s • a + t • b) / crs a b = t := by
        rw [div_eq_iff h]; simp [crs]; ring
      change (crs (s • a + t • b) b / crs a b, crs a (s • a + t • b) / crs a b) ∈ _
      rw [e1, e2]; exact h1
    · intro h1
      refine ⟨_, h1, ?_⟩
      simp only [map_rpt]
      change (crs z b / crs a b) • a + (crs a z / crs a b) • b = z
      have h' : a.re * b.im - a.im * b.re ≠ 0 := h
      apply Complex.ext
      · simp only [crs, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h']; ring
      · simp only [crs, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h']; ring
  rw [this]
  refine (isOpen_Ioo.prod isOpen_Ioo).preimage ?_
  unfold crs; fun_prop

theorem linear_upper (A : ℂ →L[ℝ] ℂ) {L : ℝ} (hL : 0 < L) (v : ℂ)
    (h : crs (A v) (A (Complex.I * v)) ≠ 0) : S16.linearRectangleEL A L v ≤
      ENNReal.ofReal (L * ‖A v‖ ^ 2 / |crs (A v) (A (Complex.I * v))|) := by
  set a := A v with ha
  set b := A (Complex.I * v) with hb
  have hcr : crs b (L • a) = -(L * crs a b) := by simp [crs]; ring
  have hne : crs b (L • a) ≠ 0 := by rw [hcr]; exact neg_ne_zero.2 (mul_ne_zero hL.ne' h)
  have key := extremalLength_le_parallelogram (Γ := crossingFamily (A '' S16.rectangle 0 1 L v)
    (A '' S16.rectangleEnd 0 1 L v (-1)) (A '' S16.rectangleEnd 0 1 L v 1))
    ((-L / 2) • a + (-1 / 2 : ℝ) • b) b (L • a) hne (fun s hs => ?_)
  · refine key.trans (le_of_eq ?_)
    congr 1
    rw [hcr, abs_neg, abs_mul, abs_of_pos hL, norm_smul, Real.norm_of_nonneg hL.le]
    have := abs_pos.2 h
    field_simp
  · have hval : ∀ t : Time, seg ((-L / 2) • a + (-1 / 2 : ℝ) • b + s • b) (L • a) t =
        A (rpt L v (-L / 2 + t * L) (-1 / 2 + s)) := fun t => by
      rw [map_rpt]
      show (-L / 2) • a + (-1 / 2 : ℝ) • b + s • b + (t : ℝ) • (L • a) = _
      rw [add_smul, add_smul, smul_smul]; abel
    refine ⟨?_, ?_, fun t h0 h1 => ?_⟩
    · rw [hval]
      refine mem_image_of_mem A ⟨-1 / 2 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp only [rpt]; push_cast; ring
    · rw [hval]
      refine mem_image_of_mem A ⟨-1 / 2 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp only [rpt]; push_cast; ring
    · rw [hval]
      exact mem_image_of_mem A (mem_rect.2 ⟨_, ⟨by nlinarith, by nlinarith⟩, _,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)

theorem linear_lower (A : ℂ →L[ℝ] ℂ) {L : ℝ} (hL : 0 < L) (v : ℂ)
    (h : crs (A v) (A (Complex.I * v)) ≠ 0) :
    ENNReal.ofReal (L * ‖A v‖ - ‖A (Complex.I * v)‖) ^ 2 /
      ENNReal.ofReal (|crs (A v) (A (Complex.I * v))| * L) ≤ S16.linearRectangleEL A L v := by
  refine le_extremalLength_const (isOpen_rect h).measurableSet (fun γ hγ => hγ.2.2)
    (fun γ hγ => ?_) (ENNReal.ofReal_pos.2 (mul_pos (abs_pos.2 h) hL)).ne' ENNReal.ofReal_ne_top
    (volume_image_rect A hL v) exists_density_univ
  obtain ⟨z0, ⟨t0, ht0, e0⟩, f0⟩ := hγ.1
  obtain ⟨z1, ⟨t1, ht1, e1⟩, f1⟩ := hγ.2.1
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have g0 : γ ⟨0, by norm_num⟩ = (-L / 2) • A v + t0 • A (Complex.I * v) := by
    rw [← f0, e0, ← map_rpt A L]; congr 1; simp only [rpt]; push_cast; ring
  have g1 : γ ⟨1, by norm_num⟩ = (L / 2) • A v + t1 • A (Complex.I * v) := by
    rw [← f1, e1, ← map_rpt A L]; congr 1; simp only [rpt]; push_cast; ring
  rw [g0, g1]
  have e : (L / 2) • A v + t1 • A (Complex.I * v) - ((-L / 2) • A v + t0 • A (Complex.I * v)) =
      L • A v - (t0 - t1) • A (Complex.I * v) := by
    have : L • A v = (L / 2) • A v - (-L / 2) • A v := by rw [← sub_smul]; congr 1; ring
    rw [this, sub_smul]; abel
  rw [e]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hL.le, Real.norm_eq_abs]
  have : |t0 - t1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
  nlinarith [norm_nonneg (A (Complex.I * v))]

/-- **First clause of U8.5c.** -/
theorem linear_limit (A : ℂ →L[ℝ] ℂ) (v : ℂ) (hd : (S16.differentialMatrix A).det ≠ 0)
    (hv : ‖v‖ = 1) : Tendsto (fun N : ℕ => S16.linearRectangleEL A ((N : ℝ) + 1) v /
      ENNReal.ofReal ((N : ℝ) + 1)) atTop
      (𝓝 (ENNReal.ofReal (‖A v‖ ^ 2 / |(S16.differentialMatrix A).det|))) := by
  have hc := crs_map A v hv
  rw [← hc] at hd ⊢
  set D := |crs (A v) (A (Complex.I * v))| with hD
  have hD0 : 0 < D := abs_pos.2 hd
  have hN : ∀ N : ℕ, (0 : ℝ) < (N : ℝ) + 1 := fun N => by positivity
  set b := ‖A (Complex.I * v)‖
  have hlow : Tendsto (fun N : ℕ => ENNReal.ofReal
      ((max (‖A v‖ - b * (1 / ((N : ℝ) + 1))) 0) ^ 2 / D)) atTop
      (𝓝 (ENNReal.ofReal (‖A v‖ ^ 2 / D))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.div_const ?_ D)
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b).const_sub ‖A v‖
    have h2 := (h1.max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2
    rwa [mul_zero, sub_zero, max_eq_left (norm_nonneg _)] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N => ?_)
    fun N => ?_
  · have h1 := linear_lower A (hN N) v hd
    rw [← hD] at h1
    have hL := hN N
    set L := (N : ℝ) + 1
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right h1 _)
    have e : ENNReal.ofReal (L * ‖A v‖ - b) =
        ENNReal.ofReal (L * max (‖A v‖ - b * (1 / L)) 0) := by
      rw [mul_max_of_nonneg _ _ hL.le, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero,
        max_eq_left zero_le]
      congr 1; field_simp
    rw [e, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_div_of_pos hL]
    congr 1; field_simp
  · have h1 := linear_upper A (hN N) v hd
    rw [← hD] at h1
    have hL := hN N
    set L := (N : ℝ) + 1
    refine (ENNReal.div_le_div_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hL]
    congr 1; field_simp

end CriticalFK.P30
