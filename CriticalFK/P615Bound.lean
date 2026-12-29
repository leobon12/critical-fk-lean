import CriticalFK.P615Class

/-! P615: the two sides of the comparison are finite, and they scale with the perimeter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {n : ℕ} {M ε : ℝ} {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞}

/-- The integrand of one side. -/
def side (F : Rim → ℝ≥0∞) (G₁ G₂ : Core → ℝ≥0∞) (q : Rim × Core) : ℝ≥0∞ := F q.1 * (G₁ q.2 * nmean G₂ (per q.2))
def A (C : CutReader n) (l : ℝ) (F : Rim → ℝ≥0∞) (G₁ G₂ : Core → ℝ≥0∞) : ℝ≥0∞ := C.cutInt l (side F G₁ G₂)

theorem measurable_side (hF : Measurable F) (h1 : Measurable G₁) (h2 : Measurable G₂) : Measurable (side F G₁ G₂) :=
  (hF.comp measurable_fst).mul ((h1.comp measurable_snd).mul (((measurable_nmean h2).comp measurable_per).comp measurable_snd))

theorem Test.symm (T : Test M ε F G₁ G₂) : Test M ε F G₂ G₁ := ⟨T.pos, T.mF, T.m2, T.m1, T.le, T.far, T.le2, T.le1⟩

/-- **Both sides are at most `l²` times a constant.** -/
theorem A_le (hA : AreaSplit) (C : CutReader n) (hM : 1 ≤ M) (T : Test M ε F G₁ G₂) {l : ℝ} (hl : 0 < l) :
    A C l F G₁ G₂ ≤ ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal (Real.log (2 * M)) * ENNReal.ofReal (Real.log M)) := by
  obtain ⟨E, hE, hs⟩ := hA n
  have he := T.pos
  let S : Set Core := {y | ENNReal.ofReal ε ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal (2 * M * ε)}
  have mS : MeasurableSet S := (measurableSet_le measurable_const measurable_massI).inter (measurableSet_le measurable_massI measurable_const)
  have key : ∀ y ∈ C.good, y ∈ E → ∀ t ∈ Ico (0 : ℝ) 1, side F G₁ G₂ (C.at' y (C.base y) t) ≤ S.indicator (fun _ => ENNReal.ofReal (Real.log M)) y := by
    intro y hy hyE t ht
    have H := CutReader.at_hole hy (C.mbas y hy) ht
    obtain ⟨-, -, h1, h2⟩ := hs y hyE _ _ _ _ H
    set q := C.at' y (C.base y) t
    by_cases hF : ENNReal.ofReal (M * ε) < rimArea q.1
    · rw [side, T.far _ hF, zero_mul]; exact zero_le
    have hG := T.le1 q.2
    unfold win01 at hG
    split_ifs at hG with hw
    · have hyS : y ∈ S := by
        refine ⟨hw.1.trans h1, h2.trans ((add_le_add (not_lt.1 hF) hw.2).trans ?_)⟩
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [indicator_of_mem hyS]
      calc side F G₁ G₂ q ≤ 1 * (1 * ENNReal.ofReal (Real.log M)) :=
            mul_le_mul' (T.le _) (mul_le_mul' hG (nmean_le hM he T.le2 _))
        _ = _ := by rw [one_mul, one_mul]
    · rw [side, le_zero_iff.1 hG, zero_mul, mul_zero]; exact zero_le
  calc A C l F G₁ G₂ ≤ ∫⁻ y, S.indicator (fun _ => ENNReal.ofReal (Real.log M)) y ∂coreLaw l := by
        refine lintegral_mono_ae ?_
        filter_upwards [C.full.2 l hl, hE.2 l hl] with y hy hyE
        calc _ ≤ ∫⁻ _ in Ico (0 : ℝ) 1, S.indicator (fun _ => ENNReal.ofReal (Real.log M)) y :=
              setLIntegral_mono' measurableSet_Ico fun t ht => key y hy hyE t ht
          _ = _ := by rw [lintegral_const, CutReader.unit_mass, mul_one]
    _ = ENNReal.ofReal (Real.log M) * coreLaw l S := lintegral_indicator_const mS _
    _ ≤ ENNReal.ofReal (Real.log M) * ENNReal.ofReal (l ^ 2 * Real.log (2 * M * ε / ε)) :=
        mul_le_mul_right (window_mass hl he (by nlinarith)) _
    _ = _ := by
        rw [mul_div_cancel_right₀ _ he.ne', ENNReal.ofReal_mul (sq_nonneg l)]; ring

/-! ## Scaling -/

theorem measurable_shiftCore (c : ℝ) : Measurable (shiftCore c) := ((P230.measurable_shift_const c).comp measurable_fst).prodMk measurable_snd

theorem measurable_shiftRim (c : ℝ) : Measurable (shiftRim c) := by
  refine measurable_fst.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun n => ?_) measurable_snd.snd)
  exact Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
    ((P230.measurable_shift_const c).comp ((measurable_pi_apply n).comp measurable_snd.fst)) measurable_const

theorem rimArea_shift (c : ℝ) (O : Rim) : rimArea (shiftRim c O) = ENNReal.ofReal (Real.exp (2 * c)) * rimArea O := by
  unfold rimArea
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  show (if ‖O.1‖ ≤ radius n then S49.mass 2 (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else 0) else 0) = _
  split_ifs with h
  · exact mass_shift _ _
  · simp

theorem per_shift (c : ℝ) (I : Core) : per (shiftCore c I) = Real.exp c * per I := by
  show (perim 2 (shift I.1 c)).toReal = _
  rw [perim_shift one_pos_r, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]; rfl

theorem coreLaw_scale {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    coreLaw (s * l) = ENNReal.ofReal (s ^ 2) • (coreLaw l).map (shiftCore (Real.log s)) := by
  haveI := (P601.E1_marks_of l hl).1
  have h := (P601.E1_marks_of l hl).2.2.2.2.1 s hs
  have e : (coreLaw l).map (shiftCore (Real.log s)) = ((discLaw 2 l).map fun h => shift h (Real.log s)).prod nest := by
    have := Measure.map_prod_map (discLaw 2 l) nest (P230.measurable_shift_const (U := pWin) (Real.log s)) measurable_id
    rw [Measure.map_id] at this
    rw [this]; rfl
  rw [e, coreLaw, h, Measure.prod_smul_left]

theorem nmean_shift {G : Core → ℝ≥0∞} (hG : Measurable G) {s : ℝ} (hs : 0 < s) (m : ℝ) :
    nmean (fun I => G (shiftCore (Real.log s) I)) m = nmean G (s * m) := by
  unfold nmean
  by_cases hm : 0 < m
  · rw [ite_eq_left hm, ite_eq_left (mul_pos hs hm), coreLaw_scale hm hs, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hG (measurable_shiftCore _), mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
    exact (ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).symm
  · rw [ite_eq_right hm, ite_eq_right (fun h => hm ((mul_pos_iff_of_pos_left hs).1 h))]

theorem Test.scale (T : Test M ε F G₁ G₂) {s : ℝ} (hs : 0 < s) :
    Test M (ε / s ^ 2) (fun O => F (shiftRim (Real.log s) O)) (fun I => G₁ (shiftCore (Real.log s) I)) (fun I => G₂ (shiftCore (Real.log s) I)) := by
  have h2 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hs, pow_two]
  have hs2 : 0 < s ^ 2 := by positivity
  have hw : ∀ I, win01 M ε (shiftCore (Real.log s) I) = win01 M (ε / s ^ 2) I := by
    intro I
    unfold win01
    have e : S49.mass 2 (shiftCore (Real.log s) I).1 = ENNReal.ofReal (s ^ 2) * S49.mass 2 I.1 := by rw [← h2]; exact mass_shift _ _
    have k1 : ENNReal.ofReal ε = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (ε / s ^ 2) := by
      rw [← ENNReal.ofReal_mul hs2.le, mul_div_cancel₀ _ hs2.ne']
    have k2 : ENNReal.ofReal (M * ε) = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (M * (ε / s ^ 2)) := by
      rw [← ENNReal.ofReal_mul hs2.le]; congr 1; field_simp
    have h0 := (ENNReal.ofReal_pos.2 hs2).ne'
    simp only [e, k1, k2, ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top]
  refine ⟨by have := T.pos; positivity, T.mF.comp (measurable_shiftRim _), T.m1.comp (measurable_shiftCore _), T.m2.comp (measurable_shiftCore _),
    fun O => T.le _, fun O hO => T.far _ ?_, fun I => hw I ▸ T.le1 _, fun I => hw I ▸ T.le2 _⟩
  rw [rimArea_shift, h2, show M * ε = s ^ 2 * (M * (ε / s ^ 2)) by field_simp, ENNReal.ofReal_mul hs2.le]
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hs2).ne' ENNReal.ofReal_ne_top).2 hO

/-- The cut of the shifted core at the point with the same label. -/
theorem at_shift {C : CutReader n} {y : Core} {c : ℝ} (hy : y ∈ C.good) (hy' : shiftCore c y ∈ C.good) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    C.base y ∈ flat (C.loop (shiftCore c y)).trace ∧
      C.at' (shiftCore c y) (C.base y) t = (shiftRim c (C.at' y (C.base y) t).1, shiftCore c (C.at' y (C.base y) t).2) := by
  have hh := CutReader.read hy' (hole_shift (C.hole y hy _ (C.mbas y hy)) c)
  refine ⟨hh.2.1, ?_⟩
  have hL : AtLabel (C.loop (shiftCore c y)) (C.base y) (C.cut (shiftCore c y, C.base y)).2 t (C.pos (y, C.base y, t)) := by
    obtain ⟨b, hb, e⟩ := CutReader.pos_label hy (C.mbas y hy) ht
    have e5 : label 2 (shiftCore c (C.cut (y, C.base y)).2).1 t = label 2 (C.cut (y, C.base y)).2.1 t := label_shift one_pos_r _ _
    rw [← hh.1, hh.2.2]
    exact ⟨b, hb, e.trans (congrArg b e5.symm)⟩
  have e := CutReader.label_pos hy' hh.2.1 ht hL
  have hr := CutReader.read hy' (hole_shift (CutReader.at_hole hy (C.mbas y hy) ht) c)
  show C.cut (shiftCore c y, C.pos (shiftCore c y, C.base y, t)) = _
  rw [← e]; exact hr.2.2

/-- **The comparison at the perimeter `s l` is the one at `l`.** -/
theorem A_scale (C : CutReader n) (hF : Measurable F) (h1 : Measurable G₁) (h2 : Measurable G₂) {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    A C (s * l) F G₁ G₂ = ENNReal.ofReal (s ^ 2) *
      A C l (fun O => F (shiftRim (Real.log s) O)) (fun I => G₁ (shiftCore (Real.log s) I)) (fun I => G₂ (shiftCore (Real.log s) I)) := by
  have mΦ := measurable_side hF h1 h2
  have mI : Measurable fun y => ∫⁻ t in Ico (0 : ℝ) 1, side F G₁ G₂ (C.at' y (C.base y) t) :=
    (mΦ.comp C.measurable_base_at).lintegral_prod_right'
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  unfold A CutReader.cutInt
  rw [coreLaw_scale hl hs, lintegral_smul_measure, smul_eq_mul, lintegral_map mI (measurable_shiftCore _)]
  congr 1
  have hg : ∀ᵐ y ∂coreLaw l, shiftCore (Real.log s) y ∈ C.good := by
    have h := C.full.2 (s * l) (mul_pos hs hl)
    rw [coreLaw_scale hl hs] at h
    exact ae_of_ae_map (measurable_shiftCore _).aemeasurable ((Measure.ae_ennreal_smul_measure_iff h0).1 h)
  refine lintegral_congr_ae ?_
  filter_upwards [C.full.2 l hl, hg] with y hy hy'
  have hb := (at_shift hy hy' (left_mem_Ico.2 one_pos)).1
  rw [CutReader.root_int hy' (C.mbas _ hy') hb mΦ]
  refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  show side F G₁ G₂ (C.at' (shiftCore (Real.log s) y) (C.base y) t) = _
  rw [(at_shift hy hy' ht).2]
  show F _ * (G₁ _ * nmean G₂ (per (shiftCore (Real.log s) _))) = F _ * (G₁ _ * nmean _ (per _))
  rw [per_shift, Real.exp_log hs, nmean_shift h2 hs]

end CriticalFK.P615
