import CriticalFK.P435State

/-! P435, second cut, part 18: the smoothed readings by area as integrals of continuous functions of the state. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P435

/-- The state of a field, without change of chart. -/
def st0 (g : HField) : S04.DiskState := S04.diskState 2 (chg 2 quantumStrip Complex.exp g)

theorem measurable_st0 : Measurable st0 := (P282.measurable_diskState 2).comp (measurable_chg 2 S06P9.conf_exp)

/-- The total area. -/
def ms (d : S04.DiskState) : ℝ := (d.2.1.mass : ℝ)
/-- The weight. -/
def aK (m : ℕ) (y : ℝ) (d : S04.DiskState) : ℝ := ∫ u, kd m y u ∂(d.2.1 : Measure ℂ)
/-- The test of the dilated field. -/
def fT (l : List Cj) (y : ℝ) (d : S04.DiskState) : ℝ := tr l (dl (Real.exp y) (chg 2 hWin Complex.log d.1))

theorem ms_cont : Continuous ms := by
  unfold ms
  exact NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd.fst)

theorem ms_nonneg (d : S04.DiskState) : 0 ≤ ms d := NNReal.coe_nonneg _

def kb (m : ℕ) (y : ℝ) : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (kd m y) (kd_cont m y) (m + 1) fun u => by
  rw [Real.norm_eq_abs, abs_of_nonneg (kd_nonneg m y u)]; exact kd_le m y u

theorem aK_cont (m : ℕ) (y : ℝ) : Continuous (aK m y) :=
  (FiniteMeasure.continuous_integral_boundedContinuousFunction (kb m y)).comp continuous_snd.fst

theorem aK_nonneg (m : ℕ) (y : ℝ) (d : S04.DiskState) : 0 ≤ aK m y d := integral_nonneg (kd_nonneg m y)

theorem kd_int (m : ℕ) (y : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ] : Integrable (kd m y) μ :=
  Integrable.of_bound (kd_cont m y).aestronglyMeasurable (m + 1) (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kd_nonneg m y u)]; exact kd_le m y u)

theorem aK_le (m : ℕ) (y : ℝ) (d : S04.DiskState) : aK m y d ≤ (m + 1) * ms d := by
  unfold aK ms
  calc _ ≤ ∫ _, ((m : ℝ) + 1) ∂(d.2.1 : Measure ℂ) := integral_mono (kd_int m y _) (integrable_const _) fun u => kd_le m y u
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]; rfl

theorem fT_mem (l : List Cj) (y : ℝ) (d : S04.DiskState) : 0 ≤ fT l y d ∧ fT l y d ≤ 1 := tr_mem l _

theorem chart_cont {f : ℂ → ℂ} (hf : Conf f hWin quantumStrip) (φ : HTest) : Continuous fun k : S04.StripField => chg 2 hWin f k φ := by
  obtain ⟨P, -, -, hP⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues hf.diff hf.inj hf.maps
  have e : (fun k : S04.StripField => chg 2 hWin f k φ) = fun k => k (P φ) + ∫ z, corr 2 f z * φ z := funext fun k => hP _ (hf.corr_cont _) k φ
  rw [e]
  have h : Continuous fun k : S04.StripField => k (P φ) := (continuous_apply (P φ)).comp continuous_induced_dom
  exact h.add continuous_const

theorem fT_cont (l : List Cj) (y : ℝ) : Continuous (fT l y) := by
  have h : ∀ φ : HTest, Continuous fun d : S04.DiskState => dl (Real.exp y) (chg 2 hWin Complex.log d.1) φ := fun φ => by
    have hc := S06P9.conf_log.comp (conf_mul_half (Real.exp_pos y))
    have e : ∀ k : S04.StripField, dl (Real.exp y) (chg 2 hWin Complex.log k) = chg 2 hWin (Complex.log ∘ mulChart (Real.exp y : ℝ)) k := fun k =>
      chg_comp 2 S06P9.conf_log (conf_mul_half (Real.exp_pos y)) k
    simp only [e]
    exact (chart_cont hc φ).comp continuous_fst
  unfold fT tr
  exact continuous_list_prod _ fun c _ => differentiable_sigmoid.continuous.comp (h _)

variable {g : HField}

theorem fT_st0 (l : List Cj) (y : ℝ) (g : HField) : fT l y (st0 g) = tr l (dl (Real.exp y) g) := by
  have : chg 2 hWin Complex.log (st0 g).1 = g := S06P9.ofStrip_toStrip 2 g
  unfold fT; rw [this]

/-- The area measure of the state. -/
theorem area_st0 (A : Af g) : ((st0 g).2.1 : Measure ℂ) = (ar g).map S04.cayley := by
  have m1 : Measurable S04.compactify := P282.measurable_compactify
  have m2 : Measurable S04.cayley := P88.measurable_cayley
  have key : (S01.criticalChaos (chg 2 quantumStrip Complex.exp g)).map S04.compactify = (ar g).map S04.cayley := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply m1 hE, Measure.map_apply m2 hE, ← measure_inter_conull (P53.criticalChaos_localMeasure (chg 2 quantumStrip Complex.exp g)).1,
      (P291.ag_chart S06P9.conf_exp A.good).2 _ inter_subset_right ((m1 hE).inter quantumStrip.isOpen.measurableSet), ar_eq A,
      ← measure_inter_conull (s := S04.cayley ⁻¹' E) (P53.criticalChaos_localMeasure g).1]
    congr 1
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨hz, S06P9.conf_exp.maps hz'⟩
    · rintro ⟨hw, hw'⟩
      rw [← P90.image_exp] at hw'
      obtain ⟨z, hz, rfl⟩ := hw'
      exact ⟨z, ⟨hw, hz⟩, rfl⟩
  have e : S04.stripArea 2 (chg 2 quantumStrip Complex.exp g) = S01.criticalChaos (chg 2 quantumStrip Complex.exp g) := ite_eq_left rfl
  change ((S04.finiteVersion ((S04.stripArea 2 (chg 2 quantumStrip Complex.exp g)).map S04.compactify) : FiniteMeasure ℂ) : Measure ℂ) = _
  rw [e, key]
  have : IsFiniteMeasure ((ar g).map S04.cayley) := Measure.isFiniteMeasure_map _ _
  exact P91.finiteVersion_coe _

theorem ms_st0 (A : Af g) : ENNReal.ofReal (ms (st0 g)) = at' g := by
  have e : ENNReal.ofReal (ms (st0 g)) = ((st0 g).2.1 : Measure ℂ) univ := by
    unfold ms
    rw [ENNReal.ofReal_coe_nnreal]; exact FiniteMeasure.ennreal_mass
  rw [e, area_st0 A, Measure.map_apply P88.measurable_cayley MeasurableSet.univ]; rfl

theorem aK_st0 (A : Af g) (m : ℕ) (y : ℝ) : ENNReal.ofReal (aK m y (st0 g)) = ∫⁻ w, ENNReal.ofReal (ker m y ‖w‖) ∂ar g := by
  unfold aK
  rw [ofReal_integral_eq_lintegral_ofReal (kd_int m y _) (ae_of_all _ (kd_nonneg m y)), area_st0 A,
    lintegral_map (kd_cont m y).measurable.ennreal_ofReal P88.measurable_cayley]
  exact lintegral_congr_ae ((ar_pos g).mono fun w hw => by simp only [kd_cayley m y hw])

/-- Averages over dilations. -/
theorem ker_shift (m : ℕ) (r : ℝ) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, ENNReal.ofReal (ker m y r) * Φ y = ∫⁻ y, ENNReal.ofReal (rh y) * Φ (Real.log r + y / (m + 1)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 : ∫⁻ y, ENNReal.ofReal (ker m y r) * Φ y = ENNReal.ofReal (m + 1) * ∫⁻ y, ENNReal.ofReal (rh ((m + 1) * (y - Real.log r))) * Φ y := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    unfold ker; rw [ENNReal.ofReal_mul hm.le, mul_assoc]
  let G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (rh y) * Φ (Real.log r + y / (m + 1))
  have mG : Measurable G := measurable_rh.mul (hΦ.comp (measurable_const.add (measurable_id.div_const _)))
  have h2 : ∫⁻ y, ENNReal.ofReal (rh ((m + 1) * (y - Real.log r))) * Φ y = ∫⁻ y, G ((m + 1) * y) := by
    rw [← lintegral_sub_right_eq_self (fun y => G ((m + 1) * y)) (Real.log r)]
    refine lintegral_congr fun y => ?_
    show _ = ENNReal.ofReal _ * Φ _
    congr 2
    field_simp; ring
  have h3 : ∫⁻ y, G ((m + 1) * y) = ENNReal.ofReal ((m + 1 : ℝ)⁻¹) * ∫⁻ y, G y := by
    have := Real.map_volume_mul_left hm.ne'
    rw [← lintegral_map mG (measurable_const_mul _), this, lintegral_smul_measure, abs_of_pos (inv_pos.2 hm)]; rfl
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul hm.le, mul_inv_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]

theorem ker_int (m : ℕ) (r : ℝ) : ∫⁻ y, ENNReal.ofReal (ker m y r) = Nr := by
  have := ker_shift m r (Φ := fun _ => 1) measurable_const
  simp only [mul_one] at this; exact this

theorem meas_ker (m : ℕ) : Measurable fun q : ℝ × ℂ => ENNReal.ofReal (ker m q.1 ‖q.2‖) := by
  unfold ker
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (rh_cont.measurable.comp
    (measurable_const.mul (measurable_fst.sub (Real.measurable_log.comp measurable_snd.norm)))))

theorem aK_int (A : Af g) (m : ℕ) : ∫⁻ y, ENNReal.ofReal (aK m y (st0 g)) = Nr * at' g := by
  simp only [aK_st0 A]
  rw [lintegral_lintegral_swap (meas_ker m).aemeasurable]
  simp only [ker_int]
  rw [lintegral_const]; rfl

/-- **The smoothed reading.** -/
theorem wr_sm (A : Af g) (m : ℕ) (l : List Cj) : wr (sm m (tl l)) g = ∫⁻ y, ENNReal.ofReal (aK m y (st0 g)) * ENNReal.ofReal (fT l y (st0 g)) := by
  have mt : Measurable fun y : ℝ => tl l (dl (Real.exp y) g) := (measurable_tl l).comp (meas_dle g)
  have e1 : ∀ y, ENNReal.ofReal (aK m y (st0 g)) * ENNReal.ofReal (fT l y (st0 g)) = ∫⁻ w, ENNReal.ofReal (ker m y ‖w‖) * tl l (dl (Real.exp y) g) ∂ar g := fun y => by
    rw [fT_st0, aK_st0 A]
    exact (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
  simp only [e1]
  rw [lintegral_lintegral_swap ((meas_ker m).mul (mt.comp measurable_fst)).aemeasurable]
  unfold wr
  refine lintegral_congr_ae ((ar_pos g).mono fun w hw => ?_)
  have hn := norm_pos_of hw
  show sm m (tl l) (dp ‖w‖ g) = ∫⁻ y, _
  rw [ker_shift m ‖w‖ mt, dp_eq hn]
  unfold sm
  refine lintegral_congr fun y => ?_
  rw [dl_dl hn (Real.exp_pos _), Real.exp_add, Real.exp_log hn]

/-! ## Joint measurability -/

theorem meas_fT (l : List Cj) : Measurable fun q : ℝ × HField => ENNReal.ofReal (fT l q.1 (st0 q.2)) := by
  simp only [fT_st0]
  exact (measurable_tl l).comp meas_dle₂

theorem meas_kd (m : ℕ) : Measurable fun q : ℝ × FiniteMeasure ℂ => ∫⁻ u, ENNReal.ofReal (kd m q.1 u) ∂(q.2 : Measure ℂ) := by
  have mk : Measurable fun q : (ℝ × FiniteMeasure ℂ) × ℂ => ENNReal.ofReal (kd m q.1.1 q.2) := by
    have : Continuous fun q : ℝ × ℂ => kd m q.1 q.2 := by
      unfold kd
      exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun q => (pow_pos (kd_den m q.1 q.2) 2).ne')
    exact Measurable.comp (g := fun q : ℝ × ℂ => ENNReal.ofReal (kd m q.1 q.2)) (f := fun q : (ℝ × FiniteMeasure ℂ) × ℂ => (q.1.1, q.2))
      this.measurable.ennreal_ofReal (measurable_fst.fst.prodMk measurable_snd)
  exact measurable_lint (κ := fun q : ℝ × FiniteMeasure ℂ => (q.2 : Measure ℂ)) (measurable_subtype_coe.comp measurable_snd) (fun _ => inferInstance) mk

theorem meas_aK (m : ℕ) : Measurable fun q : ℝ × HField => ENNReal.ofReal (aK m q.1 (st0 q.2)) := by
  have h1 : ∀ q : ℝ × HField, ENNReal.ofReal (aK m q.1 (st0 q.2)) = ∫⁻ u, ENNReal.ofReal (kd m q.1 u) ∂((st0 q.2).2.1 : Measure ℂ) := fun q =>
    ofReal_integral_eq_lintegral_ofReal (kd_int m q.1 _) (ae_of_all _ (kd_nonneg m q.1))
  have m1 : Measurable fun g : HField => (st0 g).2.1 := measurable_st0.snd.fst
  have m2 : Measurable fun q : ℝ × HField => (st0 q.2).2.1 := Measurable.comp (g := fun g : HField => (st0 g).2.1) (f := fun q : ℝ × HField => q.2) m1 measurable_snd
  rw [funext h1]
  exact Measurable.comp (g := fun q : ℝ × FiniteMeasure ℂ => ∫⁻ u, ENNReal.ofReal (kd m q.1 u) ∂(q.2 : Measure ℂ))
    (f := fun q : ℝ × HField => (q.1, (st0 q.2).2.1)) (meas_kd m) (measurable_fst.prodMk m2)

end CriticalFK.P435
