import CriticalFK.P156Family
import CriticalFK.P156Corner
import CriticalFK.F04RawUniqueness
import CriticalFK.F04LevyTransfer
import CriticalFK.F04CauchyCharacteristic

/-! Scaling of the raw pair and of the rates of the jumps. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {l : ℝ≥0}

lemma cauchy_scale (l γ : ℝ≥0) :
    (cauchyMeasure 0 γ).map (fun x => (l : ℝ) * x) = cauchyMeasure 0 (l * γ) := by
  have : IsProbabilityMeasure ((cauchyMeasure 0 γ).map fun x => (l : ℝ) * x) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mul, cauchy_characteristic, cauchy_characteristic, abs_mul, abs_of_nonneg l.coe_nonneg]
  congr 2; push_cast; ring

lemma cadlag_time {E : Type*} [TopologicalSpace E] {y : ℝ≥0 → E} (hy : IsCadlag y) (hl : 0 < l) :
    IsCadlag fun t => y (t / l) := by
  have hc : Continuous fun t : ℝ≥0 => t / l := continuous_id.div_const _
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact ContinuousWithinAt.comp (t := Ioi (x / l)) (hy.isRightContinuous (x / l))
      hc.continuousWithinAt fun t ht => div_lt_div_of_pos_right ht hl
  · obtain ⟨m, hm⟩ := hy.tendsto_nhdsLT (x / l)
    refine ⟨m, hm.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto x).mono_left inf_le_left, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using div_lt_div_of_pos_right ht hl

/-- Multiplication of a point by `l`. -/
def dz (l : ℝ≥0) (z : ℝ × ℝ) : ℝ × ℝ := (l * z.1, l * z.2)

/-- The scaled path. -/
def dl (hl : 0 < l) (w : CadlagPath) : CadlagPath :=
  ⟨fun t => dz l (w.val (t / l)), (cadlag_time w.2 hl).continuous_comp
    (by unfold dz; fun_prop : Continuous (dz l))⟩

lemma measurable_dl (hl : 0 < l) : Measurable (dl hl) :=
  Measurable.subtype_mk (Measurable.of_eval fun t =>
    (by unfold dz; fun_prop : Measurable (dz l)).comp (measurable_val _))

lemma levy_time {X : ℝ≥0 → CadlagPath → ℝ} (hX : MoT.Lev.IsLevy X P) (hl : 0 < l) :
    MoT.Lev.IsLevy (fun t w => X (t / l) w) P where
  meas t := hX.meas _
  zero := by simpa using hX.zero
  indep n t ht := hX.indep n (fun i => t i / l) fun i j hij => div_le_div_of_nonneg_right (ht hij) hl.le
  stat s t hst := by
    rw [tsub_div]; exact hX.stat _ _ (div_le_div_of_nonneg_right hst hl.le)
  cadlag := hX.cadlag.mono fun w hw => cadlag_time hw hl

/-- The raw law is invariant under the scaling. -/
theorem raw_scale (hP : IsCauchyPairLaw P) (hl : 0 < l) : P.map (dl hl) = P := by
  have := hP.1
  have hm := measurable_dl hl
  have m1 : ∀ t : ℝ≥0, Measurable fun w : CadlagPath => (w.val t).1 := fun t => (measurable_val t).fst
  have m2 : ∀ t : ℝ≥0, Measurable fun w : CadlagPath => (w.val t).2 := fun t => (measurable_val t).snd
  have ht : ∀ t : ℝ≥0, l * cauchyTimeScale (t / l) = cauchyTimeScale t := fun t => by
    have h : ∀ c : ℝ≥0, l * (c * (t / l)) = c * t := fun c => by
      rw [mul_left_comm, mul_div_cancel₀ _ hl.ne']
    exact h _
  refine raw_cauchy_unique ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    Transfer.levy_map m1 (fun w => w.2.continuous_comp continuous_fst) hm
      (Transfer.levy_scale (levy_time hP.2.1 hl) l),
    Transfer.levy_map m2 (fun w => w.2.continuous_comp continuous_snd) hm
      (Transfer.levy_scale (levy_time hP.2.2.1 hl) l), ?_, fun t => ⟨(m1 t).aemeasurable, ?_⟩,
      fun t => ⟨(m2 t).aemeasurable, ?_⟩⟩ hP
  · refine (Transfer.independent_pair_map_iff hm (Measurable.of_eval m1) (Measurable.of_eval m2)).2 ?_
    have hg : Measurable fun (y : ℝ≥0 → ℝ) (t : ℝ≥0) => (l : ℝ) * y (t / l) :=
      Measurable.of_eval fun t => (measurable_pi_apply (t / l)).const_mul _
    exact hP.2.2.2.1.comp hg hg
  · rw [Measure.map_map (m1 t) hm, ← ht t, ← cauchy_scale, ← (hP.2.2.2.2.1 (t / l)).map_eq,
      Measure.map_map (by fun_prop) (m1 _)]
    rfl
  · rw [Measure.map_map (m2 t) hm, ← ht t, ← cauchy_scale, ← (hP.2.2.2.2.2 (t / l)).map_eq,
      Measure.map_map (by fun_prop) (m2 _)]
    rfl

/-! ### Homogeneity -/

lemma dz_quad (hl : 0 < l) (x : ℝ × ℝ) : dz l x ∈ positiveQuadrant ↔ x ∈ positiveQuadrant := by
  have hl' : (0 : ℝ) < l := hl
  exact and_congr (mul_pos_iff_of_pos_left hl') (mul_pos_iff_of_pos_left hl')

lemma Al_iff (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ≥0) : (w, s) ∈ Al z ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ s, ε ≤ (z + w.val r).1 ∧ ε ≤ (z + w.val r).2 := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨2 * (1 / ((j : ℝ) + 1)), by positivity, hj⟩
  · rintro ⟨ε, hε, h⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    exact ⟨j, fun r hr => ⟨by linarith [(h r hr).1], by linarith [(h r hr).2]⟩⟩

lemma dl_val (hl : 0 < l) (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ≥0) :
    dz l z + (dl hl w).val (l * s) = dz l (z + w.val s) := by
  change dz l z + dz l (w.val (l * s / l)) = _
  rw [mul_div_cancel_left₀ _ hl.ne']
  ext <;> simp [dz, mul_add]

lemma Al_scale (hl : 0 < l) (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ≥0) :
    (dl hl w, l * s) ∈ Al (dz l z) ↔ (w, s) ∈ Al z := by
  have hl' : (0 : ℝ) < l := hl
  rw [Al_iff, Al_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / l, by positivity, fun r hr => ?_⟩
    have := h (l * r) (mul_le_mul_right hr l)
    rw [dl_val] at this
    exact ⟨(div_le_iff₀' hl').2 this.1, (div_le_iff₀' hl').2 this.2⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨l * ε, by positivity, fun r hr => ?_⟩
    have := h (r / l) ((div_le_iff₀' hl).2 hr)
    rw [← mul_div_cancel₀ r hl.ne', dl_val]
    exact ⟨mul_le_mul_of_nonneg_left this.1 hl'.le, mul_le_mul_of_nonneg_left this.2 hl'.le⟩

lemma lint_scale (hl : 0 < l) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u = ENNReal.ofReal l * ∫⁻ u, f (l * u) := by
  have hl' : (0 : ℝ) < l := hl
  conv_lhs => rw [← Real.smul_map_volume_mul_left hl'.ne']
  rw [lintegral_smul_measure, lintegral_map hf (measurable_const_mul _), abs_of_pos hl', smul_eq_mul]

lemma measurable_fo (a : Side) (σ p : ℝ) : Measurable (fo a σ p) := by
  have hc : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => σ * coordinate a (x.2 - x.1) :=
    ((by cases a <;> [exact measurable_fst; exact measurable_snd] : Measurable (coordinate a)).comp
      (measurable_snd.sub measurable_fst)).const_mul _
  refine Measurable.ite ?_ (hc.pow_const _) measurable_const
  exact (measurable_fst measurableSet_positiveQuadrant).inter
    ((measurable_snd measurableSet_positiveQuadrant).inter (measurableSet_lt measurable_const hc))

lemma fo_scale (hl : 0 < l) (a : Side) (σ p : ℝ) (x y : ℝ × ℝ) :
    fo a σ p (dz l x, dz l y) = (l : ℝ) ^ p * fo a σ p (x, y) := by
  have hl' : (0 : ℝ) < l := hl
  have h : σ * coordinate a (dz l y - dz l x) = l * (σ * coordinate a (y - x)) := by
    cases a <;> simp [coordinate, dz] <;> ring
  unfold fo
  simp only [h, dz_quad hl, mul_pos_iff_of_pos_left hl']
  split_ifs with hc
  · exact Real.mul_rpow hl'.le hc.2.2.le
  · rw [mul_zero]

lemma Kf_scale (hl : 0 < l) (a : Side) (σ p : ℝ) (x : ℝ × ℝ) :
    Kf a σ p (dz l x) = ENNReal.ofReal ((l : ℝ) ^ (p - 3)) * Kf a σ p x := by
  have hl' : (0 : ℝ) < l := hl
  have hs := (continuous_sw a).measurable
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (fo a σ p (dz l x, dz l x + sw a (u, 0)) /
      ((dz l x + sw a (u, 0)).1 + (dz l x + sw a (u, 0)).2) ^ 2 / (2 * u ^ 2)) := by
    have h1 : Measurable fun u : ℝ => dz l x + sw a (u, 0) :=
      measurable_const.add (hs.comp (measurable_id.prodMk measurable_const))
    exact (((measurable_fo a σ p).comp (measurable_const.prodMk h1)).div
      ((h1.fst.add h1.snd).pow_const 2)).div (by fun_prop) |>.ennreal_ofReal
  unfold Kf
  rw [lint_scale hl hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have e : dz l x + sw a ((l : ℝ) * u, 0) = dz l (x + sw a (u, 0)) := by
    cases a <;> ext <;> simp [sw, dz, mul_add]
  rw [← ENNReal.ofReal_mul hl'.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl'.le _), e, fo_scale hl]
  congr 1
  have e2 : (dz l (x + sw a (u, 0))).1 + (dz l (x + sw a (u, 0))).2 =
      l * ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) := by simp only [dz]; ring
  rw [e2, show p - 3 = p - (3 : ℕ) by norm_num, Real.rpow_sub_natCast hl'.ne', mul_pow, mul_pow]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) 0 with h0 | h0
  · rw [h0]; simp
  field_simp

end CriticalFK.P156
