import CriticalFK.P615Cut
import CriticalFK.P615Shift
import CriticalFK.P601

/-! P615: the class of tests for the contraction. `per I` is the length of the loop, `nmean G m = m⁻² ∫ G d(coreLaw m)`. The two sides
`A F G₁ G₂` and `A F G₂ G₁` agree if and only if the inside is free given the outside. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

def per (I : Core) : ℝ := (perim 2 I.1).toReal
theorem measurable_per : Measurable per := 
  ((Measure.measurable_coe MeasurableSet.univ).comp (P601.measurable_circleLen.comp measurable_fst)).ennreal_toReal
theorem measurable_massI : Measurable fun I : Core => S49.mass 2 I.1 := P601.measurable_mass.comp measurable_fst

theorem measurable_rimArea : Measurable rimArea := by
  refine Measurable.iSup fun n => Measurable.ite (measurableSet_le measurable_fst.norm measurable_const) ?_ measurable_const
  have : Measurable (S49.mass 2 : Fld (ringWin (radius n)) → ℝ≥0∞) := by
    unfold S49.mass S41.area
    simp only [ite_true]
    exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos _)
  exact this.comp ((measurable_pi_apply n).comp measurable_snd.fst)

theorem measurable_shift_pair {U : Window} : Measurable fun q : ℝ × Fld U => shift q.2 q.1 := by
  refine IGBlueprint.Lib.N37_3.measurable_fld_iff.2 fun φ => ?_
  have h : Measurable fun q : ℝ × Fld U => q.2 φ := (IGBlueprint.Lib.N37_3.measurable_fld_iff.1 measurable_snd) φ
  simp only [MoT.S03F1.shift_eval]
  exact h.add (measurable_fst.mul_const _)

theorem measurable_shiftCore_pair : Measurable fun q : ℝ × Core => shiftCore q.1 q.2 :=
  (measurable_shift_pair.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

theorem measurable_shiftRim_pair : Measurable fun q : ℝ × Rim => shiftRim q.1 q.2 := by
  refine measurable_snd.fst.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun n => ?_) measurable_snd.snd.snd)
  exact Measurable.ite (measurableSet_le measurable_snd.fst.norm measurable_const)
    (measurable_shift_pair.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd.snd.fst))) measurable_const

instance coreLaw_sfinite (l : ℝ) : SFinite (coreLaw l) := by
  have := P625.marked_sfinite l
  have : SFinite (discLaw 2 l) := inferInstanceAs (SFinite ((markedDisk 2 l).map (discOf 2)))
  unfold coreLaw; infer_instance

def nmean (G : Core → ℝ≥0∞) (m : ℝ) : ℝ≥0∞ := if 0 < m then (∫⁻ y, G y ∂coreLaw m) / ENNReal.ofReal (m ^ 2) else 0

theorem measurable_mean {G : Core → ℝ≥0∞} (hG : Measurable G) : Measurable fun l : Ioi (0 : ℝ) => ∫⁻ y, G y ∂coreLaw l := by
  have h1 : Measurable fun h : PField => ∫⁻ Γ, G (h, Γ) ∂nest := hG.lintegral_prod_right'
  have h2 := (P601.E1_marks_of 1 one_pos).2.2.2.2.2.2 _ h1
  have e : (fun l : Ioi (0 : ℝ) => ∫⁻ y, G y ∂coreLaw l) = fun l : Ioi (0 : ℝ) => ∫⁻ h, (∫⁻ Γ, G (h, Γ) ∂nest) ∂discLaw 2 l :=
    funext fun l => lintegral_prod _ hG.aemeasurable
  rw [e]; exact h2

theorem measurable_nmean {G : Core → ℝ≥0∞} (hG : Measurable G) : Measurable (nmean G) := by
  have h := Measurable.dite (s := Ioi (0 : ℝ)) (f := fun l : Ioi (0 : ℝ) => (∫⁻ y, G y ∂coreLaw l) / ENNReal.ofReal ((l : ℝ) ^ 2))
    (g := fun _ => (0 : ℝ≥0∞)) ((measurable_mean hG).div ((measurable_subtype_coe.pow_const 2).ennreal_ofReal)) measurable_const measurableSet_Ioi
  have e : nmean G = fun m => if hm : m ∈ Ioi (0 : ℝ) then (∫⁻ y, G y ∂coreLaw m) / ENNReal.ofReal (m ^ 2) else 0 := by
    funext m
    by_cases hm : 0 < m
    · rw [nmean, ite_eq_left hm, dite_eq_left (show m ∈ Ioi (0 : ℝ) from hm)]
    · rw [nmean, ite_eq_right hm, dite_eq_right (show m ∉ Ioi (0 : ℝ) from hm)]
  rw [e]; exact h

/-- The window of areas. -/
def win01 (M ε : ℝ) (I : Core) : ℝ≥0∞ := if ENNReal.ofReal ε ≤ S49.mass 2 I.1 ∧ S49.mass 2 I.1 ≤ ENNReal.ofReal (M * ε) then 1 else 0

structure Test (M ε : ℝ) (F : Rim → ℝ≥0∞) (G₁ G₂ : Core → ℝ≥0∞) : Prop where
  pos : 0 < ε
  mF : Measurable F
  m1 : Measurable G₁
  m2 : Measurable G₂
  le : ∀ O, F O ≤ 1
  far : ∀ O, ENNReal.ofReal (M * ε) < rimArea O → F O = 0
  le1 : ∀ I, G₁ I ≤ win01 M ε I
  le2 : ∀ I, G₂ I ≤ win01 M ε I

/-- The mass of a window of areas is at most `l² log(b/a)`. -/
theorem window_mass {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hab : a ≤ b) :
    coreLaw l {y | ENNReal.ofReal a ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal b} ≤ ENNReal.ofReal (l ^ 2 * Real.log (b / a)) := by
  obtain ⟨hs, h1, h2, h3, -⟩ := P601.E1_marks_of l hl
  have mm : Measurable fun h : PField => (S49.mass 2 h).toReal := P601.measurable_mass.ennreal_toReal
  have mS : MeasurableSet {h : PField | ENNReal.ofReal a ≤ S49.mass 2 h ∧ S49.mass 2 h ≤ ENNReal.ofReal b} :=
    (measurableSet_le measurable_const P601.measurable_mass).inter (measurableSet_le P601.measurable_mass measurable_const)
  have e1 : coreLaw l {y | ENNReal.ofReal a ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal b} =
      discLaw 2 l {h | ENNReal.ofReal a ≤ S49.mass 2 h ∧ S49.mass 2 h ≤ ENNReal.ofReal b} := by
    have : {y : Core | ENNReal.ofReal a ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal b} =
        {h : PField | ENNReal.ofReal a ≤ S49.mass 2 h ∧ S49.mass 2 h ≤ ENNReal.ofReal b} ×ˢ (univ : Set LoopCollection) := by
      ext y; simp
    rw [this, coreLaw, Measure.prod_prod, measure_univ, mul_one]
  rw [e1]
  calc _ ≤ discLaw 2 l ((fun h : PField => (S49.mass 2 h).toReal) ⁻¹' Icc a b) := by
        refine measure_mono fun h hh => ⟨?_, ?_⟩
        · exact (ENNReal.ofReal_le_iff_le_toReal (hh.2.trans_lt ENNReal.ofReal_lt_top).ne).1 hh.1
        · exact ENNReal.toReal_le_of_le_ofReal (ha.le.trans hab) hh.2
    _ = ∫⁻ v in Icc a b, ENNReal.ofReal v * S04.areaDensity 1 l v := by
        rw [← Measure.map_apply mm measurableSet_Icc, h3, withDensity_apply _ measurableSet_Icc]
    _ ≤ ∫⁻ v in Icc a b, ENNReal.ofReal (l ^ 2 * v⁻¹) := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
        have hv0 : 0 < v := ha.trans_le hv.1
        rw [S04.areaDensity, ite_eq_left hv0, ← ENNReal.ofReal_mul hv0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
          rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv0.le, Real.rpow_natCast]
        have e3 : l ^ (2 * (1 : ℝ)) = l ^ 2 := by rw [mul_one]; exact Real.rpow_two l
        rw [e2, e3, Real.Gamma_one]
        have e4 : Real.exp (-(l ^ 2) / v) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg l]) hv0.le)
        have e5 : v * (l ^ 2 / 1 * (v ^ 2)⁻¹ * Real.exp (-(l ^ 2) / v)) = l ^ 2 * v⁻¹ * Real.exp (-(l ^ 2) / v) := by field_simp
        rw [e5]
        exact mul_le_of_le_one_right (by positivity) e4
    _ = ENNReal.ofReal (l ^ 2 * Real.log (b / a)) := by
        have hb : 0 < b := ha.trans_le hab
        have hc : ContinuousOn (fun v : ℝ => l ^ 2 * v⁻¹) (Icc a b) :=
          continuousOn_const.mul (continuousOn_inv₀.mono fun v hv => (ha.trans_le hv.1).ne')
        rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun v hv => mul_nonneg (sq_nonneg l) (inv_nonneg.2 (ha.le.trans hv.1))),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha hb]

theorem nmean_le {M ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) {G : Core → ℝ≥0∞} (hG : ∀ I, G I ≤ win01 M ε I) (m : ℝ) :
    nmean G m ≤ ENNReal.ofReal (Real.log M) := by
  unfold nmean
  split_ifs with hm
  · have h2 : 0 < m ^ 2 := by positivity
    refine ENNReal.div_le_of_le_mul ?_
    have hS : MeasurableSet {y : Core | ENNReal.ofReal ε ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal (M * ε)} :=
      (measurableSet_le measurable_const measurable_massI).inter (measurableSet_le measurable_massI measurable_const)
    calc ∫⁻ y, G y ∂coreLaw m ≤ ∫⁻ y, {y : Core | ENNReal.ofReal ε ≤ S49.mass 2 y.1 ∧ S49.mass 2 y.1 ≤ ENNReal.ofReal (M * ε)}.indicator 1 y ∂coreLaw m :=
          lintegral_mono fun y => (hG y).trans (by simp [win01, indicator])
      _ = _ := lintegral_indicator_one hS
      _ ≤ _ := window_mass hm he (le_mul_of_one_le_left he.le hM)
      _ = _ := by rw [mul_div_cancel_right₀ _ he.ne', mul_comm, ENNReal.ofReal_mul (Real.log_nonneg hM)]
  · exact zero_le

end CriticalFK.P615
