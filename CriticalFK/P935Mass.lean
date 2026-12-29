import CriticalFK.P616Gaps
import CriticalFK.P601
import CriticalFK.P602Base

/-! P935 (5): areas of the sphere and of the disk in a compact window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616
open ST3 (LoopCollection)

/-- `l⁻² D°(l) ⊗ nest`. -/
def diskLaw (l : ℝ) : Measure Core := ENNReal.ofReal (l ^ (-2 : ℝ)) • coreLaw l

/-- `dv/v`. -/
def tau : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v => ENNReal.ofReal v⁻¹

theorem win_iff {a : ℝ} (ha : 0 < a) (x : ℝ≥0∞) : x ∈ areaWin a ↔ x.toReal ∈ Icc a a⁻¹ := by
  constructor
  · intro h
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal (h.2.trans_lt ENNReal.ofReal_lt_top).ne).1 h.1, ENNReal.toReal_le_of_le_ofReal (by positivity) h.2⟩
  · intro h
    have hx : x ≠ ⊤ := by
      rintro rfl
      have := h.1; simp only [ENNReal.toReal_top] at this; linarith
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hx).2 h.1, (ENNReal.le_ofReal_iff_toReal_le hx (by positivity)).2 h.2⟩

theorem ball_area (ht : E1_twoEnded) {I : Set ℝ} (hI : MeasurableSet I) : ballLaw {y | (mass 2 y.1).toReal ∈ I} = tau I := by
  have e : {y : Ball | (mass 2 y.1).toReal ∈ I} = {h : CField | (mass 2 h).toReal ∈ I} ×ˢ univ := by ext y; simp
  rw [e, ballLaw, Measure.prod_prod, measure_univ, mul_one, tau, ← ht.2.2.2.2.1, Measure.map_apply P602.measurable_massReal hI]; rfl

theorem tau_le {a b c : ℝ} (ha : 0 < a) (hb : a ≤ b) : tau (Icc b c) ≤ ENNReal.ofReal (a⁻¹ * (c - b)) := by
  rw [tau, withDensity_apply _ measurableSet_Icc]
  refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal a⁻¹) fun v hv =>
    ENNReal.ofReal_le_ofReal (inv_anti₀ ha (hb.trans hv.1))).trans ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact (Measure.restrict_apply_le _ _).trans (by rw [Real.volume_Icc])

theorem twoEnded_sigma (ht : E1_twoEnded) : SigmaFinite twoEnded := by
  refine SigmaFinite.of_map _ ht.2.2.1 ?_
  rw [ht.2.2.2.2.1]
  exact SigmaFinite.withDensity_of_ne_top' fun v => ENNReal.ofReal_ne_top

theorem disk_fst {l : ℝ} {A : Set PField} : coreLaw l {x : Core | x.1 ∈ A} = discLaw 2 l A := by
  have e : {x : Core | x.1 ∈ A} = A ×ˢ univ := by ext y; simp
  rw [e, coreLaw, Measure.prod_prod, measure_univ, mul_one]

/-- One value of the area has no mass. -/
theorem disk_atom {l : ℝ} (hl : 0 < l) (c : ℝ≥0∞) : diskLaw l {x | mass 2 x.1 = c} = 0 := by
  have h := P601.E1_marks_of l hl
  have h1 : discLaw 2 l {h | mass 2 h = c} = 0 := by
    refine measure_mono_null (t := (fun h : PField => (mass 2 h).toReal) ⁻¹' {c.toReal}) (fun h hh => congrArg ENNReal.toReal hh) ?_
    rw [← Measure.map_apply_of_aemeasurable h.2.2.1 (measurableSet_singleton _), h.2.2.2.1]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  have h2 : coreLaw l {x : Core | mass 2 x.1 = c} = 0 := (disk_fst (A := {h | mass 2 h = c})).trans h1
  rw [diskLaw, Measure.smul_apply, h2, smul_zero]

/-- The disk has at most the mass of the sphere. -/
theorem disk_area {l a : ℝ} (hl : 0 < l) (ha : 0 < a) : diskLaw l {x | mass 2 x.1 ∈ areaWin a} ≤ tau (Icc a a⁻¹) := by
  have h := P601.E1_marks_of l hl
  have hsub : Icc a a⁻¹ ∩ Ioi (0 : ℝ) = Icc a a⁻¹ := inter_eq_left.2 fun v hv => ha.trans_le hv.1
  have e : {h : PField | mass 2 h ∈ areaWin a} = (fun h : PField => (mass 2 h).toReal) ⁻¹' Icc a a⁻¹ := by
    ext h; exact win_iff ha _
  have h2 : coreLaw l {x : Core | mass 2 x.1 ∈ areaWin a} = discLaw 2 l {h | mass 2 h ∈ areaWin a} :=
    disk_fst (A := {h | mass 2 h ∈ areaWin a})
  rw [diskLaw, Measure.smul_apply, h2, e, ← Measure.map_apply_of_aemeasurable h.2.2.1 measurableSet_Icc, h.2.2.2.1,
    withDensity_apply _ measurableSet_Icc, tau, withDensity_apply _ measurableSet_Icc, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_restrict measurableSet_Icc, hsub]
  refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
  have hv0 : 0 < v := ha.trans_le hv.1
  rw [S04.areaDensity, if_pos hv0, ← ENNReal.ofReal_mul hv0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : v ^ (-1 - (1 : ℝ)) = v⁻¹ * v⁻¹ := by rw [sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_neg_one]
  have h2 : l ^ (-2 : ℝ) * l ^ (2 * (1 : ℝ)) = 1 := by rw [← Real.rpow_add hl]; norm_num
  have h3 : Real.exp (-(l ^ 2) / v) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg l]) hv0.le)
  rw [h1, Real.Gamma_one, div_one]
  calc l ^ (-2 : ℝ) * (v * (l ^ (2 * (1 : ℝ)) * (v⁻¹ * v⁻¹) * Real.exp (-(l ^ 2) / v)))
      = (l ^ (-2 : ℝ) * l ^ (2 * (1 : ℝ))) * (v * v⁻¹) * v⁻¹ * Real.exp (-(l ^ 2) / v) := by ring
    _ = v⁻¹ * Real.exp (-(l ^ 2) / v) := by rw [h2, mul_inv_cancel₀ hv0.ne', one_mul, one_mul]
    _ ≤ v⁻¹ := mul_le_of_le_one_right (inv_nonneg.2 hv0.le) h3

end CriticalFK.P935
