import CriticalFK.P616Weights
import CriticalFK.P617Plan

/-! P794: the normalized free disk as a finite kernel in the perimeter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P794
open S49

/-- The real perimeter. -/
def per (I : Core) : ℝ := (perim 2 I.1).toReal
/-- The normalized gauge. -/
def q (I : Core) : ℝ≥0∞ := gauge I.1 / gaugeMass (per I)
/-- Integral against the free disk of perimeter `l`, cut off at `l ≤ 0`. -/
def K (g : Core → ℝ≥0∞) (l : ℝ) : ℝ≥0∞ := if 0 < l then ∫⁻ I, g I ∂coreLaw l else 0

theorem per_meas : Measurable per := P616.perim_meas

theorem core_sfinite {l : ℝ} (hl : 0 < l) : SFinite (coreLaw l) := by
  have := (P601.E1_marks_of l hl).1
  unfold coreLaw; infer_instance

theorem K_meas {g : Core → ℝ≥0∞} (hg : Measurable g) : Measurable (K g) := by
  have key : Measurable fun l : ℝ => if h : 0 < l then ∫⁻ x, (∫⁻ Γ, g (x, Γ) ∂nest) ∂discLaw 2 l else 0 :=
    Measurable.dite (s := Ioi (0 : ℝ)) (P601.measurable_disc_integral hg.lintegral_prod_right')
      measurable_const measurableSet_Ioi
  convert key using 2 with l
  by_cases hl : 0 < l
  · have := (P601.E1_marks_of l hl).1
    simp only [K, hl, ite_true, dite_true, coreLaw]
    exact lintegral_prod _ hg.aemeasurable
  · simp [K, hl]

theorem gaugeMass_meas : Measurable fun I : Core => gaugeMass (per I) := by
  have hg1 : Measurable (gauge : PField → ℝ≥0∞) := (P601.measurable_mass.const_add 1).inv
  have key : Measurable fun l : ℝ => if h : 0 < l then ∫⁻ x, gauge x ∂discLaw 2 l else gaugeMass 0 :=
    Measurable.dite (s := Ioi (0 : ℝ)) (P601.measurable_disc_integral hg1) measurable_const measurableSet_Ioi
  convert key.comp per_meas using 2 with I
  by_cases hl : 0 < per I
  · simp only [Function.comp_apply, hl, dite_true]; rfl
  · have h0 : per I = 0 := le_antisymm (not_lt.1 hl) ENNReal.toReal_nonneg
    simp [h0]

theorem q_meas : Measurable q := P616.gauge_meas.div gaugeMass_meas

theorem q_pos {I : Core} (hl : 0 < per I) (hm : mass 2 I.1 < ⊤) : q I ≠ 0 ∧ q I ≠ ⊤ := by
  obtain ⟨h0, ht, -⟩ := P601.E1_gauge_of _ hl
  obtain ⟨g0, gt⟩ := P616.gauge_pos hm
  exact ⟨(ENNReal.div_pos g0 ht.ne).ne', ENNReal.div_ne_top gt h0.ne'⟩

theorem core_per {l : ℝ} (hl : 0 < l) : ∀ᵐ I ∂coreLaw l, per I = l := by
  have := (P601.E1_marks_of l hl).1
  have h : ∀ᵐ h ∂discLaw 2 l, (perim 2 h).toReal = l := by
    filter_upwards [(P601.E1_marks_of l hl).2.1] with h H
    show (circleLen 2 h univ).toReal = l
    rw [H.1.2.1, ENNReal.toReal_ofReal hl.le]
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- A factor which depends only on the perimeter comes out. -/
theorem K_mul (φ : ℝ → ℝ≥0∞) {g : Core → ℝ≥0∞} (hg : Measurable g) (l : ℝ) :
    K (fun I => φ (per I) * g I) l = φ l * K g l := by
  by_cases hl : 0 < l
  · simp only [K, hl, ite_true]
    rw [← lintegral_const_mul _ hg]
    exact lintegral_congr_ae ((core_per hl).mono fun I hI => by simp only [hI])
  · simp [K, hl]

theorem refresh_eq (g : Core → ℝ≥0∞) {I : Core} (hl : 0 < per I) :
    refresh g I = q I * K g (per I) := by
  simp only [K, hl, ite_true]; rfl

theorem K_q {l : ℝ} (hl : 0 < l) : K q l = 1 := by
  obtain ⟨h0, ht, -⟩ := P601.E1_gauge_of l hl
  have := (P601.E1_marks_of l hl).1
  have hg1 : Measurable (gauge : PField → ℝ≥0∞) := (P601.measurable_mass.const_add 1).inv
  have e : ∫⁻ I, gauge I.1 ∂coreLaw l = gaugeMass l := by
    rw [coreLaw, lintegral_prod _ P616.gauge_meas.aemeasurable]
    simp [gaugeMass]
  simp only [K, hl, ite_true]
  calc ∫⁻ I, q I ∂coreLaw l = ∫⁻ I, gauge I.1 * (gaugeMass l)⁻¹ ∂coreLaw l :=
        lintegral_congr_ae ((core_per hl).mono fun I hI => by simp only [q, hI, div_eq_mul_inv])
    _ = 1 := by rw [lintegral_mul_const _ P616.gauge_meas, e, ENNReal.mul_inv_cancel h0.ne' ht.ne]

/-- The free disk with the density `q`. -/
def tilt (l : ℝ) : Measure Core := if 0 < l then (coreLaw l).withDensity q else 0

theorem tilt_apply (l : ℝ) {S : Set Core} (hS : MeasurableSet S) :
    tilt l S = K (S.indicator q) l := by
  by_cases hl : 0 < l
  · simp only [tilt, K, hl, ite_true]
    rw [withDensity_apply _ hS, lintegral_indicator hS]
  · simp [tilt, K, hl]

def P : Kernel ℝ Core where
  toFun := tilt
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [tilt_apply _ hS]
    exact K_meas (q_meas.indicator hS)

theorem P_apply (l : ℝ) : P l = tilt l := rfl

instance : IsFiniteKernel P := ⟨1, ENNReal.one_lt_top, fun l => by
  rw [P_apply, tilt_apply _ MeasurableSet.univ, indicator_univ]
  by_cases hl : 0 < l
  · rw [K_q hl]
  · simp [K, hl]⟩

end CriticalFK.P794
