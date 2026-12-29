import CriticalFK.P616Defs
import CriticalFK.P601

/-! P616: from tests with weights to `InsideFree`: the measure-theoretic part which does not speak about the outside. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection)

theorem gauge_meas : Measurable fun I : Core => gauge I.1 := ((P601.measurable_mass.comp measurable_fst).const_add 1).inv

theorem gauge_pos {h : PField} (H : mass 2 h < ⊤) : gauge h ≠ 0 ∧ gauge h ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.2 (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, H⟩).ne, ENNReal.inv_ne_top.2 (by simp)⟩

/-- Cut a test at `k` times the gauge. -/
def trim (G : Core → ℝ≥0∞) (k : ℕ) (I : Core) : ℝ≥0∞ := min (G I) (k * gauge I.1)
/-- The bounded part of it. -/
def part (G : Core → ℝ≥0∞) (k : ℕ) (I : Core) : ℝ≥0∞ := trim G k I / (k * gauge I.1)

theorem trim_meas {G : Core → ℝ≥0∞} (hG : Measurable G) (k : ℕ) : Measurable (trim G k) := hG.min (gauge_meas.const_mul _)
theorem part_meas {G : Core → ℝ≥0∞} (hG : Measurable G) (k : ℕ) : Measurable (part G k) := (trim_meas hG k).div (gauge_meas.const_mul _)
theorem part_le (G : Core → ℝ≥0∞) (k : ℕ) (I : Core) : part G k I ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)

theorem trim_eq (G : Core → ℝ≥0∞) (k : ℕ) {I : Core} (H : mass 2 I.1 < ⊤) : trim G k I = k * (gauge I.1 * part G k I) := by
  obtain ⟨h0, ht⟩ := gauge_pos H
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [trim]
  · rw [part, ← mul_assoc, ENNReal.mul_div_cancel (mul_ne_zero (by exact_mod_cast hk.ne') h0) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ht)]

theorem trim_mono (G : Core → ℝ≥0∞) (I : Core) : Monotone fun k => trim G k I :=
  fun _ _ h => min_le_min le_rfl (mul_le_mul_left (by exact_mod_cast h) _)

theorem trim_sup (G : Core → ℝ≥0∞) {I : Core} (H : mass 2 I.1 < ⊤) : ⨆ k, trim G k I = G I := by
  have h : ⨆ k : ℕ, (k : ℝ≥0∞) * gauge I.1 = ⊤ := by rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul (gauge_pos H).1]
  simp only [trim]
  rw [← inf_iSup_eq (G I) fun k : ℕ => (k : ℝ≥0∞) * gauge I.1, h, inf_top_eq]

theorem core_finite {l : ℝ} (hl : 0 < l) : ∀ᵐ I ∂coreLaw l, mass 2 I.1 < ⊤ := by
  have := (P601.E1_marks_of l hl).1
  have h := (P601.E1_marks_of l hl).2.1
  exact Measure.quasiMeasurePreserving_fst.ae (h.mono fun _ h => h.2.2)

theorem refresh_smul (G : Core → ℝ≥0∞) (hG : Measurable G) (c : ℝ≥0∞) (I : Core) : refresh (fun I => c * G I) I = c * refresh G I := by
  unfold refresh; rw [lintegral_const_mul _ hG]; ring

theorem refresh_congr {G G' : Core → ℝ≥0∞} {I : Core} (hl : 0 < (perim 2 I.1).toReal) (h : ∀ I, mass 2 I.1 < ⊤ → G I = G' I) :
    refresh G I = refresh G' I := by
  unfold refresh; congr 1
  exact lintegral_congr_ae ((core_finite hl).mono fun I hI => h I hI)

theorem refresh_sup {G : Core → ℝ≥0∞} (hG : Measurable G) {I : Core} (hl : 0 < (perim 2 I.1).toReal) :
    refresh G I = ⨆ k, refresh (trim G k) I := by
  unfold refresh
  rw [← ENNReal.mul_iSup, ← lintegral_iSup (trim_meas hG) fun _ _ h I => trim_mono G I h]
  congr 1
  exact lintegral_congr_ae ((core_finite hl).mono fun I hI => (trim_sup G hI).symm)

theorem refresh_mono (G : Core → ℝ≥0∞) (I : Core) : Monotone fun k => refresh (trim G k) I :=
  fun _ _ h => mul_le_mul_right (lintegral_mono fun I => trim_mono G I h) _

theorem perim_meas : Measurable fun I : Core => (perim 2 I.1).toReal :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (P601.measurable_circleLen.comp measurable_fst)).ennreal_toReal

/-- A measurable version of `refresh`. -/
theorem refresh_meas {G : Core → ℝ≥0∞} (hG : Measurable G) :
    ∃ R : Core → ℝ≥0∞, Measurable R ∧ ∀ I, 0 < (perim 2 I.1).toReal → R I = refresh G I := by
  have key : ∀ g : PField → ℝ≥0∞, Measurable g → Measurable fun l : ℝ => if h : 0 < l then ∫⁻ x, g x ∂discLaw 2 l else 0 := fun g hg =>
    Measurable.dite (s := Ioi (0 : ℝ)) (P601.measurable_disc_integral hg) measurable_const measurableSet_Ioi
  have hg1 : Measurable (gauge : PField → ℝ≥0∞) := (P601.measurable_mass.const_add 1).inv
  refine ⟨fun I => gauge I.1 / (if h : 0 < (perim 2 I.1).toReal then ∫⁻ x, gauge x ∂discLaw 2 (perim 2 I.1).toReal else 0) *
    (if h : 0 < (perim 2 I.1).toReal then ∫⁻ x, (∫⁻ Γ, G (x, Γ) ∂nest) ∂discLaw 2 (perim 2 I.1).toReal else 0),
    (gauge_meas.div ((key _ hg1).comp perim_meas)).mul ((key _ hG.lintegral_prod_right').comp perim_meas), fun I hI => ?_⟩
  have := (P601.E1_marks_of _ hI).1
  simp only [dite_eq_left hI]
  rw [refresh, coreLaw, lintegral_prod _ hG.aemeasurable]; rfl

end CriticalFK.P616
