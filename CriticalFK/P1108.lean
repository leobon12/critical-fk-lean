import CriticalFK.P1002Plan
import CriticalFK.P616Weights

/-! P1108: equality of the weighted conditional measures, tested on a countable
algebra, gives all tests on one full set of length pairs. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1108
open S49 ST3 P719

/-- `gauge` on finite areas and 1 elsewhere: positive and finite on every core. -/
def wt (y : Core) : ℝ≥0∞ := if mass 2 y.1 = ⊤ then 1 else gauge y.1

theorem measurable_wt : Measurable wt := by
  have m : Measurable (fun y : Core => mass 2 y.1) := P601.measurable_mass.comp measurable_fst
  exact Measurable.ite (m (measurableSet_singleton _)) measurable_const
    (measurable_const.add m).inv

theorem wt_ne_zero (y : Core) : wt y ≠ 0 := by
  unfold wt
  split_ifs with h
  · exact one_ne_zero
  · exact ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩)

theorem wt_ne_top (y : Core) : wt y ≠ ⊤ := by
  unfold wt
  split_ifs with h
  · exact ENNReal.one_ne_top
  · exact ENNReal.inv_ne_top.2 (by simp)

theorem wt_core {l : ℝ} (hl : 0 < l) : ∫⁻ y, wt y ∂coreLaw l < ⊤ := by
  have mg : Measurable (gauge : PField → ℝ≥0∞) :=
    (measurable_const.add P601.measurable_mass).inv
  calc
    _ = ∫⁻ y, gauge y.1 ∂coreLaw l :=
      lintegral_congr_ae ((P616.core_finite hl).mono fun y hy => ite_eq_right hy.ne)
    _ = ∫⁻ h, ∫⁻ _, gauge h ∂nest ∂discLaw 2 l :=
      lintegral_prod _ (mg.comp measurable_fst).aemeasurable
    _ = gaugeMass l := by simp only [lintegral_const, measure_univ, mul_one, gaugeMass]
    _ < ⊤ := (P601.E1_gauge_of l hl).2.1

/-- The conditional law of the view under an area mark. -/
def readLaw (V : MDuo → Core) (v : ℝ) (q : ℝ × ℝ) : Measure Core :=
  (((P467.kd 2 (S41.heights v v) q).map (P610.zeroLevel v)).bind
    fun x => (S41.area 2 x.1).map (Prod.mk x)).map V

theorem readLaw_test {V : MDuo → Core} (mV : Measurable V) (v : ℝ) (q : ℝ × ℝ)
    {F : Core → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ y, F y ∂readLaw V v q =
      ∫⁻ x, P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x)
        ∂P467.kd 2 (S41.heights v v) q := by
  have mg : Measurable fun p => F (V p) := mF.comp mV
  unfold readLaw
  rw [lintegral_map mF mV,
    Measure.lintegral_bind P610.measurable_area_mark.aemeasurable mg.aemeasurable]
  simp_rw [lintegral_map mg measurable_prodMk_left]
  exact lintegral_map (P610.measurable_areaMean mg) (P610.measurable_zeroLevel v)

/-- Two families which agree on every test off a null set depending on the test
agree as measures off one null set, if a positive finite weight has finite integrals. -/
theorem weighted_fibers {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B] (μ : Measure A) (K L : A → Measure B)
    {w : B → ℝ≥0∞} (mw : Measurable w) (h0 : ∀ b, w b ≠ 0) (ht : ∀ b, w b ≠ ⊤)
    (hL : ∀ᵐ a ∂μ, ∫⁻ b, w b ∂L a < ⊤)
    (he : ∀ F : B → ℝ≥0∞, Measurable F → ∀ᵐ a ∂μ, ∫⁻ b, F b ∂K a = ∫⁻ b, F b ∂L a) :
    ∀ᵐ a ∂μ, K a = L a := by
  let K' : A → Measure B := fun a =>
    if ∫⁻ b, w b ∂K a < ⊤ then (K a).withDensity w else 0
  have hfin : ∀ᵐ a ∂μ, ∫⁻ b, w b ∂K a < ⊤ := by
    filter_upwards [hL, he w mw] with a h1 h2
    rwa [h2]
  have hK : ∀ a, IsFiniteMeasure (K' a) := by
    intro a
    by_cases h : ∫⁻ b, w b ∂K a < ⊤
    · simp only [K', ite_eq_left h]
      exact isFiniteMeasure_withDensity h.ne
    · simp only [K', ite_eq_right h]
      infer_instance
  have key := P1002.finite_fibers μ K' (fun a => (L a).withDensity w) hK fun s hs => by
    filter_upwards [hfin, he _ (mw.indicator hs)] with a h1 h2
    simp only [K', ite_eq_left h1]
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_indicator hs, h2]
  filter_upwards [key, hfin] with a h1 h2
  simp only [K', ite_eq_left h2] at h1
  have inv (M : Measure B) : (M.withDensity w).withDensity w⁻¹ = M :=
    withDensity_inv_same mw (Eventually.of_forall h0) (Eventually.of_forall ht)
  rw [← inv (K a), h1, inv]

theorem Gap3_of : CriticalFK.P1002.Gap3 := by
  intro V mV hs v
  let _ : StandardBorelSpace LoopCollection := P39.collection_standardBorel
  have key := weighted_fibers (P467.rho 2) (readLaw V v) (fun q => coreLaw (q.1 + q.2))
    measurable_wt wt_ne_zero wt_ne_top
    ((P467.ae_ms (Or.inl rfl)).mono fun q hq => wt_core (add_pos hq.1.1 hq.1.2))
    fun F mF => (hs v F mF).mono fun q hq => (readLaw_test mV v q mF).trans hq
  filter_upwards [key] with q hq F mF
  rw [← readLaw_test mV v q mF, hq]

end CriticalFK.P1108
#print axioms CriticalFK.P1108.Gap3_of
