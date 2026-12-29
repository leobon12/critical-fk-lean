import CriticalFK.P1911Defs
import CriticalFK.P1919Law

/-! P1911: **the first half**: with the weight `g` the marked sphere without its loop has its own law (`g_sphere`), and `g` is neither 0 nor infinite. Input: the exact
law of the marked sphere, and that both colours occur. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open S08 S09 I01

variable {ℓ : ST2.State × Loop → ℝ}

/-- Both colours occur, in every sphere. -/
def BothColours (ℓ : ST2.State × Loop → ℝ) : Prop := ∀ᵐ y ∂sphereSamplingLaw, ∀ b, mass ℓ y.1 b ≠ 0

/-- The weighted measure as a sum over the loops. -/
theorem sum_int (hℓ : Measurable ℓ) {φ : SphereMarked → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂P1919.exactMeasure ℓ =
      ∫⁻ y, 2⁻¹ * ∫⁻ l, weight ℓ y.1.1 l * φ (y, (l, false)) ∂loopCounting y.1.2 ∂sphereSamplingLaw := by
  have mF : MeasurableSet {z : SphereMarked | z.2.2 = false} :=
    (by fun_prop : Measurable fun z : SphereMarked => z.2.2) (measurableSet_singleton false)
  have mE := P1919.exactWeight_measurable hℓ
  have mI : Measurable ({z : SphereMarked | z.2.2 = false}.indicator fun z => H23.exactWeight ℓ z * φ z) := (mE.mul hφ).indicator mF
  unfold P1919.exactMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ mE hφ, ← lintegral_indicator mF, P192.sphereMarkedLaw_eq]
  refine (Measure.lintegral_bind P192.measurable_limMark.aemeasurable mI.aemeasurable).trans (lintegral_congr fun y => ?_)
  have my : Measurable fun p : Loop × Bool => (y, p) := measurable_prodMk_left
  refine (lintegral_map mI my).trans ?_
  have mI2 : Measurable fun p : Loop × Bool => ({z : SphereMarked | z.2.2 = false}.indicator fun z => H23.exactWeight ℓ z * φ z) (y, p) := mI.comp my
  have := P170.counting_sfinite y.1.2
  rw [lintegral_prod _ mI2.aemeasurable]
  have mw : Measurable fun l : Loop => weight ℓ y.1.1 l * φ (y, (l, false)) :=
    (weight_comp hℓ measurable_const measurable_id).mul (hφ.comp (by fun_prop))
  rw [← lintegral_const_mul _ mw]
  refine lintegral_congr fun l => ?_
  rw [P170.fairSide_lintegral]
  have e1 : ({z : SphereMarked | z.2.2 = false}.indicator fun z => H23.exactWeight ℓ z * φ z) (y, (l, false)) =
      weight ℓ y.1.1 l * φ (y, (l, false)) := indicator_of_mem (show (y, (l, false)) ∈ {z : SphereMarked | z.2.2 = false} from rfl) _
  have e2 : ({z : SphereMarked | z.2.2 = false}.indicator fun z => H23.exactWeight ℓ z * φ z) (y, (l, true)) = 0 :=
    indicator_of_notMem (by simp) _
  rw [e1, e2, mul_zero, add_zero]

/-- The two colours together. -/
theorem split_colours (hℓ : Measurable ℓ) (T : ST2.State × LoopCollection) (c : Bool → ℝ≥0∞) :
    ∫⁻ l, weight ℓ T.1 l * c (colour T.2 l) ∂loopCounting T.2 = mass ℓ T false * c false + mass ℓ T true * c true := by
  have mc : Measurable fun l : Loop => colour T.2 l := colour_comp measurable_const measurable_id
  have mw : Measurable fun l : Loop => weight ℓ T.1 l := weight_comp hℓ measurable_const measurable_id
  have mb : ∀ b, Measurable fun l : Loop => (if colour T.2 l = b then weight ℓ T.1 l else 0 : ℝ≥0∞) := fun b =>
    Measurable.ite (mc (measurableSet_singleton b)) mw measurable_const
  unfold mass
  rw [← lintegral_mul_const _ (mb false), ← lintegral_mul_const _ (mb true), ← lintegral_add_left ((mb false).mul_const _)]
  refine lintegral_congr fun l => ?_
  cases h : colour T.2 l <;> simp

theorem total_eq (ℓ : ST2.State × Loop → ℝ) : total ℓ = P1919.exactMeasure ℓ univ := rfl

section law
variable (hℓ : Measurable ℓ) {μ : Measure SphereMarked} [IsProbabilityMeasure μ] (hμ : μ = normalizedFinite (P1919.exactMeasure ℓ))
include hμ

theorem total_ne : total ℓ ≠ 0 ∧ total ℓ ≠ ⊤ := by
  have h : (total ℓ)⁻¹ * total ℓ = 1 := by
    have h1 : μ univ = 1 := measure_univ
    rw [hμ] at h1
    simpa [normalizedFinite, total_eq] using h1
  constructor
  · intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  · intro h0; rw [h0, ENNReal.inv_top, zero_mul] at h; exact zero_ne_one h

include hℓ

/-- The masses of both colours are finite. -/
theorem mass_finite : ∀ᵐ y ∂sphereSamplingLaw, ∀ b, mass ℓ y.1 b ≠ ⊤ := by
  have h := sum_int hℓ (φ := fun _ => 1) measurable_const
  rw [lintegral_one, ← total_eq] at h
  have e : ∀ y : SphereSample, ∫⁻ l, weight ℓ y.1.1 l * 1 ∂loopCounting y.1.2 = mass ℓ y.1 false + mass ℓ y.1 true := fun y => by
    simpa using split_colours hℓ y.1 fun _ => 1
  simp only [e] at h
  have m : Measurable fun y : SphereSample => 2⁻¹ * (mass ℓ y.1 false + mass ℓ y.1 true) :=
    (((mass_measurable hℓ false).comp measurable_fst).add ((mass_measurable hℓ true).comp measurable_fst)).const_mul _
  have hf := ae_lt_top m (h ▸ (total_ne hμ).2)
  filter_upwards [hf] with y hy b hb
  refine hy.ne ?_
  cases b <;> simp [hb]

/-- **The sphere without its loop has its own law.** -/
theorem g_sphere (hb : BothColours ℓ) : (μ.withDensity (g ℓ)).map Prod.fst = sphereSamplingLaw := by
  have mg := g_measurable hℓ
  obtain ⟨t0, t1⟩ := total_ne hμ
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun z : SphereMarked => φ z.1 := hφ.comp measurable_fst
  have m2 : Measurable fun z : SphereMarked => g ℓ z * φ z.1 := mg.mul m1
  rw [lintegral_map hφ measurable_fst, lintegral_withDensity_eq_lintegral_mul _ mg m1, hμ, normalizedFinite, lintegral_smul_measure, smul_eq_mul]
  have e1 := sum_int hℓ m2
  have e2 : ∫⁻ y, 2⁻¹ * ∫⁻ l, weight ℓ y.1.1 l * (g ℓ (y, (l, false)) * φ y) ∂loopCounting y.1.2 ∂sphereSamplingLaw =
      ∫⁻ y, total ℓ * φ y ∂sphereSamplingLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [hb, mass_finite hℓ hμ] with y h1 h2
    have e3 := split_colours hℓ y.1 fun b => part ℓ (y, b) * φ y
    have e4 : ∀ b, mass ℓ y.1 b * (part ℓ (y, b) * φ y) = total ℓ * φ y := fun b => by
      unfold part
      rw [← mul_assoc, ENNReal.mul_div_cancel (h1 b) (h2 b)]
    rw [e4, e4] at e3
    refine (congrArg (2⁻¹ * ·) e3).trans ?_
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  change (total ℓ)⁻¹ * ∫⁻ z, g ℓ z * φ z.1 ∂P1919.exactMeasure ℓ = _
  rw [e1]
  refine (congrArg ((total ℓ)⁻¹ * ·) e2).trans ?_
  rw [lintegral_const_mul _ hφ, ← mul_assoc, ENNReal.inv_mul_cancel t0 t1, one_mul]

/-- **`g` is neither 0 nor infinite.** -/
theorem g_proper (hs : μ ≪ sphereMarkedLaw) (hb : BothColours ℓ) : ∀ᵐ z ∂μ, g ℓ z ≠ 0 ∧ g ℓ z ≠ ⊤ := by
  obtain ⟨t0, t1⟩ := total_ne hμ
  filter_upwards [hs.ae_le (P192.marked_of_sample hb), hs.ae_le (P192.marked_of_sample (mass_finite hℓ hμ))] with z h1 h2
  exact ⟨(ENNReal.div_pos t0 (h2 _)).ne', ENNReal.div_ne_top t1 (h1 _)⟩
end law

end CriticalFK.P1911
