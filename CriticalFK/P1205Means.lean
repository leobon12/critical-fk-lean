import CriticalFK.P1205Tests
import CriticalFK.P1205Mean
import CriticalFK.P1205Code

/-! P1205: the two conditional means of the lift normalized at the counted wall, as measurable
distributions, and their values inside the bounded side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065 P1167

variable (χ : ℕ → Window → PlaneTest)

/-- The outside record of a counted wall. -/
def outRec : MeasurableSpace PalmSample :=
  extRecord χ (Prod.snd : PalmSample → S10.Wall) sphereLift (fun x => wallCounting x.1.2)

def layRec : MeasurableSpace PalmSample :=
  layerRecord χ (Prod.snd : PalmSample → S10.Wall) sphereLift (fun x => wallCounting x.1.2)

/-- The first layer in the bounded side of the counted wall. -/
abbrev lay (x : PalmSample) : Layer := layerAt Prod.snd sphereLift x

/-- The recorded part of the field. -/
def extPart (φ : PlaneTest) (x : PalmSample) : ℝ :=
  sphereLift x φ - inn χ (inner x.2) φ (sphereLift x)

def meanB (φ : PlaneTest) (x : PalmSample) : ℝ :=
  extPart χ φ x + innerDatum x.2 * ∫ z in points (inner x.2), φ z

def meanC (φ : PlaneTest) (x : PalmSample) : ℝ :=
  extPart χ φ x + ∫ z, layerMean (inner x.2) (lay x) z * φ z

variable {χ}

theorem measurable_extPart_top (hχ : IsCut χ) (φ : PlaneTest) : Measurable (extPart χ φ) :=
  ((LQGMetric.measurable_distOn_apply φ).comp measurable_sphereLift).sub
    (measurable_inn hχ (measurable_inner.comp measurable_snd) measurable_sphereLift φ)

theorem measurable_nu : Measurable fun x : PalmSample => outside x.2 (wallCounting x.1.2) := by
  have hp : Measurable fun x : PalmSample => (x.2, x.1.2) :=
    measurable_snd.prodMk measurable_fst.snd
  intro E hE
  have h1 : MeasurableSet {q : S10.Wall × WallSystem | outside q.1 (wallCounting q.2) ∈ E} :=
    measurable_outside hE
  exact hp h1

theorem outRec_le (hχ : IsCut χ) : outRec χ ≤ (Prod.instMeasurableSpace : MeasurableSpace PalmSample) :=
  sup_le (sup_le measurable_snd.comap_le measurable_nu.comap_le)
    (iSup_le fun φ => (measurable_extPart_top hχ φ).comap_le)

theorem measurable_lay (hF : S43.U6_1a) : Measurable lay :=
  measurable_layerAt hF measurable_snd measurable_sphereLift

theorem layRec_le (hF : S43.U6_1a) (hχ : IsCut χ) :
    layRec χ ≤ (Prod.instMeasurableSpace : MeasurableSpace PalmSample) :=
  sup_le (outRec_le hχ) (measurable_lay hF).comap_le

theorem out_le_lay : outRec χ ≤ layRec χ := le_sup_left

theorem wall_out : Measurable[outRec χ] (Prod.snd : PalmSample → S10.Wall) :=
  measurable_iff_comap_le.2 (le_sup_left.trans le_sup_left)

theorem nu_out : Measurable[outRec χ] fun x : PalmSample => outside x.2 (wallCounting x.1.2) :=
  measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left)

theorem ext_out (φ : PlaneTest) : Measurable[outRec χ] (extPart χ φ) :=
  measurable_iff_comap_le.2 (le_trans (le_iSup (fun φ : PlaneTest => MeasurableSpace.comap
    (extPart χ φ) inferInstance) φ) le_sup_right)

theorem lay_lay : Measurable[layRec χ] lay := measurable_iff_comap_le.2 le_sup_right

theorem inner_out : Measurable[outRec χ] fun x : PalmSample => inner x.2 :=
  measurable_inner.comp wall_out

theorem meanB_out (φ : PlaneTest) : Measurable[outRec χ] (meanB χ φ) :=
  Measurable.add (ext_out φ) (Measurable.mul (measurable_innerDatum.comp wall_out)
    (@measurable_areaInt PalmSample (outRec χ) _ inner_out φ))

theorem meanC_lay (φ : PlaneTest) : Measurable[layRec χ] (meanC χ φ) :=
  Measurable.add ((ext_out φ).mono out_le_lay le_rfl)
    (@measurable_layerInt PalmSample (layRec χ) _ _ (inner_out.mono out_le_lay le_rfl) lay_lay φ)

theorem offLay_lay : Measurable[layRec χ] fun x : PalmSample => P201.off (inner x.2) (lay x) :=
  P201.meas_off.comp ((inner_out.mono out_le_lay le_rfl).prodMk lay_lay)

section Smul
variable {M : Measure PalmSample}
  (hl : ∀ φ : PlaneTest, ∀ᵐ x ∂M, Tendsto (fun k => sphereLift x (cutT φ (χ k (inner x.2)))) atTop
    (𝓝 (inn χ (inner x.2) φ (sphereLift x))))
include hl

theorem ext_smul (a : ℝ) (φ : PlaneTest) : ∀ᵐ x ∂M, extPart χ (a • φ) x = a * extPart χ φ x := by
  filter_upwards [hl φ, hl (a • φ)] with x h1 h2
  have h3 : inn χ (inner x.2) (a • φ) (sphereLift x) = a * inn χ (inner x.2) φ (sphereLift x) := by
    refine tendsto_nhds_unique h2 ((h1.const_mul a).congr fun k => ?_)
    rw [cutT_smul, map_smul, smul_eq_mul]
  unfold extPart
  rw [h3, map_smul, smul_eq_mul]
  ring

theorem meanB_smul (a : ℝ) (φ : PlaneTest) : ∀ᵐ x ∂M, meanB χ (a • φ) x = a * meanB χ φ x := by
  filter_upwards [ext_smul hl a φ] with x h
  have h1 : (∫ z in points (inner x.2), (a • φ : PlaneTest) z) =
      a * ∫ z in points (inner x.2), φ z := by
    rw [← integral_const_mul]; rfl
  unfold meanB
  rw [h, h1]
  ring

theorem meanC_smul (a : ℝ) (φ : PlaneTest) : ∀ᵐ x ∂M, meanC χ (a • φ) x = a * meanC χ φ x := by
  filter_upwards [ext_smul hl a φ] with x h
  have h1 : (∫ z, layerMean (inner x.2) (lay x) z * (a • φ : PlaneTest) z) =
      a * ∫ z, layerMean (inner x.2) (lay x) z * φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ * (a * φ z) = a * (_ * φ z)
    ring
  unfold meanC
  rw [h, h1]
  ring

end Smul

/-- A mean known test by test is known at once on all cut-off tests. -/
theorem ae_cutoffs (hχ : IsCut χ) {M : Measure PalmSample} {g : PalmSample → PlaneField}
    {m : PlaneTest → PalmSample → ℝ} (h : ∀ φ, ∀ᵐ x ∂M, g x φ = m φ x) :
    ∀ᵐ x ∂M, ∀ j k, g x (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) =
      m (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) x := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
  filter_upwards [(ae_ball_iff (hχ.countable k)).2 fun f _ => h (cutT (LQGMetric.comb ⊤ j) f)]
    with x hx
  exact hx _ ⟨inner x.2, rfl⟩

theorem tsupport_cut_sub (hχ : IsCut χ) (φ : PlaneTest) (k : ℕ) (D : Window) :
    tsupport (cutT φ (χ k D)) ⊆ points D := (tsupport_cutT _ _).trans (hχ.sub k D)

theorem extPart_zero (hχ : IsCut χ) {x : PalmSample}
    (hD : Bornology.IsBounded (points (inner x.2))) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (inner x.2)) : extPart χ φ x = 0 := by
  unfold extPart
  rw [inn_eq hχ hD hφ, sub_self]

theorem zero_off {D : Window} {φ : PlaneTest} (hφ : tsupport φ ⊆ points D) {z : ℂ}
    (hz : z ∉ points D) : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)

theorem meanB_eval (hχ : IsCut χ) {x : PalmSample}
    (hD : Bornology.IsBounded (points (inner x.2))) {g : PlaneField}
    (h : ∀ j k, g (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) =
      meanB χ (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) x) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (inner x.2)) : g φ = innerDatum x.2 * mass φ := by
  rw [fld_dense hχ hD (u := fun _ => innerDatum x.2) (locallyIntegrable_const _) (fun j k => ?_) hφ]
  · exact integral_const_mul _ _
  · have hs := tsupport_cut_sub hχ (LQGMetric.comb ⊤ j) k (inner x.2)
    rw [h, meanB, extPart_zero hχ hD hs, zero_add, integral_const_mul]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => zero_off hs hz

theorem childValue_bound {x : PalmSample} {κ : ℕ → ℝ} (hP : PalmFacts x κ) (z : ℂ) :
    ‖childValue x.1.2 x.2 (innerSide x.2) κ (innerDatum x.2) z‖ ≤
      |innerDatum x.2| + |2 * heightGap| := by
  unfold childValue
  rw [Real.norm_eq_abs]
  split_ifs with h
  · obtain ⟨X, u, hX, -⟩ := Nat.find_spec h
    rcases hP.height _ X hX.1 hX.2.1 with h1 | h1 <;> rw [h1]
    · exact abs_add_le _ _
    · exact abs_sub _ _
  · linarith [abs_nonneg (2 * heightGap)]

theorem meanC_eval (hχ : IsCut χ) {x : PalmSample} {κ : ℕ → ℝ} (hP : PalmFacts x κ)
    (hD : Bornology.IsBounded (points (inner x.2))) {g : PlaneField}
    (h : ∀ j k, g (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) =
      meanC χ (cutT (LQGMetric.comb ⊤ j) (χ k (inner x.2))) x) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (inner x.2)) :
    g φ = ∫ z, childValue x.1.2 x.2 (innerSide x.2) κ (innerDatum x.2) z * φ z := by
  have hm : Measurable (layerMean (inner x.2) (lay x)) :=
    P201.meas_lm (X := ℂ) measurable_const measurable_const measurable_id
  let u := (points (inner x.2)).indicator (layerMean (inner x.2) (lay x))
  have hu : LocallyIntegrable u := by
    refine (locallyIntegrable_const (|innerDatum x.2| + |2 * heightGap|)).mono
      (hm.indicator (inner x.2).isOpen.measurableSet).aestronglyMeasurable ?_
    filter_upwards [hP.mean] with z hz
    by_cases h1 : z ∈ points (inner x.2)
    · simp only [u, indicator_of_mem h1]
      rw [hz h1]
      exact (childValue_bound hP z).trans (le_abs_self _)
    · simp only [u, indicator_of_notMem h1, norm_zero]
      exact norm_nonneg _
  have hmul {ψ : PlaneTest} (hψ : tsupport ψ ⊆ points (inner x.2)) (z : ℂ) :
      layerMean (inner x.2) (lay x) z * ψ z = u z * ψ z := by
    by_cases h1 : z ∈ points (inner x.2)
    · simp only [u, indicator_of_mem h1]
    · rw [zero_off hψ h1, mul_zero, mul_zero]
  rw [fld_dense hχ hD hu (fun j k => ?_) hφ]
  · refine integral_congr_ae ?_
    filter_upwards [hP.mean] with z hz
    rw [← hmul hφ z]
    by_cases h1 : z ∈ points (inner x.2)
    · rw [hz h1]
    · rw [zero_off hφ h1, mul_zero, mul_zero]
  · have hs := tsupport_cut_sub hχ (LQGMetric.comb ⊤ j) k (inner x.2)
    rw [h, meanC, extPart_zero hχ hD hs, zero_add]
    exact integral_congr_ae (ae_of_all _ (hmul hs))

end CriticalFK.P1205
