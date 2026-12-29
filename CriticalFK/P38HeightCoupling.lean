import CriticalFK.P38HeightShift
import IGBlueprint.Lib.N4_1Corr

/-! Transport of the full thin local-set identity under constant height
shifts, followed by uniqueness of the selected two-valued set. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem mean_heightShift {U : Window} {A : Layer} {c a b : ℝ}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b)
    (hzero : volume (A.trace ∩ points U) = 0) (d : ℝ) (φ : Test U) :
    (∫ z, layerMean U (layerHeightShift d A) z * φ z) =
      (∫ z, layerMean U A z * φ z) + d * ∫ z, φ z := by
  have hm := Lib.N4_1.integrable_mul_test_locW (P202.locInt_layerMean hl _) φ
  have hφ : Integrable (fun z => φ z) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  calc
    _ = ∫ z, layerMean U A z * φ z + d * φ z := by
      apply integral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with z hz
      by_cases hφz : φ z = 0
      · simp [hφz]
      · have hzU := φ.tsupport_subset (subset_tsupport _ hφz)
        rw [layerMean_heightShift ⟨hzU, fun ht => hz ⟨ht, hzU⟩⟩ d]
        ring
    _ = _ := by rw [integral_add hm (hφ.const_mul d), integral_const_mul]

theorem cis_add_height (m d : ℝ) : cis (m + d) = cis m * cis d := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem charGaussian_add_height (m v d : ℝ) :
    charGaussian (m + d) v = charGaussian m v * cis d := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twoValuedCoupling_heightShift {U : Window} (hU : LQGMetric.ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P)
    (d : ℝ) : TwoValuedCoupling U (c + d) a b (P.map (couplingHeightEquiv U d)) := by
  let e := couplingHeightEquiv U d
  have : IsProbabilityMeasure P := hP.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst e.measurable]
    change P.map ((fieldHeightEquiv U d) ∘ Prod.fst) = _
    rw [← Measure.map_map (fieldHeightEquiv U d).measurable measurable_fst,
      hP.2.1, gff_map_fieldHeightEquiv hU c d]
  · apply e.measurableEmbedding.ae_map_iff.2
    filter_upwards [hP.2.2.1] with x hx
    refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
    intro n hn
    change x.2.label n + d = (c + d) - a ∨ x.2.label n + d = (c + d) + b
    rcases hx.2.2.2 n hn with hl | hl
    · left; rw [hl]; ring
    · right; rw [hl]; ring
  · intro B hB φ
    rw [setIntegral_map_equiv e, setIntegral_map_equiv e]
    change (∫ x in Prod.snd ⁻¹' ((layerHeightEquiv d) ⁻¹' B),
        cis (fieldHeightEquiv U d x.1 φ) ∂P) =
      ∫ x in Prod.snd ⁻¹' ((layerHeightEquiv d) ⁻¹' B),
        charGaussian (∫ z, layerMean U (layerHeightShift d x.2) z * φ z)
          (greenCov (points U \ x.2.trace) φ φ) ∂P
    simp_rw [fieldHeightEquiv_apply, cis_add_height]
    rw [integral_mul_const, hP.2.2.2 _ ((layerHeightEquiv d).measurable hB) φ,
      ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hP.2.2.1] with x hx
    rw [mean_heightShift hx.2.2.2 hx.2.1, charGaussian_add_height]

theorem s43_twoValued_heightShift (h : S43.U6_1a)
    {U : Window} (hU : IsDirichletDomain U) (c a b d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      (twoValued U (c + d) a b (fieldHeightEquiv U d k)).trace =
        (twoValued U c a b k).trace ∧
      ∀ n, CellIndex U (twoValued U c a b k) n →
        (twoValued U (c + d) a b (fieldHeightEquiv U d k)).label n =
          (twoValued U c a b k).label n + d := by
  let F := twoValued U c a b
  let P := (gffLaw U (fun _ => c)).map (fun k => (k, F k))
  have hF := (h.2.1 U hU c a b ha hb hab).1
  have hP : TwoValuedCoupling U c a b P := hF.2
  have hs := twoValuedCoupling_heightShift (P202.admissible_of_dirichlet hU) hP d
  have hu := (h.2.1 U hU (c + d) a b ha hb hab).2 _ hs
  have hu' := ae_of_ae_map (couplingHeightEquiv U d).measurable.aemeasurable hu
  have hu'' := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hu'
  filter_upwards [hu''] with k hk
  exact ⟨hk.1.symm, fun n hn => (hk.2 n hn).symm⟩

#print axioms mean_heightShift
#print axioms twoValuedCoupling_heightShift
#print axioms s43_twoValued_heightShift

end CriticalFK.P38
