import CriticalFK.P207CharacterWindows
import CriticalFK.P205Lift
import IGBlueprint.Lib.N30_2AmbientCov

/-! The actual conditional field on a fixed window in the doubly cut
domain. Only the actual record and field readouts have measurability
premises; measurability of the chosen harmonic mean is a conclusion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P207
open S10

theorem doubleSample_standardBorel : StandardBorelSpace DoubleSample := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  infer_instance

theorem pairRecord_standardBorel : StandardBorelSpace PairRecord := by
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  infer_instance

theorem pair_green_smul {r : PairRecord} {s : Side} (hr : ValidPair r s)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points (pairDomain (r.1, r.2.1) s))
    (c : ℝ) :
    greenCov (points (pairDomain (r.1, r.2.1) s)) (c • φ : PlaneTest) (c • φ : PlaneTest) =
      c ^ 2 * greenCov (points (pairDomain (r.1, r.2.1) s)) φ φ := by
  have hh := Lib.N30_2AmbientCov.ambient_cov_smul_self
    (pairDomain_admissible hr) (A := pairDomain (r.1, r.2.1) s) le_rfl c
    (asTest (pairDomain (r.1, r.2.1) s) φ)
  change greenCov (points (pairDomain (r.1, r.2.1) s))
    (fun z => c * (asTest (pairDomain (r.1, r.2.1) s) φ) z)
    (fun z => c * (asTest (pairDomain (r.1, r.2.1) s) φ) z) = _ at hh
  rw [Lib.N2_3.coe_asTest φ hφ] at hh
  exact hh

theorem pair_gaussian_scaled
    {M : Measure DoubleSample} {R : DoubleSample → PairRecord} {s : Side}
    (hG : PairGaussian M R s) (hR : AEMeasurable R M)
    {E : Set PairRecord} (hE : MeasurableSet E) (hfin : M (R ⁻¹' E) < ∞)
    (hgood : ∀ r ∈ E, ValidPair r s) (φ : PlaneTest)
    (hφ : ∀ r ∈ E, tsupport φ ⊆ points (pairDomain (r.1, r.2.1) s)) (c : ℝ) :
    (∫ x in R ⁻¹' E, cis (c * x.lift φ) ∂M) =
      ∫ x in R ⁻¹' E,
        charGaussian (c * ∫ z, pairHarmonic (R x) s z * φ z)
          (c ^ 2 * greenCov (points (pairDomain ((R x).1, (R x).2.1) s)) φ φ) ∂M := by
  have hh := hG E hE hfin hgood (c • φ)
    (fun r hr => (P205.tsupport_smul c φ).trans (hφ r hr))
  simp only [map_smul, smul_eq_mul] at hh
  rw [hh]
  apply setIntegral_congr_fun₀ (hR.nullMeasurable hE)
  intro x hx
  dsimp only
  rw [pair_green_smul (hgood (R x) hx) φ (hφ (R x) hx) c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by change _ * (c * _) = c * (_ * _); ring

theorem pair_kernel_character
    {M : Measure DoubleSample} [SFinite M] {R : DoubleSample → PairRecord}
    (hR : AEMeasurable R M) {s : Side} (hG : PairGaussian M R s)
    (V : Window) (E : Set PairRecord) (hE : MeasurableSet E)
    (hEV : ∀ r ∈ E, ValidPair r s ∧ V ≤ pairDomain (r.1, r.2.1) s)
    [SigmaFinite ((M.restrict (R ⁻¹' E)).map R)]
    (hH : AEMeasurable (fun x : DoubleSample => restrictField V x.lift)
      (M.restrict (R ⁻¹' E)))
    (K : Kernel PairRecord (Fld V)) [IsMarkovKernel K]
    (hj : (M.restrict (R ⁻¹' E)).map
      (fun x => (R x, restrictField V x.lift)) =
      ((M.restrict (R ⁻¹' E)).map R).compProd K) (φ : Test V) :
    ∀ᵐ r ∂(M.restrict (R ⁻¹' E)).map R,
      (∫ T, cis (T φ) ∂K r) = charGaussian (∫ z, pairHarmonic r s z * φ z)
        (greenCov (points (pairDomain (r.1, r.2.1) s)) φ φ) := by
  let := doubleSample_standardBorel
  let := pairRecord_standardBorel
  let : Nonempty DoubleSample :=
    ⟨(reduceField commonPeriod 0, defaultWall, defaultWall, ⟨Curve.const pole, 0⟩)⟩
  let μ := M.restrict (R ⁻¹' E)
  have hR' : AEMeasurable R μ := hR.restrict
  have hmem : ∀ᵐ r ∂μ.map R, r ∈ E :=
    (ae_map_iff hR' hE).mpr (ae_restrict_mem₀ (hR.nullMeasurable hE))
  apply kernel_gaussian_character_of_ae_windows μ R
    (fun x => restrictField V x.lift) hR' hH K hj
    (fun T => T φ) (LQGMetric.measurable_distOn_apply φ)
  · filter_upwards [hmem] with r hr
    have hgood := hEV r hr
    have hv := Lib.N26_1Fin.greenCov_nonneg (pairDomain_admissible hgood.1)
      le_rfl (asTest (pairDomain (r.1, r.2.1) s) φ)
    rwa [Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hgood.2)] at hv
  · intro F hF hfin c
    have he : (asTest ⊤ φ : ℂ → ℝ) = φ :=
      Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans le_top)
    have hfin' : M (R ⁻¹' (F ∩ E)) < ∞ := by
      simpa only [μ, Measure.restrict_apply₀ (hR'.nullMeasurable hF), preimage_inter]
        using hfin
    have hh := pair_gaussian_scaled hG hR (hF.inter hE) hfin'
      (fun r hr => (hEV r hr.2).1) (asTest ⊤ φ)
      (fun r hr => by rw [he]; exact φ.tsupport_subset.trans (hEV r hr.2).2) c
    simpa only [μ, Measure.restrict_restrict₀ (hR'.nullMeasurable hF),
      ← preimage_inter, Lib.N2_3R.restrictField_apply le_top, he] using hh

theorem pair_kernel_eq_gff_on_window
    {M : Measure DoubleSample} [SFinite M] {R : DoubleSample → PairRecord}
    (hR : AEMeasurable R M) {s : Side} (hG : PairGaussian M R s)
    (V : Window) (E : Set PairRecord) (hE : MeasurableSet E)
    (hEV : ∀ r ∈ E, ValidPair r s ∧ V ≤ pairDomain (r.1, r.2.1) s)
    [SigmaFinite ((M.restrict (R ⁻¹' E)).map R)]
    (hH : AEMeasurable (fun x : DoubleSample => restrictField V x.lift)
      (M.restrict (R ⁻¹' E)))
    (K : Kernel PairRecord (Fld V)) [IsMarkovKernel K]
    (hj : (M.restrict (R ⁻¹' E)).map
      (fun x => (R x, restrictField V x.lift)) =
      ((M.restrict (R ⁻¹' E)).map R).compProd K) :
    ∀ᵐ r ∂(M.restrict (R ⁻¹' E)).map R,
      K r = (gffLaw (pairDomain (r.1, r.2.1) s)
        (pairHarmonic r s)).map (restrictField V) := by
  apply pair_kernel_eq_gff_restriction s V K
  · have hmem : ∀ᵐ r ∂(M.restrict (R ⁻¹' E)).map R, r ∈ E :=
      (ae_map_iff hR.restrict hE).mpr (ae_restrict_mem₀ (hR.nullMeasurable hE))
    exact hmem.mono hEV
  · exact pair_kernel_character hR hG V E hE hEV hH K hj

end CriticalFK.P207
