import CriticalFK.P207PairDomains
import CriticalFK.P205Mean
import CriticalFK.P202Fibre
import CriticalFK.P206Disintegrate

/-! Conditional characters and the actual doubly cut Gaussian law. The
readout and character measurability premises are explicit: the tested
integral identity alone does not discharge those obligations. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P207
open S10

/-- The retained record need only be almost-everywhere measurable, as in
the finite clause of L6.3. No globally Borel replacement changes the record. -/
theorem kernel_character_of_ae_windows
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (R : X → Y) (H : X → Z)
    (hR : AEMeasurable R μ) (hH : AEMeasurable H μ) [SigmaFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    (f : Z → ℂ) (hf : Measurable f) (hfb : ∀ z, ‖f z‖ ≤ 1)
    (g : Y → ℂ) (hg : AEStronglyMeasurable g (μ.map R))
    (hgb : ∀ᵐ y ∂μ.map R, ‖g y‖ ≤ 1)
    (hchar : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ →
      (∫ x in R ⁻¹' E, f (H x) ∂μ) = ∫ x in R ⁻¹' E, g (R x) ∂μ) :
    (fun y => ∫ z, f z ∂K y) =ᵐ[μ.map R] g := by
  have hfm : StronglyMeasurable (fun y => ∫ z, f z ∂K y) :=
    hf.stronglyMeasurable.integral_kernel
  have hb : ∀ y, ‖∫ z, f z ∂K y‖ ≤ 1 := fun y => by
    simpa using (norm_integral_le_of_norm_le_const (μ := K y) (.of_forall hfb))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro E _ hfin
    letI : IsFiniteMeasure ((μ.map R).restrict E) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound hfm.aestronglyMeasurable 1 (.of_forall hb)
  · intro E _ hfin
    letI : IsFiniteMeasure ((μ.map R).restrict E) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound hg.restrict 1 (ae_restrict_of_ae hgb)
  · intro E hE hfin
    have hpre : μ (R ⁻¹' E) < ∞ := by
      rwa [Measure.map_apply_of_aemeasurable hR hE] at hfin
    have hrect : ((μ.map R).compProd K) (E ×ˢ univ) < ∞ := by
      rw [Measure.compProd_apply_prod hE MeasurableSet.univ]
      simpa using hfin
    letI : IsFiniteMeasure (((μ.map R).compProd K).restrict (E ×ˢ univ)) :=
      ⟨by simpa using hrect⟩
    have hi : IntegrableOn (fun x : Y × Z => f x.2) (E ×ˢ univ)
        ((μ.map R).compProd K) :=
      Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x => hfb x.2)
    calc
      _ = ∫ x in E ×ˢ univ, f x.2 ∂(μ.map R).compProd K := by
        rw [Measure.setIntegral_compProd hE MeasurableSet.univ hi]
        simp only [Measure.restrict_univ]
      _ = ∫ x in R ⁻¹' E, f (H x) ∂μ := by
        rw [← hj, setIntegral_map (f := fun x : Y × Z => f x.2)
          (hE.prod MeasurableSet.univ) (hf.comp measurable_snd).aestronglyMeasurable
          (hR.prodMk hH)]
        apply setIntegral_congr_set
        exact .of_forall fun x => by simp
      _ = ∫ x in R ⁻¹' E, g (R x) ∂μ := hchar E hE hpre
      _ = ∫ y in E, g y ∂μ.map R := (setIntegral_map hE hg hR).symm

theorem pair_gff_restriction_character {r : PairRecord} {s : Side}
    (hr : ValidPair r s) {V : Window} (hV : V ≤ pairDomain (r.1, r.2.1) s)
    (φ : Test V) :
    (∫ T, cis (T φ) ∂(gffLaw (pairDomain (r.1, r.2.1) s)
      (pairHarmonic r s)).map (restrictField V)) =
      charGaussian (∫ z, pairHarmonic r s z * φ z)
        (greenCov (points (pairDomain (r.1, r.2.1) s)) φ φ) := by
  have hm := (P205.pair_unique r s hr).1.1.locallyIntegrableOn
    (points (pairDomain (r.1, r.2.1) s))
  have hc : Measurable (fun T : Fld V => cis (T φ)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  rw [integral_map (Lib.N25_2.measurable_restrictField hV).aemeasurable
    hc.aestronglyMeasurable]
  simp only [Lib.N2_3R.restrictField_apply hV]
  have hh := Lib.N26_1Fin.gff_char (pairDomain_admissible hr)
    (Lib.N25_2.gff_gffLaw (pairDomain_admissible hr) hm)
    (asTest (pairDomain (r.1, r.2.1) s) φ)
  change (∫ T, cis (T (asTest (pairDomain (r.1, r.2.1) s) φ))
    ∂gffLaw (pairDomain (r.1, r.2.1) s) (pairHarmonic r s)) = _ at hh
  rw [hh, Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hV)]

/-- Countably many rational combinations suffice to identify all fibers on
one full-measure event. In particular there is no uncountable intersection
of exceptional sets indexed by field tests. -/
theorem pair_kernel_eq_gff_restriction {ν : Measure PairRecord}
    (s : Side) (V : Window) (K : Kernel PairRecord (Fld V)) [IsMarkovKernel K]
    (hgood : ∀ᵐ r ∂ν, ValidPair r s ∧ V ≤ pairDomain (r.1, r.2.1) s)
    (hchar : ∀ φ : Test V, ∀ᵐ r ∂ν,
      (∫ T, cis (T φ) ∂K r) = charGaussian (∫ z, pairHarmonic r s z * φ z)
        (greenCov (points (pairDomain (r.1, r.2.1) s)) φ φ)) :
    ∀ᵐ r ∂ν, K r = (gffLaw (pairDomain (r.1, r.2.1) s)
      (pairHarmonic r s)).map (restrictField V) := by
  classical
  let test : (Σ t : Finset (ℕ × ℕ), (t → ℚ)) → Test V :=
    fun j => ∑ i : j.1, (j.2 i : ℝ) • LQGMetric.distGen V i
  have hall : ∀ᵐ r ∂ν, ∀ j : Σ t : Finset (ℕ × ℕ), (t → ℚ),
      (∫ T, cis (T (test j)) ∂K r) =
        charGaussian (∫ z, pairHarmonic r s z * test j z)
          (greenCov (points (pairDomain (r.1, r.2.1) s)) (test j) (test j)) :=
    ae_all_iff.mpr fun j => hchar (test j)
  filter_upwards [hall, hgood] with r hw hr
  letI : IsProbabilityMeasure (gffLaw (pairDomain (r.1, r.2.1) s)
      (pairHarmonic r s)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (pairDomain_admissible hr.1)
      ((P205.pair_unique r s hr.1).1.1.locallyIntegrableOn _)
  apply InteractingSLE.RandomTest.ext_of_integral_cexp_rat
  intro t q
  have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
  simp only [he]
  exact (hw ⟨t, q⟩).trans (pair_gff_restriction_character hr.1 hr.2 _).symm

end CriticalFK.P207
