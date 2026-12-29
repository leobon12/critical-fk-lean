import CriticalFK.P206ProjectionCharacters

/-! The interior Gaussian character on finite windows retaining the actual
level and the real remainder. These are the inputs to domain exhaustion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

theorem local_marked_characters (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (hU : ZBAdmissible U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ G : PlaneField → PlaneField, Measurable G ∧
      (∀ T c, G (shift T c) = G T) ∧
      (∀ᵐ x ∂doubleLaw p q B, HarmonicDist (x.lift - G x.1.rep) (points U)) ∧
      let M := (doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}
      let R := fun x : DoubleSample => (initialRecord x, x.lift - G x.1.rep)
      ∀ T : Set (PairRecord × PlaneField), MeasurableSet T → M (R ⁻¹' T) < ∞ →
        ∀ φ : PlaneTest,
          (∫ x in R ⁻¹' T, cis (x.lift φ) ∂M) =
            ∫ x in R ⁻¹' T,
              charGaussian ((x.lift - G x.1.rep) φ) (greenCov (points U) φ φ) ∂M := by
  obtain ⟨G, ν, hG, hν, hshift, hnoise, hharm, hj⟩ :=
    local_marked_projection hB hL p q B hball U V hU hV hVU E F hE hF hEV hFV
  let := hν
  have hNm : Measurable (fun J : AuxiliaryField => G J.rep) :=
    hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  let : IsProbabilityMeasure (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) :=
    (Measure.isProbabilityMeasure_map_iff hNm.aemeasurable).2 inferInstance
  have hsub : Measurable (fun x : PlaneField × PlaneField => x.1 - x.2) :=
    measurable_distOn_iff.mpr fun φ =>
      ((measurable_distOn_apply φ).comp measurable_fst).sub
        ((measurable_distOn_apply φ).comp measurable_snd)
  have hpair := ((P205.U6_1f_measurability_of hB hL).2.2 p q B hball).1
  have hN : Measurable (fun x : DoubleSample => G x.1.rep) := hNm.comp measurable_fst
  have hR : AEMeasurable (fun x : DoubleSample => (initialRecord x, x.lift - G x.1.rep))
      (doubleLaw p q B) :=
    hpair.fst.prodMk (hsub.comp_aemeasurable (hpair.snd.prodMk hN.aemeasurable))
  refine ⟨G, hG, hshift, hharm, fun T hT hfin φ => ?_⟩
  have hc : (∫ N : PlaneField, cis (N φ)
      ∂auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) =
      charGaussian 0 (greenCov (points U) φ φ) := by
    change (∫ N, (cis ∘ fun h : PlaneField => h φ) N
      ∂auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) = _
    rw [integral_map hNm.aemeasurable
      ((by unfold cis; fun_prop : Continuous cis).measurable.comp
        (measurable_distOn_apply φ)).aestronglyMeasurable]
    exact extended_gaussian_character hnoise φ
  have ht := product_readout_character hR.restrict hN.aemeasurable.restrict hj hT hfin
    (fun y : PairRecord × PlaneField => y.2 φ)
    ((measurable_distOn_apply φ).comp measurable_snd)
    (fun N : PlaneField => N φ) (measurable_distOn_apply φ)
    (greenCov (points U) φ φ) hc
  convert ht using 1
  congr 1
  funext x
  change cis (x.lift φ) = cis ((x.lift φ - G x.1.rep φ) + G x.1.rep φ)
  rw [sub_add_cancel]

end CriticalFK.P206
