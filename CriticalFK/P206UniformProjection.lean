import CriticalFK.P206LocalCharacters

/-! A fixed auxiliary projection works simultaneously in all shape windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

theorem fixed_shape_projection (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (P : AuxiliaryProjection U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    let G := P.map
    ∃ θ : Kernel AuxiliaryField (S10.Wall × ArcData),
      Measurable G ∧ IsSFiniteKernel θ ∧
      (∀ T c, G (shift T c) = G T) ∧
      IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw ∧
      (∀ᵐ J ∂auxiliaryLaw, restrictField V (G J.rep) = 0) ∧
      (∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - G J.rep) (points U)) ∧
      let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
      (auxiliaryLaw.compProd
        (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF))).map
        (fun x => ((R x.1, x.2), G x.1.rep)) =
      ((auxiliaryLaw.map R).compProd θ).prod
        (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) := by
  rcases P with ⟨G, hG, hshift, hzero, hind, hout, hharm⟩
  obtain ⟨κ, η, hκ, hη, he, hf⟩ :=
    local_shape_intensities hB hL p q B hball V hV E F hE hF hEV hFV
  let := hκ
  let := hη
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.1.1
  let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
  have hm : Measurable (fun J : AuxiliaryField => J.rep - G J.rep) :=
    measurable_distOn_iff.mpr fun φ =>
      ((measurable_distOn_apply φ).comp (N21_2Fin.measurable_rep commonPeriod_pos)).sub
        ((measurable_distOn_apply φ).comp (hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)))
  have hR : Measurable R := (N21_2Fin.measurable_reduce commonPeriod).comp hm
  have hN : Measurable (fun J : AuxiliaryField => G J.rep) :=
    hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  have hvanish : ∀ᵐ J ∂auxiliaryLaw, restrictField V (G J.rep) = 0 := by
    filter_upwards [hout] with J hJ
    apply restrictField_zero_of_larger hVU
    rwa [N25_2.restrictField_eq (show outsideOpens U ⊤ ≤ ⊤ from le_top)]
  have hlocal : ∀ᵐ J ∂auxiliaryLaw, localField V (R J) = localField V J :=
    hvanish.mono fun J hJ => localField_remove_zero V J (G J.rep) hJ
  let θ := (κ.prod η).comap (localField V) (P200.Aux.measurable_part V)
  refine ⟨θ, hG, inferInstance, hshift, hzero, hvanish, hharm, ?_⟩
  apply independent_intensity_joint auxiliaryLaw R hR _ hN
    (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep))
    (hind.symm.map_prod_eq_prod_map_map hR.aemeasurable hN.aemeasurable)
  filter_upwards [he, hf, hlocal] with J hJ hJ' hloc
  change (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF)) J =
    (κ.prod η) (localField V (R J))
  rw [Kernel.prod_apply, Kernel.prod_apply, hJ, hJ', hloc]


theorem fixed_marked_projection (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (P : AuxiliaryProjection U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    let G := P.map
    ∃ ν : Measure (PairRecord × PlaneField),
      Measurable G ∧ SFinite ν ∧
      (∀ T c, G (shift T c) = G T) ∧
      IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw ∧
      (∀ᵐ x ∂doubleLaw p q B, HarmonicDist (x.lift - G x.1.rep) (points U)) ∧
      ((doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}).map
        (fun x => ((initialRecord x, x.lift - G x.1.rep), G x.1.rep)) =
          ν.prod (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) := by
  let G := P.map
  obtain ⟨θ, hG, hθ, hshift, hnoise, hzero, hharm, hshape⟩ :=
    fixed_shape_projection hB hL p q B hball U V P hV hVU E F hE hF hEV hFV
  obtain ⟨D, hD, hDe⟩ :=
    initial_remainder_decoder hB hL p q B hball V E F hE hF hEV hFV G hG hshift hzero
  let := hθ
  let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
  have hR : Measurable R := (N21_2Fin.measurable_reduce commonPeriod).comp
    ((measurable_field_sub_map hG).comp (N21_2Fin.measurable_rep commonPeriod_pos))
  have hN : Measurable (fun J : AuxiliaryField => G J.rep) :=
    hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  let μ := (auxiliaryLaw.map R).compProd θ
  let ν := μ.map D
  let M := (doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}
  let S : DoubleSample → AuxiliaryField × (S10.Wall × ArcData) :=
    fun x => (x.1, (x.outer, x.observed))
  have hS : Measurable S :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  let A : AuxiliaryField × (S10.Wall × ArcData) →
      (AuxiliaryField × (S10.Wall × ArcData)) × PlaneField :=
    fun y => ((R y.1, y.2), G y.1.rep)
  have hA : Measurable A :=
    ((hR.comp measurable_fst).prodMk measurable_snd).prodMk (hN.comp measurable_fst)
  have he : M.map (A ∘ S) = μ.prod (auxiliaryLaw.map (fun J => G J.rep)) := by
    rw [← Measure.map_map hA hS, double_shape_restrict_map hB hL p q B hball hE hF]
    exact hshape
  have hD' : Measurable (Prod.map D (id : PlaneField → PlaneField)) :=
    hD.prodMap measurable_id
  refine ⟨ν, hG, inferInstance, hshift, hnoise,
    outer_remainder_harmonic hB hL p q B hball G U hharm, ?_⟩
  calc
    _ = M.map (Prod.map D id ∘ (A ∘ S)) := by
      apply Measure.map_congr
      filter_upwards [hDe] with x hx
      exact congrArg (fun y => (y, G x.1.rep)) hx.symm
    _ = (M.map (A ∘ S)).map (Prod.map D id) :=
      (Measure.map_map hD' (hA.comp hS)).symm
    _ = _ := by
      rw [he, ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id]


theorem fixed_marked_characters (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (P : AuxiliaryProjection U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    let G := P.map
    let M := (doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}
      let R := fun x : DoubleSample => (initialRecord x, x.lift - G x.1.rep)
      ∀ T : Set (PairRecord × PlaneField), MeasurableSet T → M (R ⁻¹' T) < ∞ →
        ∀ φ : PlaneTest,
          (∫ x in R ⁻¹' T, cis (x.lift φ) ∂M) =
            ∫ x in R ⁻¹' T,
              charGaussian ((x.lift - G x.1.rep) φ) (greenCov (points U) φ φ) ∂M := by
  let G := P.map
  obtain ⟨ν, hG, hν, hshift, hnoise, hharm, hj⟩ :=
    fixed_marked_projection hB hL p q B hball U V P hV hVU E F hE hF hEV hFV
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
  dsimp only
  intro T hT hfin φ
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
