import CriticalFK.P208GapCarpet
import CriticalFK.P208CarpetSide

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202 P209

/-- A local version of a count and an almost-everywhere local reader of
its mark describe the original marked experiment exactly. -/
theorem marked_count_readout {X Y Z A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] {r : X → Y} (hr : Measurable r)
    [SFinite (μ.map r)] (η : Kernel X Z) [IsSFiniteKernel η]
    (K : Kernel Y Z) [IsSFiniteKernel K]
    (hk : ∀ᵐ x ∂μ, η x = K (r x))
    {G : Y × Z → A} (hG : Measurable G) {g : X × Z → A}
    (hg : ∀ᵐ x ∂μ.compProd η, G (r x.1, x.2) = g x) :
    (μ.compProd η).map (fun x => (r x.1, (x.2, g x))) =
      (μ.map r).compProd (markCount K hG) := by
  rw [compProd_markCount, ← map_compProd_readout μ hr η K hk,
    Measure.map_map (measurable_fst.prodMk (measurable_snd.prodMk hG))
      (show Measurable (fun x : X × Z => (r x.1, x.2)) by fun_prop)]
  apply Measure.map_congr
  exact hg.mono fun x hx => Prod.ext rfl (Prod.ext rfl hx.symm)

/-- Adding a deterministic layer before counting or reading it after
counting gives the same marked field/layer law. -/
theorem layerCountJoint_graph {U : Window}
    (μ : Measure (Fld U)) [IsFiniteMeasure μ]
    {F : Fld U → Layer} (hF : Measurable F)
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    layerCountJoint (μ.map (fun T => (T, F T))) K =
      (μ.compProd K).map (fun x => (x.2, (F x.1, x.1))) := by
  rw [layerCountJoint_eq]
  have he := map_compProd_readout μ (measurable_id.prodMk hF) K
    (K.comap Prod.fst measurable_fst) (ae_of_all _ fun _ => rfl)
  simp only [id_eq] at he
  rw [← he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- One choice of the local kernel and gap reader simultaneously gives
the original joint law and every compact-collar version. -/
theorem side_gap_experiment (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H : Window) {B : Set Wall} (hB : MeasurableSet B)
    (hin : ∀ W ∈ B, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hB))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hB J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s),
        ∃ G : Fld (sideWindow W s) × Wall → ℝ, ∃ hG : Measurable G,
          (∀ᵐ x ∂(lk p E W).compProd (realLiftCount q hB),
            G (restrictField (sideWindow W s) x.1, x.2) = realWallGap x.1 x.2) ∧
          ((lk p E W).compProd (realLiftCount q hB)).map
            (fun x => (restrictField (sideWindow W s) x.1,
              (x.2, realWallGap x.1 x.2))) =
                (gffLaw (sideWindow W s) (fun _ => W.datum s)).compProd
                  (markCount (finitePart (realLocalCount hHU K)) hG) ∧
          ∀ F : Finset (ℕ × ℕ),
            ∃ L : Kernel (Fld (H ⊓ oc F)) (Wall × ℝ), IsSFiniteKernel L ∧
              ∀ᵐ T ∂gffLaw (sideWindow W s) (fun _ => W.datum s),
                ((markCount (finitePart (realLocalCount hHU K)) hG).restrict
                  (measurable_fst (measurableSet_inside (oc F)))) T =
                    L (restrictField (H ⊓ oc F) T) := by
  obtain ⟨K, hK, hc⟩ := side_gap_count_collars hb hl p q hE hfin H hB hin
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, ae_wall_field_of hb p hfin hK,
    ae_all_iff.mpr (fun s => side_law hb p hE hfin s)] with W hW hk hs
  intro s hHU
  obtain ⟨G, hG, hg, hloc⟩ := hW s hHU
  refine ⟨G, hG, hg, ?_, hloc⟩
  have hk' : ∀ᵐ T ∂lk p E W,
      realLiftCount q hB T = finitePart (realLocalCount hHU K)
        (restrictField (sideWindow W s) T) := by
    filter_upwards [hk] with T hT
    apply finitePart_congr
    change ((loopIntensity q).restrict hB) (reduceField commonPeriod T) =
      K (reduceField commonPeriod (restrictField H (restrictField (sideWindow W s) T)))
    rw [← localField_reduce_restrict H (sideWindow W s) hHU T]
    exact hT
  rw [← (hs s).2]
  exact marked_count_readout (lk p E W) (P201.res_meas le_top)
    (realLiftCount q hB) (finitePart (realLocalCount hHU K)) hk' hG hg

/-- Reading the canonical parent layer from the marked original law
produces the exact disintegration-based counted layer experiment. -/
theorem marked_parent_layer_readout {U : Window} (hU : IsDirichletDomain U)
    (c : ℝ) (μ : Measure (PlaneField × Wall)) [SFinite μ]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K]
    (he : μ.map (fun x => (restrictField U x.1, (x.2, realWallGap x.1 x.2))) =
      (gffLaw U (fun _ => c)).compProd K)
    (hm : AEMeasurable (fun x : PlaneField × Wall => realWallGap x.1 x.2) μ) :
    letI := (canonical_pair_coupling hU c).1
    μ.map (fun x => ((x.2, realWallGap x.1 x.2),
      (tv U c (restrictField U x.1), restrictField U x.1))) =
        layerCountJoint (pairLaw U c) K := by
  letI := (canonical_pair_coupling hU c).1
  have htv := (canonical_fullLayer_map hU c).1
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (admissible_of_dirichlet hU)
      (locallyIntegrableOn_const _)
  have hread : AEMeasurable
      (fun x : PlaneField × Wall => (restrictField U x.1, (x.2, realWallGap x.1 x.2))) μ :=
    ((P201.res_meas le_top).comp measurable_fst).aemeasurable.prodMk
      (measurable_snd.aemeasurable.prodMk hm)
  change μ.map _ = layerCountJoint
    ((gffLaw U (fun _ => c)).map (fun T => (T, tv U c T))) K
  rw [layerCountJoint_graph _ htv, ← he,
    AEMeasurable.map_map_of_aemeasurable
      (show AEMeasurable (fun x : Fld U × (Wall × ℝ) => (x.2, (tv U c x.1, x.1)))
        (μ.map (fun x => (restrictField U x.1, (x.2, realWallGap x.1 x.2)))) from
          (measurable_snd.prodMk ((htv.comp measurable_fst).prodMk measurable_fst)).aemeasurable)
      hread]
  rfl

end CriticalFK.P208
