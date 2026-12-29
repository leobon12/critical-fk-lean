import CriticalFK.P208LayerNoiseProduct
import CriticalFK.P208NoiseDisintegrate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1

/-- The counted joint law, ordered for disintegration by the count.
The state in each fibre keeps both the layer and the entire field. -/
def layerCountJoint {U : Window} (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) :
    Measure (Z × (Layer × Fld U)) :=
  ((P.map Prod.snd).compProd
    ((P202.fibre U P).compProd (K.comap Prod.snd measurable_snd))).map
      (fun x => (x.2.2, (x.1, x.2.1)))

instance layerCountJoint_finite {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsFiniteKernel K] :
    IsFiniteMeasure (layerCountJoint P K) := by unfold layerCountJoint; infer_instance

/-- After disintegrating by a counted mark, noise in a fixed avoided
interior domain remains independent of the layer and the field remainder.
Restriction to avoidance is unnormalized, so this does not assume that
conditioning preserves the original field marginal. -/
theorem counted_layer_noise_fibres {U B C : Window}
    (hU : ZBAdmissible U) (hBU : B ≤ U) (hBne : (points B).Nonempty)
    (hCU : C ≤ U) (hBC : Disjoint (points C) (points B))
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z] (K : Kernel (Fld C) Z) [IsSFiniteKernel K]
    [IsFiniteMeasure (layerCountJoint P
      (K.comap (restrictField (U := U) C) (P201.res_meas hCU)))]
    (φ : Test U) :
    letI := P223.layer_standardBorel
    let k := K.comap (restrictField (U := U) C) (P201.res_meas hCU)
    let M := layerCountJoint P k
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun x : Layer × Fld U => (x.1, (x.2 φ - E x.2, restrictField C x.2))
    ∀ᵐ z ∂M.fst,
      let κ := (M.condKernel z).restrict {x | B ≤ P201.off U x.1}
      κ.map (fun x => (E x.2, R x)) =
        (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod (κ.map R) := by
  let := P223.layer_standardBorel
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  let : StandardBorelSpace (Fld C) := standardBorelSpace_distOn _
  let : Nonempty (Layer × Fld U) := ⟨(emptyLayer, 0)⟩
  let k := K.comap (restrictField (U := U) C) (P201.res_meas hCU)
  let η := (P202.fibre U P).compProd (k.comap Prod.snd measurable_snd)
  let μ := (P.map Prod.snd).compProd η
  let S : Set Layer := {A | B ≤ P201.off U A}
  let μB := ((P.map Prod.snd).restrict S).compProd η
  let M := layerCountJoint P k
  let E := energyReader (U := U) B (ambientVector B φ)
  let R := fun x : Layer × Fld U => (x.1, (x.2 φ - E x.2, restrictField C x.2))
  let t : Layer × (Fld U × Z) → Z × (Layer × Fld U) :=
    fun x => (x.2.2, (x.1, x.2.1))
  have ht : Measurable t := by fun_prop
  have hS : MeasurableSet S := measurable_layer_avoids hBU
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R := measurable_fst.prodMk
    ((((measurable_distOn_apply φ).sub hE).comp measurable_snd).prodMk
      ((P201.res_meas hCU).comp measurable_snd))
  have hrestrict : M.restrict (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)) = μB.map t := by
    change (μ.map t).restrict _ = _
    rw [Measure.restrict_map ht (measurable_snd (measurable_fst hS))]
    change (μ.restrict (Prod.fst ⁻¹' S)).map t = _
    rw [← restrict_compProd_left _ _ hS]
  apply noise_product_restricted_fibres M.fst M.condKernel
    (M.disintegrate M.condKernel) _ (measurable_fst hS) (hE.comp measurable_snd) hR
  rw [hrestrict, Measure.map_map (by fun_prop) ht,
    Measure.map_map (by fun_prop) ht]
  have hp := joint_layer_noise_product hU hBU hBne hCU hBC hP K φ
  let R₀ := fun x : Layer × (Fld U × Z) =>
    (x.1, ((x.2.1 φ - E x.2.1, restrictField C x.2.1), x.2.2))
  have hR₀ : Measurable R₀ := measurable_fst.prodMk
    (((((measurable_distOn_apply φ).sub hE).comp measurable_snd.fst).prodMk
      ((P201.res_meas hCU).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  exact noise_product_readout (hE.comp measurable_snd.fst) hR₀ hp
    (show Measurable (fun x : Layer × ((ℝ × Fld C) × Z) =>
      (x.2.2, (x.1, x.2.1))) by fun_prop)

end CriticalFK.P208
