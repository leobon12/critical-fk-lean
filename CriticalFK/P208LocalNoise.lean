import CriticalFK.P208LayerCountJoint
import CriticalFK.P208FiniteVersion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1

/-- A measurable restriction on the observed coordinate leaves its
conditional law unchanged on that restriction. -/
theorem condKernel_restrict_observation {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure (Z × X)) [IsFiniteMeasure μ]
    {V : Set Z} (hV : MeasurableSet V) :
    ∀ᵐ z ∂μ.fst, z ∈ V →
      (μ.restrict (Prod.fst ⁻¹' V)).condKernel z = μ.condKernel z := by
  have hf : (μ.restrict (Prod.fst ⁻¹' V)).fst = μ.fst.restrict V :=
    (Measure.restrict_map measurable_fst hV).symm
  have hd : μ.restrict (Prod.fst ⁻¹' V) =
      (μ.restrict (Prod.fst ⁻¹' V)).fst.compProd μ.condKernel := by
    rw [hf, restrict_compProd_left _ _ hV, μ.disintegrate μ.condKernel]
  have he := eq_condKernel_of_measure_eq_compProd μ.condKernel hd
  rw [hf] at he
  exact (ae_restrict_iff' hV).1 (he.mono fun _ h => h.symm)

/-- Restricting a count is precisely restriction on the retained count
coordinate, with the original field and layer kept. -/
theorem layerCountJoint_restrict {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    {V : Set Z} (hV : MeasurableSet V) :
    layerCountJoint P (K.restrict hV) =
      (layerCountJoint P K).restrict (Prod.fst ⁻¹' V) := by
  rw [layerCountJoint_eq, layerCountJoint_eq,
    Measure.restrict_map (by fun_prop) (measurable_fst hV)]
  let f : Fld U × Layer → Fld U := Prod.fst
  have hf : Measurable f := measurable_fst
  have he : (K.restrict hV).comap f hf =
      (K.comap f hf).restrict hV := by
    apply Kernel.ext
    intro x
    rfl
  rw [he, compProd_restrict_right]
  rfl

/-- The local version for a piece of the count gives the noise law in
the fibres of the original count, on that piece. No new conditional
probability is chosen after the avoided interior is observed. -/
theorem locally_counted_layer_noise_fibres {U B C : Window}
    (hU : ZBAdmissible U) (hBU : B ≤ U) (hBne : (points B).Nonempty)
    (hCU : C ≤ U) (hBC : Disjoint (points C) (points B))
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z]
    (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    [IsFiniteMeasure (layerCountJoint P K)]
    {V : Set Z} (hV : MeasurableSet V)
    (L : Kernel (Fld C) Z) [IsSFiniteKernel L]
    (hloc : ∀ᵐ T ∂P.map Prod.fst, (K.restrict hV) T = L (restrictField C T))
    (φ : Test U) :
    letI := P223.layer_standardBorel
    let M := layerCountJoint P K
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun x : Layer × Fld U => (x.1, (x.2 φ - E x.2, restrictField C x.2))
    ∀ᵐ z ∂M.fst, z ∈ V →
      let κ := (M.condKernel z).restrict {x | B ≤ P201.off U x.1}
      κ.map (fun x => (E x.2, R x)) =
        (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod (κ.map R) := by
  let := P223.layer_standardBorel
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  let : Nonempty (Layer × Fld U) := ⟨(emptyLayer, 0)⟩
  let k := L.comap (restrictField (U := U) C) (P201.res_meas hCU)
  let M := layerCountJoint P K
  have he : layerCountJoint P k = M.restrict (Prod.fst ⁻¹' V) :=
    (layerCountJoint_congr P k (K.restrict hV) (hloc.mono fun _ h => h.symm)).trans
      (layerCountJoint_restrict P K hV)
  have : IsFiniteMeasure (layerCountJoint P k) := by rw [he]; infer_instance
  have hn := counted_layer_noise_fibres hU hBU hBne hCU hBC hP L φ
  change ∀ᵐ z ∂(layerCountJoint P k).fst, _ at hn
  dsimp only [k] at he
  simp only [k, he] at hn
  have hf : (M.restrict (Prod.fst ⁻¹' V)).fst = M.fst.restrict V :=
    (Measure.restrict_map measurable_fst hV).symm
  rw [hf] at hn
  filter_upwards [(ae_restrict_iff' hV).1 hn,
    condKernel_restrict_observation M hV] with z hz hk
  intro hzV
  simpa only [hk hzV] using hz hzV

/-- A finite local count can be replaced by its sigma-finite finite-part
version in every restricted local identity. -/
theorem finitePart_local_restrict {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} (K : Kernel X Z) (L : Kernel Y Z) (r : X → Y)
    {V : Set Z} (hV : MeasurableSet V)
    (hfin : ∀ᵐ x ∂μ, K x univ < ⊤)
    (hloc : ∀ᵐ x ∂μ, (K.restrict hV) x = L (r x)) :
    ∀ᵐ x ∂μ, ((finitePart K).restrict hV) x = finitePart L (r x) := by
  filter_upwards [hfin, hloc] with x hf hl
  have hL : L (r x) univ < ⊤ := by
    rw [← hl, Kernel.restrict_apply, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt hf
  rw [Kernel.restrict_apply, finitePart_eq K hf, finitePart_eq L hL]
  exact hl

end CriticalFK.P208
