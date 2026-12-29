import CriticalFK.P208LayerNoise
import CriticalFK.P208NoiseFibres

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1

/-- Avoiding a fixed open test domain is an observation of the closed
layer. This includes the empty test domain and arbitrary junk layers. -/
theorem measurable_layer_avoids {U B : Window} (hBU : B ≤ U) :
    MeasurableSet {A : Layer | B ≤ P201.off U A} := by
  have he : {A : Layer | B ≤ P201.off U A} =
      {A : Layer | (A.trace ∩ points B).Nonempty}ᶜ := by
    ext A
    constructor
    · intro h ⟨z, hzA, hzB⟩
      exact (h hzB).2 hzA
    · intro h z hz
      exact ⟨hBU hz, fun hzA => h ⟨z, hzA, hz⟩⟩
  rw [he]
  exact (P202.measurable_layer_hit B.isOpen).compl

/-- Interior noise stays independent of the observed layer, remainder,
collar, and counted mark, on the unnormalized layer-avoidance event.
The counting kernel may be sigma-finite. -/
theorem joint_layer_noise_product {U B C : Window}
    (hU : ZBAdmissible U) (hBU : B ≤ U) (hBne : (points B).Nonempty)
    (hCU : C ≤ U) (hBC : Disjoint (points C) (points B))
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z] (K : Kernel (Fld C) Z) [IsSFiniteKernel K]
    (φ : Test U) :
    let k := K.comap (restrictField (U := U) C) (P201.res_meas hCU)
    let μ := ((P.map Prod.snd).restrict {A | B ≤ P201.off U A}).compProd
      ((P202.fibre U P).compProd (k.comap Prod.snd measurable_snd))
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun x : Layer × (Fld U × Z) =>
      (x.1, ((x.2.1 φ - E x.2.1, restrictField C x.2.1), x.2.2))
    μ.map (fun x => (E x.2.1, R x)) =
      (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod (μ.map R) := by
  let k := K.comap (restrictField (U := U) C) (P201.res_meas hCU)
  let η := (P202.fibre U P).compProd (k.comap Prod.snd measurable_snd)
  let ν := (P.map Prod.snd).restrict {A | B ≤ P201.off U A}
  let E := energyReader (U := U) B (ambientVector B φ)
  let R := fun T : Fld U => (T φ - E T, restrictField C T)
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R :=
    ((measurable_distOn_apply φ).sub hE).prodMk (P201.res_meas hCU)
  have hgood : ∀ᵐ A ∂P.map Prod.snd, LayerNoiseLaw U (P202.fibre U P A) A := by
    have := P223.layer_standardBorel
    have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
    exact P202.ae_map_of measurable_snd (fibre_layer_noise_law hU hP)
  have hη (A : Layer) : η A = (P202.fibre U P A).compProd k := by
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    congr 1
  apply mixture_noise_product ν η _ (hE.comp measurable_fst)
    ((hR.comp measurable_fst).prodMk measurable_snd)
  filter_upwards [ae_restrict_of_ae hgood,
    ae_restrict_mem (measurable_layer_avoids hBU)] with A hA hB
  rw [hη]
  have he := map_compProd_readout (P202.fibre U P A) hR k
    (K.comap Prod.snd measurable_snd) (ae_of_all _ fun _ => rfl)
  simp only [Function.comp_apply]
  rw [he]
  exact hA B C hB hBne hCU hBC φ Z K inferInstance

end CriticalFK.P208
