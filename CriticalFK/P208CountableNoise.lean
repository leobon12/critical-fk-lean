import CriticalFK.P208LocalNoise
import CriticalFK.P208CountableTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open Lib.N79_1Lwc
namespace CriticalFK.P208
open S10 P202 Lib.N22_1

/-- Countably many local count identities give the noise laws on one
conull set of the original counted-mark marginal. The field and its
layer remain in each conditional sample. -/
theorem counted_layer_noise_countable {U : Window} (hU : ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z]
    (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    [IsFiniteMeasure (layerCountJoint P K)]
    (V : Finset (ℕ × ℕ) → Set Z) (hV : ∀ F, MeasurableSet (V F))
    (hloc : ∀ F, ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Z, IsSFiniteKernel L ∧
        ∀ᵐ T ∂P.map Prod.fst, (K.restrict (hV F)) T = L (restrictField C T)) :
    letI := P223.layer_standardBorel
    let M := layerCountJoint P K
    ∀ᵐ z ∂M.fst, ∀ (d : Comb) (F : Finset (ℕ × ℕ)),
      fb F ≤ U → (points (fb F)).Nonempty → z ∈ V F →
      let φ := tst d U
      let E := energyReader (U := U) (fb F) (ambientVector (fb F) φ)
      let ν := (M.condKernel z).restrict {x | fb F ≤ P201.off U x.1}
      ν.map (fun x => (E x.2, (x.2 φ - E x.2, x.1))) =
        (gaussianReal 0 (greenCov (points (fb F)) φ φ).toNNReal).prod
          (ν.map (fun x => (x.2 φ - E x.2, x.1))) := by
  let := P223.layer_standardBorel
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  let : Nonempty (Layer × Fld U) := ⟨(emptyLayer, 0)⟩
  apply ae_all_iff.2
  intro d
  apply ae_all_iff.2
  intro F
  by_cases hFU : fb F ≤ U
  · by_cases hne : (points (fb F)).Nonempty
    · obtain ⟨C, hCU, hCF, L, hL, he⟩ := hloc F
      let := hL
      filter_upwards [locally_counted_layer_noise_fibres hU hFU hne hCU hCF hP K
        (hV F) L he (tst d U)] with z hz
      intro _ _ hzV
      let E := energyReader (U := U) (fb F) (ambientVector (fb F) (tst d U))
      have hE : Measurable E := measurable_energyReader _ _
      have hR : Measurable (fun x : Layer × Fld U =>
          (x.1, (x.2 (tst d U) - E x.2, restrictField C x.2))) :=
        measurable_fst.prodMk
          ((((measurable_distOn_apply _).sub hE).comp measurable_snd).prodMk
            ((P201.res_meas hCU).comp measurable_snd))
      exact noise_product_readout (hE.comp measurable_snd) hR (hz hzV)
        (show Measurable (fun x : Layer × (ℝ × Fld C) => (x.2.1, x.1)) by fun_prop)
    · exact ae_of_all _ fun _ _ h => False.elim (hne h)
  · exact ae_of_all _ fun _ h => False.elim (hFU h)

/-- Removing only infinite junk values preserves the local count
identities needed in the common-conull-set theorem. -/
theorem finitePart_count_local_versions {U : Window}
    {P : Measure (Fld U × Layer)} (K : Kernel (Fld U) Wall)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ⊤)
    (V : Finset (ℕ × ℕ) → Set Wall) (hV : ∀ F, MeasurableSet (V F))
    (hloc : ∀ F, ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Wall,
        ∀ᵐ T ∂P.map Prod.fst, (K.restrict (hV F)) T = L (restrictField C T)) :
    ∀ F, ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Wall, IsSFiniteKernel L ∧
        ∀ᵐ T ∂P.map Prod.fst,
          ((finitePart K).restrict (hV F)) T = L (restrictField C T) := by
  intro F
  obtain ⟨C, hCU, hCF, L, he⟩ := hloc F
  exact ⟨C, hCU, hCF, finitePart L, inferInstance,
    finitePart_local_restrict K L (restrictField C) (hV F) hfin he⟩

end CriticalFK.P208
