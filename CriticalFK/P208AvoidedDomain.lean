import CriticalFK.P208CountableAvoidance
import CriticalFK.P208CountableNoise

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open Lib.N79_1Field Lib.N79_1Lwc InteractingSLE.GFF
namespace CriticalFK.P208
open S10 P202 Lib.N22_1

/-- Intrinsic compact noise identifies the law on an avoided subdomain.
The field's original subdomain marginal is checked before avoidance;
the restriction itself remains unnormalized. -/
theorem avoided_domain_product {U D : Window}
    (hD : ZBAdmissible D) (hDU : D ≤ U) (hne : (points D).Nonempty)
    (Λ : Measure (Layer × Fld U)) [IsFiniteMeasure Λ]
    {κ : Measure (Fld D)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points D))
    (hH : InnerProductSpace.HarmonicOnNhd m (points D))
    (hκ : P201.Chars κ m D)
    (hac : (Λ.map (fun x => restrictField D x.2)) ≪ κ)
    (hp : ∀ (d : Comb) (F : Finset (ℕ × ℕ)),
      kb F ⊆ points D → (points (fb F)).Nonempty →
      let φ := tst d U
      let E := energyReader (U := U) (fb F) (ambientVector (fb F) φ)
      let ν := Λ.restrict {x | fb F ≤ P201.off U x.1}
      ν.map (fun x => (E x.2, (x.2 φ - E x.2, x.1))) =
        (gaussianReal 0 (greenCov (points (fb F)) φ φ).toNNReal).prod
          (ν.map (fun x => (x.2 φ - E x.2, x.1)))) :
    let μ := Λ.map (fun x => (restrictField D x.2, x.1))
    let ν := μ.restrict (Prod.snd ⁻¹' {A | D ≤ P201.off U A})
    ν = κ.prod ν.snd := by
  let r : Layer × Fld U → Fld D × Layer := fun x => (restrictField D x.2, x.1)
  have hr : Measurable r := ((P201.res_meas hDU).comp measurable_snd).prodMk measurable_fst
  let μ := Λ.map r
  have hac' : μ.map Prod.fst ≪ κ := by
    dsimp only [μ]
    rwa [Measure.map_map measurable_fst hr]
  apply avoiding_layer_product_countable hD hDU hne hm hH hκ measurable_id hac'
  intro d hd F hFD hFne
  have hBD : fb F ≤ D := (fb_sub_kb F).trans hFD
  have hS : MeasurableSet {A : Layer | fb F ≤ P201.off U A} :=
    measurable_layer_avoids (hBD.trans hDU)
  have hs : μ.restrict (Prod.snd ⁻¹' {A | fb F ≤ P201.off U A}) =
      (Λ.restrict {x | fb F ≤ P201.off U x.1}).map r :=
    Measure.restrict_map hr (measurable_snd hS)
  have hEm : Measurable (energyReader (U := D) (fb F) (ambientVector (fb F) (tst d D))) :=
    measurable_energyReader _ _
  dsimp only [id_eq]
  have hRm : Measurable (fun x : Fld D × Layer =>
      (x.1 (tst d D) - energyReader (fb F) (ambientVector (fb F) (tst d D)) x.1, x.2)) :=
    (((measurable_distOn_apply _).sub hEm).comp measurable_fst).prodMk measurable_snd
  have hNm : Measurable (fun x : Fld D × Layer =>
      (energyReader (fb F) (ambientVector (fb F) (tst d D)) x.1,
        (x.1 (tst d D) - energyReader (fb F) (ambientVector (fb F) (tst d D)) x.1, x.2))) :=
    (hEm.comp measurable_fst).prodMk hRm
  rw [hs, Measure.map_map hNm hr, Measure.map_map hRm hr]
  have htest (T : Fld U) : restrictField D T (tst d D) = T (tst d U) := by
    rw [Lib.N25_2.restrictField_eq hDU, restrictDist_apply]
    congr 1
    ext z
    rw [← testIncl_tst_inside hDU d hd, coe_testIncl hDU]
  have hE (T : Fld U) :
      energyReader (fb F) (ambientVector (fb F) (tst d D)) (restrictField D T) =
        energyReader (fb F) (ambientVector (fb F) (tst d U)) T := by
    rw [← testIncl_tst_inside hDU d hd]
    exact (energyReader_testIncl_restrict hDU hBD _ _).symm
  have hcoe : (tst d U : ℂ → ℝ) = tst d D := by
    rw [← testIncl_tst_inside hDU d hd, coe_testIncl hDU]
  simpa only [Function.comp_def, r, htest, hE, hcoe] using hp d F hFD hFne

/-- In almost every original counted-loop fibre, every admissible
subdomain has the avoidance law as soon as its uncut Gaussian marginal
is established. All locality exceptions were removed countably first. -/
theorem counted_avoided_domain_product {U : Window} (hU : ZBAdmissible U)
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
    ∀ᵐ z ∂M.fst, ∀ D : Window, ZBAdmissible D → D ≤ U → (points D).Nonempty →
      (∀ F, kb F ⊆ points D → z ∈ V F) →
      ∀ (κ : Measure (Fld D)), IsProbabilityMeasure κ →
      ∀ m : ℂ → ℝ, LocallyIntegrableOn m (points D) →
      InnerProductSpace.HarmonicOnNhd m (points D) → P201.Chars κ m D →
      ((M.condKernel z).map (fun x => restrictField D x.2) ≪ κ) →
      let μ := (M.condKernel z).map (fun x => (restrictField D x.2, x.1))
      let ν := μ.restrict (Prod.snd ⁻¹' {A | D ≤ P201.off U A})
      ν = κ.prod ν.snd := by
  let := P223.layer_standardBorel
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  let : Nonempty (Layer × Fld U) := ⟨(emptyLayer, 0)⟩
  filter_upwards [counted_layer_noise_countable hU hP K V hV hloc] with z hz
  intro D hD hDU hne hVD κ hprob m hm hH hκ hac
  let := hprob
  apply avoided_domain_product hD hDU hne _ hm hH hκ hac
  intro d F hFD hFne
  exact hz d F (((fb_sub_kb F).trans hFD).trans hDU) hFne (hVD F hFD)

end CriticalFK.P208
