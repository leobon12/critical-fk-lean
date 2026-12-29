import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! P1965: three facts on kernels which are used for the records with fresh loops (`P1942.Gap3`). No geometry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P1965

/-- A map f which is, after composition with φ, a.e. equal to a Borel map, is a.e. measurable for the image law. -/
theorem aem_of_comp {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] {μ : Measure X} [SFinite μ] {φ : X → Y} (hφ : Measurable φ)
    {g : X → Z} (hg : Measurable g) {f : Y → Z} (h : ∀ᵐ x ∂μ, g x = f (φ x)) : AEMeasurable f (μ.map φ) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Measure.eq_zero_of_isEmpty μ, Measure.map_zero]
    exact aemeasurable_zero_measure
  have ac : μ.map φ ≪ μ.toFinite.map φ := (absolutelyContinuous_toFinite μ).map hφ
  refine AEMeasurable.mono_ac ?_ ac
  have h' : ∀ᵐ x ∂μ.toFinite, g x = f (φ x) := by rw [ae_toFinite]; exact h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h')
  let κ := condDistrib (id : X → X) φ μ.toFinite
  have hB : MeasurableSet {q : Y × X | q.2 ∉ N ∧ φ q.2 = q.1} :=
    (measurable_snd hNm.compl).inter (measurableSet_eq_fun (hφ.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ q ∂(μ.toFinite.map φ) ⊗ₘ κ, q.2 ∉ N ∧ φ q.2 = q.1 := by
    rw [compProd_map_condDistrib hφ.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hφ.prodMk measurable_id).aemeasurable hB).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with w hw using ⟨hw, rfl⟩
  have h2 : ∀ᵐ y ∂μ.toFinite.map φ, ∀ᵐ x ∂κ y, g x = f y := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy
    filter_upwards [hy] with x hx
    by_contra hc
    exact hx.1 (hN (by simpa [hx.2] using hc))
  refine NullMeasurable.aemeasurable fun A hA => ?_
  have hS : MeasurableSet {y | κ y (g ⁻¹' A) = 1} := (Kernel.measurable_coe κ (hg hA)) (measurableSet_singleton 1)
  refine hS.nullMeasurableSet.congr ?_
  filter_upwards [h2] with y hy
  refine propext ?_
  change κ y (g ⁻¹' A) = 1 ↔ f y ∈ A
  constructor
  · intro h3
    by_contra hc
    have : κ y (g ⁻¹' A) = 0 := measure_eq_zero_iff_ae_notMem.2 (hy.mono fun x hx hm => hc (hx ▸ hm))
    rw [this] at h3; exact zero_ne_one h3
  · intro h3
    refine (measure_congr ?_).trans (measure_univ (μ := κ y))
    exact hy.mono fun x hx => propext ⟨fun _ => trivial, fun _ => by change g x ∈ A; rwa [hx]⟩

/-- A kernel which reads f only may be drawn before the image under f. -/
theorem map_compProd_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) [SFinite μ]
    {f : A → B} (hf : Measurable f) (κ : Kernel B C) [IsSFiniteKernel κ] :
    (μ.map f) ⊗ₘ κ = (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- If F is independent of b under ν ⊗ K, then it is independent of everything from which b is read, for every law with b in the class of ν. -/
theorem free_lift {A B C J H : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace J] [MeasurableSpace H]
    [MeasurableSpace.CountablyGenerated H] {μ : Measure A} [SFinite μ] {c : A → B} (hc : Measurable c) (K : Kernel B J) [IsMarkovKernel K]
    {F : B × J → H} (hF : Measurable F) {l : Measure H} [IsProbabilityMeasure l] {ν : Measure B} [IsFiniteMeasure ν]
    (h : (ν ⊗ₘ K).map (fun y => (y.1,F y)) = ν.prod l) (ac : μ.map c ≪ ν) {k : A → C} (hk : Measurable k) :
    (μ ⊗ₘ K.comap c hc).map (fun y => (k y.1,F (c y.1,y.2))) = (μ.map k).prod l := by
  let L : Kernel B H := (Kernel.id ×ₖ K).map F
  have hL : ∀ b, L b = (K b).map fun j => F (b,j) := fun b => by
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    rfl
  have mj : ∀ b, Measurable fun j => F (b,j) := fun b => hF.comp measurable_prodMk_left
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hF
  have e1 : ν ⊗ₘ L = ν ⊗ₘ Kernel.const B l := by
    rw [Measure.compProd_const, ← h]
    ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk hF) hs, Measure.compProd_apply hs, Measure.compProd_apply ((measurable_fst.prodMk hF) hs)]
    refine lintegral_congr fun b => ?_
    rw [hL, Measure.map_apply (mj _) (measurable_prodMk_left hs)]
    rfl
  have e2 : ∀ᵐ a ∂μ, (K (c a)).map (fun j => F (c a,j)) = l := by
    refine ae_of_ae_map (p := fun b => (K b).map (fun j => F (b,j)) = l) hc.aemeasurable (ac.ae_le ?_)
    filter_upwards [Kernel.ae_eq_of_compProd_eq e1] with b hb
    rw [← hL, hb, Kernel.const_apply]
  have m : Measurable fun y : A × J => (k y.1,F (c y.1,y.2)) :=
    (hk.comp measurable_fst).prodMk (hF.comp ((hc.comp measurable_fst).prodMk measurable_snd))
  ext s hs
  rw [Measure.map_apply m hs, Measure.compProd_apply (m hs), Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) hk]
  refine lintegral_congr_ae (e2.mono fun a ha => ?_)
  dsimp only
  rw [← ha, Measure.map_apply (mj _) (measurable_prodMk_left hs)]
  rfl

end CriticalFK.P1965
#print axioms CriticalFK.P1965.aem_of_comp
#print axioms CriticalFK.P1965.free_lift
