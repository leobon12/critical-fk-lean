import CriticalFK.P1017Marginals
import CriticalFK.P220Conditional
import CriticalFK.P208Resampling
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P1069: measure theory of the exterior pair. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P1069
open S10 P801

/-- A pair resampled independently from `a x` is `x` itself with one resampled copy. -/
theorem pair_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → Y} (ha : Measurable a) (K : Kernel Y X) [IsMarkovKernel K]
    (h : μ.map (fun x => (a x, x)) = μ.map a ⊗ₘ K) :
    (μ.map a) ⊗ₘ (K ×ₖ K) = (μ ⊗ₘ (K.comap a ha)).map fun x => (a x.1, x.1, x.2) := by
  have : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have hf : Measurable fun x : X × X => (a x.1, x.1, x.2) :=
    (ha.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)
  have hg : Measurable fun x : X => (a x, x) := ha.prodMk measurable_id
  ext S hS
  have hS' : MeasurableSet {q : (Y × X) × X | (q.1.1, q.1.2, q.2) ∈ S} :=
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hS
  have hu : Measurable fun q : Y × X => K q.1 {x | (q.1, q.2, x) ∈ S} := by
    have := Kernel.measurable_kernel_prodMk_left (κ := K.comap (Prod.fst : Y × X → Y) measurable_fst) hS'
    exact this
  rw [Measure.map_apply hf hS, Measure.compProd_apply (hf hS), Measure.compProd_apply hS]
  have h1 : ∀ y, (K ×ₖ K) y (Prod.mk y ⁻¹' S) = ∫⁻ x, K y {x' | (y, x, x') ∈ S} ∂K y := fun y => by
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hS)]
    rfl
  simp only [h1]
  rw [← Measure.lintegral_compProd (f := fun q : Y × X => K q.1 {x | (q.1, q.2, x) ∈ S}) hu, ← h,
    lintegral_map hu hg]
  rfl

/-- A statement on the exterior pair, in the form of one resampling. -/
theorem ae_pair_of (U : Window) {R : AuxiliaryField → AuxiliaryField → Prop}
    (h : ∀ᵐ x ∂auxiliaryLaw ⊗ₘ ((exteriorKernel U).comap (localField U) (P203.measurable_localField U)), R x.1 x.2) :
    ∀ᵐ x ∂exteriorPairLaw U, R x.2.1 x.2.2 := by
  have := P206.auxiliary_standardBorel
  have := P208.localAuxiliary_standardBorel U
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have hm := P203.measurable_localField U
  have : Nonempty (AuxiliaryField × AuxiliaryField) := ⟨(Quot.mk _ 0, Quot.mk _ 0)⟩
  unfold exteriorPairLaw
  rw [pair_law hm (exteriorKernel U) hK.2]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite
    ((hm.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)) (p := fun x => R x.2.1 x.2.2) h

/-- One resampling may be done with an additional record. -/
theorem ae_record {S : Type} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] (U : Window)
    {Q : Measure (AuxiliaryField × S)} [IsProbabilityMeasure Q] (hQ : Q.map Prod.fst = auxiliaryLaw)
    {R : AuxiliaryField → AuxiliaryField → Prop}
    (h : ∀ᵐ x ∂Q ⊗ₘ ((exteriorKernel U).comap (fun y => localField U y.1)
      ((P203.measurable_localField U).comp measurable_fst)), R x.1.1 x.2) :
    ∀ᵐ x ∂auxiliaryLaw ⊗ₘ ((exteriorKernel U).comap (localField U) (P203.measurable_localField U)), R x.1 x.2 := by
  have := P206.auxiliary_standardBorel
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have hm := P203.measurable_localField U
  have : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  have hf : Measurable fun x : (AuxiliaryField × S) × AuxiliaryField => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have he : (Q ⊗ₘ ((exteriorKernel U).comap (fun y => localField U y.1) (hm.comp measurable_fst))).map
      (fun x => (x.1.1, x.2)) = auxiliaryLaw ⊗ₘ ((exteriorKernel U).comap (localField U) hm) := by
    ext T hT
    rw [Measure.map_apply hf hT, Measure.compProd_apply (hf hT), Measure.compProd_apply hT, ← hQ,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hT) measurable_fst]
    rfl
  rw [← he]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite hf (p := fun x => R x.1 x.2) h

/-- The exterior pair is exchangeable. -/
theorem ae_pair_swap (U : Window) {R : AuxiliaryField → AuxiliaryField → Prop}
    (h : ∀ᵐ x ∂exteriorPairLaw U, R x.2.1 x.2.2) : ∀ᵐ x ∂exteriorPairLaw U, R x.2.2 x.2.1 := by
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have hs : Measurable fun x : LocalAuxiliaryField U × AuxiliaryField × AuxiliaryField => (x.1, x.2.2, x.2.1) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have he : (exteriorPairLaw U).map (fun x => (x.1, x.2.2, x.2.1)) = exteriorPairLaw U := by
    unfold exteriorPairLaw
    have : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
      (Measure.isProbabilityMeasure_map_iff (P203.measurable_localField U).aemeasurable).2 inferInstance
    ext S hS
    rw [Measure.map_apply hs hS, Measure.compProd_apply (hs hS), Measure.compProd_apply hS]
    refine lintegral_congr fun y => ?_
    rw [Kernel.prod_apply]
    conv_rhs => rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_prodMk_left hS)]
    rfl
  rw [← he] at h
  exact ae_of_ae_map hs.aemeasurable h

/-- **The transfer.** If the marks have a local intensity and a mark is almost surely good for its own field, then it is
almost surely good for the resampled field. The property needs no measurability: a measurable part of it is found. -/
theorem transfer {W : Type} [MeasurableSpace W] (U : Window) (N : Kernel AuxiliaryField W) [IsSFiniteKernel N]
    (hN : ∀ J J', localField U J = localField U J' → N J = N J') {R : AuxiliaryField → W → Prop}
    (h : ∀ᵐ x ∂auxiliaryLaw ⊗ₘ N, R x.1 x.2) :
    ∃ M : Set (AuxiliaryField × W), MeasurableSet M ∧ (∀ x ∈ M, R x.1 x.2) ∧
      ∀ᵐ x ∂auxiliaryLaw ⊗ₘ N, ∀ᵐ J' ∂exteriorKernel U (localField U x.1), (J', x.2) ∈ M := by
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have hm := P203.measurable_localField U
  set T := toMeasurable (auxiliaryLaw ⊗ₘ N) {x | ¬ R x.1 x.2} with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : ∀ᵐ x ∂auxiliaryLaw ⊗ₘ N, x ∉ T := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hT, measure_toMeasurable]; exact h
  have hTR : ∀ x, x ∉ T → R x.1 x.2 := fun x hx => by
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  have h1 : ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ w ∂N J, (J, w) ∉ T := Measure.ae_ae_of_ae_compProd hT0
  have h2 : ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ J' ∂exteriorKernel U (localField U J), ∀ᵐ w ∂N J, (J', w) ∉ T := by
    have h3 := ae_of_ae_map hm.aemeasurable (P220.ae_exteriorKernel U _ h1)
    have h4 := ae_of_ae_map hm.aemeasurable (P208.exteriorKernel_fiber U)
    filter_upwards [h3, h4] with J h5 h6
    filter_upwards [h5, h6] with J' h7 h8
    rwa [hN J J' h8.symm]
  have hset : MeasurableSet {x : AuxiliaryField × W | ∀ᵐ J' ∂exteriorKernel U (localField U x.1), (J', x.2) ∉ T} := by
    have hS : MeasurableSet {q : (AuxiliaryField × W) × AuxiliaryField | (q.2, q.1.2) ∈ T} :=
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hTm
    have h9 := Kernel.measurable_kernel_prodMk_left
      (κ := (exteriorKernel U).comap (fun x : AuxiliaryField × W => localField U x.1) (hm.comp measurable_fst)) hS
    have h10 := h9 (measurableSet_singleton (0 : ℝ≥0∞))
    convert h10 using 1
    ext x
    show (∀ᵐ J' ∂exteriorKernel U (localField U x.1), (J', x.2) ∉ T) ↔
      exteriorKernel U (localField U x.1) {J' | (J', x.2) ∈ T} = 0
    exact measure_eq_zero_iff_ae_notMem.symm
  have h11 : ∀ᵐ x ∂auxiliaryLaw ⊗ₘ N, ∀ᵐ J' ∂exteriorKernel U (localField U x.1), (J', x.2) ∉ T := by
    refine (Measure.ae_compProd_iff hset).2 ?_
    filter_upwards [h2] with J hJ
    exact (Measure.ae_ae_comm (μ := exteriorKernel U (localField U J)) (ν := N J)
      (p := fun J' w => (J', w) ∉ T) hTm.compl).1 hJ
  exact ⟨Tᶜ, hTm.compl, hTR, h11⟩

#print axioms ae_pair_of
#print axioms ae_pair_swap
#print axioms transfer
end CriticalFK.P1069
