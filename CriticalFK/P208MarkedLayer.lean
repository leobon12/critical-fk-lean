import CriticalFK.P208CellUnions
import CriticalFK.P223Standard

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint
namespace CriticalFK.P208
open S10

/-- Reading a local state commutes with a counting kernel which reads only
that state. Both measures may be unnormalized. -/
theorem map_compProd_readout {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] {f : X → Y} (hf : Measurable f) [SFinite (μ.map f)]
    (κ : Kernel X Z) [IsSFiniteKernel κ] (θ : Kernel Y Z) [IsSFiniteKernel θ]
    (he : ∀ᵐ x ∂μ, κ x = θ (f x)) :
    (μ.compProd κ).map (fun x => (f x.1, x.2)) = (μ.map f).compProd θ := by
  have hm : Measurable fun x : X × Z => (f x.1, x.2) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  rfl

/-- Disintegrating a field/layer coupling and then making a field-dependent
count gives precisely the original counted coupling, with all marks retained. -/
theorem marked_layer_disintegration {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    (P.compProd (K.comap Prod.fst measurable_fst)).map
      (fun x => (x.1.2, (x.1.1, x.2))) =
      (P.map Prod.snd).compProd
        ((P202.fibre U P).compProd (K.comap Prod.snd measurable_snd)) := by
  have h := map_compProd_readout P measurable_swap
    (K.comap Prod.fst measurable_fst) (K.comap Prod.snd measurable_snd)
    (ae_of_all _ fun _ => rfl)
  rw [← Measure.compProd_assoc', P202.fibre_joint, ← h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The same identity directly on a field sample and its deterministic
canonical layer. It does not assert independence after observing the count. -/
theorem marked_graph_disintegration {U : Window}
    (μ : Measure (Fld U)) [IsFiniteMeasure μ] {F : Fld U → Layer} (hF : Measurable F)
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    (μ.compProd K).map (fun x => (F x.1, (x.1, x.2))) =
      ((μ.map (fun h => (h, F h))).map Prod.snd).compProd
        ((P202.fibre U (μ.map (fun h => (h, F h)))).compProd
          (K.comap Prod.snd measurable_snd)) := by
  have h := map_compProd_readout μ (measurable_id.prodMk hF) K
    (K.comap Prod.fst measurable_fst) (ae_of_all _ fun _ => rfl)
  simp only [id_eq] at h
  rw [← marked_layer_disintegration, ← h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The full cell/collar identity holds in almost every layer fibre, before
and after any sigma-finite counting observation is appended. -/
theorem counted_fibre_cell_product {U : Window}
    (hU : Bornology.IsBounded (points U)) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    ∀ᵐ x ∂(P.map Prod.snd).compProd
        ((P202.fibre U P).compProd (K.comap Prod.snd measurable_snd)),
      CellCountProduct U (P202.fibre U P x.1) x.1 := by
  have := P223.layer_standardBorel
  have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
  have h : ∀ᵐ A ∂P.map Prod.snd, CellCountProduct U (P202.fibre U P A) A :=
    P202.ae_map_of measurable_snd (fibre_cell_count_product hU hP)
  exact ae_compProd_fst_of_ae _ h

/-- The same common conull set supplies the joint laws for every union of
holes, after any field-dependent counting observation has been appended. -/
theorem counted_fibre_layer_count_law {U : Window}
    (hU : Bornology.IsBounded (points U)) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    ∀ᵐ x ∂(P.map Prod.snd).compProd
        ((P202.fibre U P).compProd (K.comap Prod.snd measurable_snd)),
      LayerCountLaw U (P202.fibre U P x.1) x.1 := by
  have := P223.layer_standardBorel
  have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
  have h : ∀ᵐ A ∂P.map Prod.snd, LayerCountLaw U (P202.fibre U P A) A :=
    P202.ae_map_of measurable_snd (fibre_layer_count_law hU hP)
  exact ae_compProd_fst_of_ae _ h

end CriticalFK.P208
