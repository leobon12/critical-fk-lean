import CriticalFK.P106Null
import CriticalFK.S05Defs
import MoT.FullVB

/-! Universal measurability of the actual cadlag test for jointly Borel paths. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

def cadPair (f : ℝ≥0 → ℝ × ℝ) : S05.LengthPath :=
  ⟨fun t => ((MoT.Full.cad (fun s => (f s).1)).val t,
      (MoT.Full.cad (fun s => (f s).2)).val t),
    (MoT.Full.cad (fun s => (f s).1)).property.continuous_comp₂
      (MoT.Full.cad (fun s => (f s).2)).property continuous_id⟩

theorem cadPair_eq {f : ℝ≥0 → ℝ × ℝ} (hf : IsCadlag f) :
    (cadPair f).val = f := by
  have h1 : IsCadlag fun t => (f t).1 := hf.continuous_comp continuous_fst
  have h2 : IsCadlag fun t => (f t).2 := hf.continuous_comp continuous_snd
  change (fun t => ((MoT.Full.cad (fun s => (f s).1)).val t,
      (MoT.Full.cad (fun s => (f s).2)).val t)) = f
  rw [MoT.Full.cad_eq h1, MoT.Full.cad_eq h2]
  simp only [MoT.Lev.toD, dite_eq_left h1, dite_eq_left h2, Prod.mk.eta]

theorem measurable_cadPair : Measurable cadPair := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun t => ?_)
  exact (((measurable_pi_apply t).comp measurable_subtype_coe).comp
      (MoT.Full.measurable_cad.comp (measurable_pi_iff.2 fun s =>
        (measurable_pi_apply s).fst))).prodMk
    (((measurable_pi_apply t).comp measurable_subtype_coe).comp
      (MoT.Full.measurable_cad.comp (measurable_pi_iff.2 fun s =>
        (measurable_pi_apply s).snd)))

theorem cadlag_iff_cadPair (f : ℝ≥0 → ℝ × ℝ) :
    IsCadlag f ↔ ∀ t, f t = (cadPair f).val t := by
  constructor
  · intro h t; rw [cadPair_eq h]
  · intro h
    have he : f = (cadPair f).val := funext h
    rw [he]
    exact (cadPair f).property

theorem nullMeasurableSet_cadlag {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {F : X → ℝ≥0 → ℝ × ℝ}
    (hF : Measurable (Function.uncurry F)) :
    NullMeasurableSet {x | IsCadlag (F x)} μ := by
  have hm : Measurable F := measurable_pi_iff.2 fun t =>
    hF.comp (measurable_id.prodMk measurable_const)
  have hc : Measurable fun p : X × ℝ≥0 => (cadPair (F p.1)).val p.2 :=
    MoT.Lev.measurable_cadEval.comp
      ((measurable_cadPair.comp (hm.comp measurable_fst)).prodMk measurable_snd)
  have H := P106.null_forall μ (E := fun x t => F x t = (cadPair (F x)).val t)
    (measurableSet_eq_fun hF hc)
  simpa only [← cadlag_iff_cadPair] using H

def cadOrZero (f : ℝ≥0 → ℝ × ℝ) : S05.LengthPath :=
  if h : IsCadlag f then ⟨f, h⟩ else S05.constantLengths 0

theorem aemeasurable_cadOrZero {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {F : X → ℝ≥0 → ℝ × ℝ}
    (hF : Measurable (Function.uncurry F)) :
    AEMeasurable (fun x => cadOrZero (F x)) μ := by
  have hm : Measurable F := measurable_pi_iff.2 fun t =>
    hF.comp (measurable_id.prodMk measurable_const)
  have he : (fun x => cadOrZero (F x)) =
      fun x => if IsCadlag (F x) then cadPair (F x) else S05.constantLengths 0 := by
    funext x
    by_cases h : IsCadlag (F x)
    · simp only [cadOrZero, dite_eq_left h, ite_eq_left h]
      exact Subtype.ext (cadPair_eq h).symm
    · simp only [cadOrZero, dite_eq_right h, ite_eq_right h]
  rw [he]
  obtain ⟨T, _, hT, hTE⟩ := (nullMeasurableSet_cadlag μ hF).exists_measurable_subset_ae_eq
  apply (Measurable.ite hT (measurable_cadPair.comp hm) measurable_const).aemeasurable.congr
  filter_upwards [hTE] with x hx
  change (if x ∈ T then cadPair (F x) else S05.constantLengths 0) = _
  rw [hx]

end CriticalFK.P474
