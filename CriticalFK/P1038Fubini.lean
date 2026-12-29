import Mathlib.MeasureTheory.Constructions.Pi

/-! Integrating a conditional product law over an independent parameter. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1038

variable {X Y G H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace G] [MeasurableSpace H]

/-- If for almost every parameter `x` the restricted fiber law of `(g, F)` is a
product with the fixed noise `κ`, the same holds with the parameter retained. -/
theorem integrate_fibers (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (κ : Measure H) [SFinite κ] {g : X × Y → G} (hg : Measurable g)
    {F : X × Y → H} {B : Set (X × G)} (hB : MeasurableSet B)
    (hF : AEMeasurable (fun w => ((w.1, g w), F w))
      ((μ.prod ν).restrict ((fun w => (w.1, g w)) ⁻¹' B)))
    (h : ∀ᵐ x ∂μ, let ρ := ν.restrict ((fun y => g (x, y)) ⁻¹' (Prod.mk x ⁻¹' B))
      AEMeasurable (fun y => (g (x, y), F (x, y))) ρ ∧
      ρ.map (fun y => (g (x, y), F (x, y))) = (ρ.map (fun y => g (x, y))).prod κ) :
    ((μ.prod ν).restrict ((fun w => (w.1, g w)) ⁻¹' B)).map
        (fun w => ((w.1, g w), F w)) =
      (((μ.prod ν).restrict ((fun w => (w.1, g w)) ⁻¹' B)).map
        (fun w => (w.1, g w))).prod κ := by
  have hs : Measurable fun w : X × Y => (w.1, g w) := measurable_fst.prodMk hg
  have hP := hs hB
  ext s hS
  have hφ : Measurable fun p : X × G => κ (Prod.mk p ⁻¹' s) :=
    measurable_measure_prodMk_left hS
  have hΦ := hF.measurable_mk
  have hae := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hP).1 hF.ae_eq_mk)
  rw [Measure.map_congr hF.ae_eq_mk, Measure.map_apply hΦ hS,
    Measure.restrict_apply (hΦ hS), Measure.prod_apply ((hΦ hS).inter hP),
    Measure.prod_apply hS, lintegral_map hφ hs, ← lintegral_indicator hP,
    lintegral_prod _ (show Measurable (((fun w : X × Y => (w.1, g w)) ⁻¹' B).indicator
      fun w => κ (Prod.mk (w.1, g w) ⁻¹' s)) from (hφ.comp hs).indicator hP).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [h, hae] with x hx hxe
  obtain ⟨hm, hl⟩ := hx
  have hgx : Measurable fun y => g (x, y) := hg.comp measurable_prodMk_left
  have hBx : MeasurableSet ((fun y => g (x, y)) ⁻¹' (Prod.mk x ⁻¹' B)) :=
    hgx (measurable_prodMk_left hB)
  have hj : Measurable fun q : G × H => ((x, q.1), q.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hΦx := hΦ.comp (measurable_prodMk_left (x := x))
  have hl' := congrArg (fun m => m ((fun q : G × H => ((x, q.1), q.2)) ⁻¹' s)) hl
  rw [← Measure.map_apply hj hS,
    AEMeasurable.map_map_of_aemeasurable hj.aemeasurable hm,
    Measure.map_congr (f := (fun q : G × H => ((x, q.1), q.2)) ∘
        fun y => (g (x, y), F (x, y))) (g := hF.mk _ ∘ Prod.mk x)
      ((ae_restrict_iff' hBx).2 (hxe.mono fun y hy hyB => hy hyB)),
    Measure.map_apply hΦx hS, Measure.restrict_apply (hΦx hS),
    Measure.prod_apply (hj hS),
    lintegral_map (measurable_measure_prodMk_left (hj hS)) hgx,
    ← lintegral_indicator hBx] at hl'
  exact hl'

/-- Reindexing a finite product of one law. -/
theorem pi_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (κ : Measure H) [SigmaFinite κ] :
    (Measure.pi fun _ : ι' => κ).map (fun f i => f (e i)) = Measure.pi fun _ : ι => κ := by
  have h := Measure.pi_map_piCongrLeft e.symm (β := fun _ => H) (fun _ => κ)
  convert h using 2
  funext f i
  have := Equiv.piCongrLeft_apply_apply (fun _ : ι => H) e.symm f (e i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

end CriticalFK.P1038
