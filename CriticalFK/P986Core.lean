import CriticalFK.P609Plan

/-! The deterministic and measurable events used for P609's random-chart lemma. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P986
open CriticalFK.P25 CriticalFK.P609
open ST3 (mapCollection)

/-- The conclusion for one chart and one field in the half-plane. -/
def ChartGood (f : SphereMap) (c : ℝ) (u : HField) : Prop :=
  ∀ (W : Window) (K : Fld W), points W = P460.dsk '' V f →
    pullAdd hWin (fun z => P460.dsk (localCoord f z)) (fun _ => 0) K = shift u c →
    S49.LoopsBy f (closure half) (closure (f '' half))
      (mapCollection TT' (P38.nestingCollectionReader W c K)) (L u)

/-- The event with the variable-domain field represented in the fixed disk. -/
def AmbientGood (f : SphereMap) (c : ℝ) (E : Fld dWin) (u : HField) : Prop :=
  ∀ W : Window, points W = P460.dsk '' V f →
    pullAdd hWin (fun z => P460.dsk (localCoord f z)) (fun _ => 0)
      (restrictField W E) = shift u c →
    S49.LoopsBy f (closure half) (closure (f '' half))
      (mapCollection TT' (P38.nestingCollectionReader W c (restrictField W E))) (L u)

theorem ChartGood.ambient {f : SphereMap} {c : ℝ} {u : HField}
    (h : ChartGood f c u) (E : Fld dWin) : AmbientGood f c E u :=
  fun W hW hK => h W (restrictField W E) hW hK

/-- Fubini also applies to an event measurable in the completed product measure. -/
theorem ae_prod_of_nullMeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ s) : ∀ᵐ q ∂μ.prod ν, q ∈ s := by
  obtain ⟨t, htm, hst⟩ := hs
  have ht : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ t := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod hst] with x hx he
    filter_upwards [hx, he] with y hy hey
    exact hey ▸ hy
  filter_upwards [hst, (Measure.ae_prod_mem_iff_ae_ae_mem htm).2 ht] with q he hq
  exact he ▸ hq

end CriticalFK.P986
