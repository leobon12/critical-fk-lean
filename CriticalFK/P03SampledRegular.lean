import CriticalFK.P46ChartMetrics
import CriticalFK.P03CodeRemoval
import CriticalFK.P03FreshCharts
import CriticalFK.P03SphereExtension

/-! The regular metric and finite-point detours simultaneously in every
ordered triple of the finitely many sampled marks. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03
open ST2 S02

def sampledRegularChart {n : ℕ} (p : Fin n → Sphere)
    (t : Fin 3 → Fin (3 + n)) : S01.sampledPlaneWindow → Sphere :=
  fun z => sampledChart p t (pt z)

theorem sampledRegularChart_openEmbedding {n : ℕ} (p : Fin n → Sphere)
    (t : Fin 3 → Fin (3 + n)) : IsOpenEmbedding (sampledRegularChart p t) :=
  (sampledChart p t).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp S01.sampledPlaneWindow.isOpen.isOpenEmbedding_subtypeVal)

theorem sampledRegularChart_range {n : ℕ} (p : Fin n → Sphere)
    (t : Fin 3 → Fin (3 + n)) :
    range (sampledRegularChart p t) = sampledChart p t '' punctured := by
  rw [← regular_pt_range, ← range_comp]
  rfl

theorem tracked_complement_subset_chart {n : ℕ} (p : Fin n → Sphere)
    (hp : Function.Injective (trackedPoint p))
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    (range (trackedPoint p))ᶜ ⊆ range (sampledRegularChart p t) := by
  rw [sampledRegularChart_range]
  change (range (trackedPoint p))ᶜ ⊆
    normalizingMap (fun i => trackedPoint p (t i)) '' punctured
  rw [normalizingMap_image_punctured (p := fun i => trackedPoint p (t i)) (hp.comp ht)]
  rintro x hx ⟨i, hi⟩
  exact hx ⟨t i, hi⟩

structure SampledRegularData (ξ : Ioi (0 : ℝ)) (D : DGMetric) {n : ℕ}
    (sp : State × (Fin n → Sphere)) : Prop where
  metric : ∀ t : Fin 3 → Fin (3 + n), Function.Injective t →
    P02.IsLocalLengthMetric (localMetric ξ D S01.sampledPlaneWindow (P46.sampledField t sp))
  loops : ∀ t : Fin 3 → Fin (3 + n), Function.Injective t →
    CodeShortLoops (localMetric ξ D S01.sampledPlaneWindow (P46.sampledField t sp))
  internal : ∀ t : Fin 3 → Fin (3 + n), Function.Injective t →
    ∀ V : Window, ∀ hV : V ≤ S01.sampledPlaneWindow, ∀ x y : V,
      localMetric ξ D V (restrictField V (localField 2
        (recoordinate 2 sp.1.1 (sampledChart sp.2 t)))) (x, y) =
      P02.internalDistance (localMetric ξ D S01.sampledPlaneWindow (P46.sampledField t sp))
        {z | z.1 ∈ points V} (includeWindow hV x) (includeWindow hV y)

theorem ae_sampledRegularData (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, SampledRegularData ξ D sp := by
  have hl := code_loops_locallyAC ξ D hD (localMetric ξ D) (h10.2 ξ D hD).1
    (Pcrit : Measure State) S01.sampledPlaneWindow _ (P46.sampledPlane_locallyAC h10 h9)
  filter_upwards [P46.all_sampled_internalization h6 h9 h10 ξ D hD n,
    P46.all_sampledState_ae h6 h9 n hl] with sp hm hloop
  exact ⟨fun t ht => (hm t ht).1, hloop, fun t ht => (hm t ht).2⟩

def SampledCovarianceAt (ξ : Ioi (0 : ℝ)) (D : DGMetric) {n : ℕ}
    (sp : State × (Fin n → Sphere)) : Prop :=
  ∀ a b : Fin 3 → Fin (3 + n), Function.Injective a → Function.Injective b →
    ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
    IsCompact (closure (U : Set ℂ)) → IsCompact (closure (V : Set ℂ)) →
    (sampledChart sp.2 a ∘ pt) '' closure (U : Set ℂ) ⊆
      (range (trackedPoint sp.2))ᶜ →
    (sampledChart sp.2 b ∘ pt) '' closure (V : Set ℂ) ⊆
      (range (trackedPoint sp.2))ᶜ →
    (∀ z ∈ (V : Set ℂ), sampledChart sp.2 a (pt (ψ z)) = sampledChart sp.2 b (pt z)) →
    ∀ (x y : V) (hx : ψ x ∈ (U : Set ℂ)) (hy : ψ y ∈ (U : Set ℂ)),
      localMetric ξ D V (restrictField V (localField 2
        (recoordinate 2 sp.1.1 (sampledChart sp.2 b)))) (x, y) =
      localMetric ξ D U (restrictField U (localField 2
        (recoordinate 2 sp.1.1 (sampledChart sp.2 a)))) (⟨ψ x, hx⟩, ⟨ψ y, hy⟩)

end CriticalFK.P03
