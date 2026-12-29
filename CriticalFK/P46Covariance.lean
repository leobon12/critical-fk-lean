import CriticalFK.P46AtlasComparison
import CriticalFK.P46TranslatedAtlas
import CriticalFK.P46PatchCover
import LQGMetric.Prob.PolishContinuousMap

/-! C2.15(b): simultaneous covariance in every chart selected from finitely many area marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 S02 ST2 P02

/-- The compactness restriction of the skeleton is unnecessary after simultaneous pasting. -/
def SampleCovariance (M : MetricRule) (n : ℕ) (sp : State × (Fin n → Sphere)) : Prop :=
  ∀ a b : Fin 3 → Fin (3 + n), Function.Injective a → Function.Injective b →
    ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
    (sampledChart sp.2 a ∘ pt) '' closure (points U) ⊆ (range (trackedPoint sp.2))ᶜ →
    (sampledChart sp.2 b ∘ pt) '' closure (points V) ⊆ (range (trackedPoint sp.2))ᶜ →
    (∀ z ∈ points V, sampledChart sp.2 a (pt (ψ z)) = sampledChart sp.2 b (pt z)) →
    ∀ (x y : V) (hx : ψ x ∈ points U) (hy : ψ y ∈ points U),
      metricRead M (recoordinate 2 sp.1.1 (sampledChart sp.2 b)) V (x, y) =
        metricRead M (recoordinate 2 sp.1.1 (sampledChart sp.2 a)) U
          (⟨ψ x, hx⟩, ⟨ψ y, hy⟩)

theorem normalized_translated_covariance {n : ℕ} (M : MetricRule)
    (xp : (ShapeSample × ℝ) × (Fin (3 + n) → ℂ))
    (hpraw : Function.Injective (untranslateSamples xp).2)
    (hp : Function.Injective xp.2) (hp0 : ∀ i, xp.2 i ≠ 0)
    (hatlas : ∀ t : Fin 3 → Fin (3 + n), Function.Injective t →
      InternalAtlas M (translatedMarkedField t xp) sampledPlaneWindow)
    (hdom : ∀ a b : Fin 3 → Fin (3 + n), Function.Injective a → Function.Injective b →
      DiskDominates M (translatedMarkedField a xp) (translatedMarkedField b xp) a b xp.2) :
    SampleCovariance M n (normalizeTranslated n xp) := by
  let sp := normalizeTranslated n xp
  let G := finiteChart (Fin.castAdd n) xp.2
  have htrack (i : Fin (3 + n)) : G (trackedPoint sp.2 i) = pt (xp.2 i) :=
    normalizeTranslated_tracked xp hpraw i
  have hchart (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) (z : Sphere) :
      G (sampledChart sp.2 t z) = finiteChart t xp.2 z :=
    congrArg (fun f : Sphere ≃ₜ Sphere => f z) (normalizeTranslated_chart xp hpraw t ht)
  have htracked : Function.Injective (trackedPoint sp.2) := by
    intro i j he
    apply hp
    apply OnePoint.coe_injective
    change pt (xp.2 i) = pt (xp.2 j)
    rw [← htrack i, ← htrack j, he]
  intro a b ha hb U V ψ hψ hU hV he x y hx hy
  have hUO := sampledChart_window sp.2 htracked a ha U hU
  have hVO := sampledChart_window sp.2 htracked b hb V hV
  have hf (z : ℂ) (hz : z ∈ points V) :
      finiteChart a xp.2 (pt (ψ z)) = finiteChart b xp.2 (pt z) := by
    rw [← hchart a ha, ← hchart b hb, he z hz]
  have hm (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) (W : Window)
      (hW : (sampledChart sp.2 t ∘ pt) '' closure (points W) ⊆ (range (trackedPoint sp.2))ᶜ)
      (z : ℂ) (hz : z ∈ points W) (i : Fin (3 + n)) :
      finiteChart t xp.2 (pt z) ≠ pt (xp.2 i) := by
    intro hh
    apply hW ⟨z, subset_closure hz, rfl⟩
    refine ⟨i, ?_⟩
    apply G.injective
    change G (trackedPoint sp.2 i) = G (sampledChart sp.2 t (pt z))
    rw [htrack, hchart t ht, hh]
  change metricRead M (recoordinate 2 sp.1.1 (sampledChart sp.2 b)) V (x, y) =
    metricRead M (recoordinate 2 sp.1.1 (sampledChart sp.2 a)) U (⟨ψ x, hx⟩, ⟨ψ y, hy⟩)
  rw [normalizeTranslated_field xp hpraw b hb, normalizeTranslated_field xp hpraw a ha]
  exact atlas_chart_eq (hatlas a ha) (hatlas b hb) hUO hVO a b xp.2 hp hp0 ψ hψ hf
    (hm a ha U hU) (hm b hb V hV) (hdom a b ha hb) (hdom b a hb ha) x y

theorem sampled_covariance_ae (h6 : S01.P2_6) (h9 : S01.P2_9)
    (h28 : S01.L2_8) (h10 : S02.L2_10) (h14 : S02.P2_14)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, SampleCovariance (localMetric ξ D) n sp := by
  let q := gaussianPDFReal 0 1
  have hq : SmoothTranslationDensity q := gaussian_translation_density
  have ht : ∀ᵐ xp ∂translatedFiniteLaw q (3 + n),
      SampleCovariance (localMetric ξ D) n (normalizeTranslated n xp) := by
    filter_upwards [translated_samples_good h6 h9 hq n,
      translated_atlases h6 h9 h10 ξ D hD hq n,
      all_disk_domination h6 h28 ξ D (localMetric ξ D) (h10.2 ξ D hD).1 (h14 ξ D hD)
        q hq (3 + n) (by omega)] with xp hp ha hd
    apply normalized_translated_covariance _ xp hp.1 hp.2.1 hp.2.2 ha
    exact fun a b ha hb r s hg => hd a b ha hb r s hg
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : PolishSpace MoT.HalfPath := LQGMetric.polishSpace_continuousMap _ _
  letI : StandardBorelSpace State := by
    have : PolishSpace HMinusOne := P11.hMinusOne_polish
    let : MetricSpace SphereProbability := TopologicalSpace.metrizableSpaceMetric _
    have : PolishSpace SphereProbability := by infer_instance
    have : PolishSpace State := inferInstanceAs (PolishSpace (HMinusOne × SphereProbability))
    infer_instance
  letI : IsProbabilityMeasure (translatedFiniteLaw q (3 + n)) :=
    translatedFiniteLaw_probability h6 hq (3 + n)
  rw [← normalizeTranslated_law h6 hq n]
  exact Lib.AeFactor.ae_map_of_ae (measurable_normalizeTranslated n) ht

/-- The only assumptions are named earlier skeleton statements. -/
theorem C2_15_sample_covariance_of (h6 : S01.P2_6) (h9 : S01.P2_9)
    (h28 : S01.L2_8) (h10 : S02.L2_10) (h14 : S02.P2_14) :
    S02.C2_15_sample_covariance := by
  intro ξ D hD n
  filter_upwards [sampled_covariance_ae h6 h9 h28 h10 h14 ξ D hD n] with sp hsp
  intro a b ha hb U V ψ hψ _ _ hU hV he x y hx hy
  exact hsp a b ha hb U V ψ hψ hU hV he x y hx hy

end CriticalFK.P46
