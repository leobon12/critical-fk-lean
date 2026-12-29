import CriticalFK.P522Selection
import LQGMetric.Prob.PolishContinuousMap

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P522

def ProtectedArc {O : Window} (v : S18.Witness O) (d : P02.Distance O)
    (γ : C(ℝ,O)) : Prop :=
  S18.ArcGeodesic d v.W v.p₀ v.p₁ (v.length d).toReal γ ∧ range γ ⊆ v.K

/-- A Borel version on a common full-measure set of samples, for every path.
This is a graph coding property, without existence or uniqueness. -/
def BorelArcGraph {Ω : Type} [MeasurableSpace Ω] {O : Window}
    (μ : Measure Ω) (d : Ω → P02.Distance O) (v : S18.Witness O) : Prop :=
  letI : MeasurableSpace C(ℝ,O) := borel _
  ∃ G : Set (Ω × C(ℝ,O)), MeasurableSet G ∧
    ∀ᵐ ω ∂μ, ∀ γ, (ω,γ) ∈ G ↔ ProtectedArc v (d ω) γ

/-- Selection is done on the original law. The event itself need not be Borel. -/
theorem select_geodesics {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {O : Window} (μ : Measure Ω) (d : Ω → P02.Distance O) (v : S18.Witness O)
    (E : Set Ω) (hg : BorelArcGraph μ d v)
    (hu : ∀ᵐ ω ∂μ, ∀ γ γ' : C(ℝ,O),
      S18.ArcGeodesic (d ω) v.W v.p₀ v.p₁ (v.length (d ω)).toReal γ →
      S18.ArcGeodesic (d ω) v.W v.p₀ v.p₁ (v.length (d ω)).toReal γ' → γ = γ')
    (he : ∀ᵐ ω ∂μ, ω ∈ E → ∃ γ, ProtectedArc v (d ω) γ) :
    ∃ f : Ω → C(ℝ,O), Measurable[‹MeasurableSpace Ω›,borel C(ℝ,O)] f ∧
      ∀ᵐ ω ∂μ, ω ∈ E → ProtectedArc v (d ω) (f ω) := by
  letI : MeasurableSpace C(ℝ,O) := borel _
  haveI : PolishSpace O := O.2.polishSpace
  haveI : PolishSpace C(ℝ,O) := LQGMetric.polishSpace_continuousMap _ _
  haveI : Nonempty C(ℝ,O) := ⟨ContinuousMap.const _ v.p₀⟩
  obtain ⟨G, hG, hversion⟩ := hg
  have hsingle : ∀ᵐ ω ∂μ, ∀ γ γ', (ω,γ) ∈ G → (ω,γ') ∈ G → γ = γ' := by
    filter_upwards [hversion, hu] with ω hv hω
    exact fun γ γ' hγ hγ' => hω γ γ' ((hv γ).1 hγ).1 ((hv γ').1 hγ').1
  obtain ⟨f, hf, hselect⟩ := select_partial_ae μ G hG hsingle
  refine ⟨f, hf, ?_⟩
  filter_upwards [hversion, hselect, he] with ω hv hs hω
  intro hE
  obtain ⟨γ, hγ⟩ := hω hE
  rw [hs γ ((hv γ).2 hγ)]
  exact hγ

end CriticalFK.P522
