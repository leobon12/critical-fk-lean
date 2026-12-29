import CriticalFK.P471Plan
import CriticalFK.P474SampleLengths

/-! Measure lemmas and measurability of the length path under mixtures of splits. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P753
open S05 S44 P471

/-- The length path of a sample. -/
abbrev pathOf (p : S07.CutSample) : S07.CornerPath := S07.branchPath (S07.cutReadout 2 p)

/-- Events whose (outer) measure tends to zero do not hold eventually. -/
theorem ae_frequently_notMem {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : ℕ → Set X}
    (h : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, x ∉ A n := by
  have hN : ∀ N : ℕ, ∀ᵐ x ∂μ, ∃ n, N ≤ n ∧ x ∉ A n := by
    intro N
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto h ?_) zero_le
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measure_mono fun x hx => ?_
    by_contra hx'
    exact hx ⟨n, hn, hx'⟩
  filter_upwards [ae_all_iff.2 hN] with x hx
  exact frequently_atTop.2 hx

/-- An almost sure property of a composition, for a null measurable set of values. -/
theorem ae_map_of_nullMeasurable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {f : X → Y} (hf : Measurable f) {g : Y → Z}
    (hg : AEMeasurable g (μ.map f)) {G : Set Z} (hG : NullMeasurableSet G ((μ.map f).map g))
    (h : ∀ᵐ x ∂μ, g (f x) ∈ G) : ∀ᵐ y ∂μ.map f, g y ∈ G := by
  have hh : (μ.map f).map g = μ.map (g ∘ f) :=
    AEMeasurable.map_map_of_aemeasurable hg hf.aemeasurable
  have hgf : AEMeasurable (g ∘ f) μ := hg.comp_measurable hf
  apply ae_of_ae_map hg (p := fun z => z ∈ G)
  rw [hh] at hG ⊢
  rw [ae_iff]
  change (μ.map (g ∘ f)) Gᶜ = 0
  rw [Measure.map_apply₀ hgf hG.compl]
  exact ae_iff.1 h

/-- The length path is measurable under every mixture of splits. -/
theorem cutMix_path_aemeasurable (hcrit : CritMap_exists) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    AEMeasurable pathOf (cutMix ρ) := by
  have := P474.cutMix_prob hρ
  have := critLaw_prob
  have hgen : ∀ᵐ p ∂cutMix ρ, P106.Gen p.2 := by
    have := markedMix_probability hρ
    rw [cutMix_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (critLaw_gen hcrit)
  have h := (P474.cutMix_marks hρ).and hgen
  exact (P474.duration_aemeasurable_of_ae _ 2 Prod.fst Prod.snd measurable_fst measurable_snd h).prodMk
    (P474.lengthReadout_aemeasurable_of_ae _ 2 Prod.fst Prod.snd measurable_fst measurable_snd h)

end CriticalFK.P753
