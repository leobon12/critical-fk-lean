import CriticalFK.P474Nondegenerate
import CriticalFK.P474RandomCuts

/-! Almost sure regularity of marked parents under arbitrary split mixtures. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

theorem ae_bind_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {K : X → Measure Y} (hK : Measurable K) {E : Set Y}
    (hE : MeasurableSet E) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, y ∈ E) :
    ∀ᵐ y ∂μ.bind K, y ∈ E := by
  rw [ae_iff]
  change μ.bind K Eᶜ = 0
  rw [Measure.bind_apply hE.compl hK.aemeasurable]
  apply (lintegral_eq_zero_iff ((Measure.measurable_coe hE.compl).comp hK)).2
  exact h.mono fun x hx => ae_iff.1 hx

theorem ae_bind_of_nullMeasurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {K : X → Measure Y} (hK : Measurable K) {E : Set Y}
    (hE : NullMeasurableSet E (μ.bind K)) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, y ∈ E) :
    ∀ᵐ y ∂μ.bind K, y ∈ E := by
  obtain ⟨T, hTE, hT, he⟩ := hE.exists_measurable_subset_ae_eq
  have he' := Measure.ae_ae_of_ae_bind hK.aemeasurable he
  have hET : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, y ∈ T := by
    filter_upwards [h, he'] with x hx hex
    filter_upwards [hx, hex] with y hy hey
    exact hey.mpr hy
  exact (ae_bind_of_measurable hK hT hET).mono fun _ hy => hTE hy

theorem cutMix_prob {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    IsProbabilityMeasure (S44.cutMix ρ) := by
  have := hρ.1
  constructor
  rw [S44.cutMix, Measure.bind_apply MeasurableSet.univ S44.measurable_cutLaw.aemeasurable]
  calc
    (∫⁻ z, S44.cutLaw z univ ∂ρ) = ∫⁻ _z, (1 : ℝ≥0∞) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hρ.2] with z hz
      have := cut_prob hz
      exact measure_univ
    _ = 1 := by simp

theorem measurableSet_marks : MeasurableSet {d : S05.MarkedD | P112.Marks d} :=
  (P91.measurableSet_circle.preimage measurable_fst.snd).inter
    ((P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)

theorem cutMix_marks {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    ∀ᵐ p ∂S44.cutMix ρ, P112.Marks p.1 := by
  apply ae_bind_of_measurable S44.measurable_cutLaw (measurable_fst measurableSet_marks)
  filter_upwards [hρ.2] with z hz
  have := marked_prob hz
  have := S44.critLaw_prob
  exact Measure.quasiMeasurePreserving_fst.ae (ae_marked hz)

theorem cutMix_gen (h : S44.P5_3) {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    ∀ᵐ p ∂S44.cutMix ρ, P106.Gen p.2 := by
  have := S44.critLaw_prob
  have hg := S44.critLaw_gen (critMap_exists_of h)
  let N := toMeasurable S44.critLaw {g | ¬ P106.Gen g}
  have hn : S44.critLaw N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hg
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have he : ∀ᵐ g ∂S44.critLaw, g ∈ Nᶜ := by
    rw [ae_iff]; simpa only [not_not, mem_compl_iff, ofPred_mem_eq] using hn
  have hp : ∀ᵐ p ∂S44.cutMix ρ, p.2 ∈ Nᶜ := by
    apply ae_bind_of_measurable S44.measurable_cutLaw (measurable_snd hm.compl)
    filter_upwards [hρ.2] with z hz
    have := marked_prob hz
    exact Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [hp] with p hp
  by_contra hb
  exact hp (subset_toMeasurable _ _ hb)

theorem finite_positive_lifetime (h : S44.P5_3) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂S44.cutLaw z, 0 < S05.duration 2 p.1 p.2 ∧ S05.duration 2 p.1 p.2 < ⊤ := by
  have hr : ∀ᵐ v ∂S07.cornerLaw z, 0 < v.1 ∧ v.1 < ⊤ :=
    ((P149.L5_1_of.2 z hz).2.1).mono fun _ hv => ⟨hv.1, hv.2.1⟩
  rw [← (cuttingLaw h hz).2.1.2.1] at hr
  exact ae_of_ae_map
    (S07.measurable_branchPath.comp_aemeasurable (cuttingLaw h hz).1.1) hr

end CriticalFK.P474
