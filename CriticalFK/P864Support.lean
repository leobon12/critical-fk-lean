import CriticalFK.P864Outline

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P864
open I01

/-- An almost-everywhere predicate can be imposed on a measurable support
without assuming that the predicate itself is measurable. -/
theorem support_subset_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (hpos : S12.positiveChartSupport μ E)
    {Q : α → Prop} (hQ : ∀ᵐ x ∂μ, Q x) :
    ∃ F : Set α, MeasurableSet F ∧ S12.positiveChartSupport μ F ∧
      F ⊆ E ∧ ∀ x ∈ F, Q x := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  refine ⟨E \ N, hE.diff hNm, ?_, sdiff_subset, ?_⟩
  · simpa only [S12.positiveChartSupport, measure_sdiff_null hN0] using hpos
  · intro x hx
    by_contra hn
    exact hx.2 (hN hn)

/-- Constancy of the three independent parts gives a realized code.
The code is taken from an actual eventual index, so no synthetic code
needs to be shown realizable. -/
theorem stable_code {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    (h : ℕ) (m : MosaicMarks) (ha : eventuallyAdmissible p ω h m)
    (hk : ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = k)
    (hg : ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g)
    (ht : ∀ g, ∃ t, ∀ᶠ j in atTop,
      boundaryType (finiteChartCode (p.finite j ω) (p.scale j) h m g) = t) :
    ∃ c, ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧
      retainedChartCode p b j ω h m = c := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨g, hg⟩ := hg
  obtain ⟨t, ht⟩ := ht g
  have H := hk.and (hg.and ht)
  obtain ⟨j₀, hk₀, hg₀, ht₀⟩ := H.exists
  let c := retainedChartCode p b j₀ ω h m
  have hc : ∀ᶠ j in atTop, retainedChartCode p b j ω h m = c := by
    filter_upwards [H] with j hj
    apply chart_ext
    · change SlotChartKey.mk h (chartMarkKeys (p.finite j ω) h) =
        SlotChartKey.mk h (chartMarkKeys (p.finite j₀ ω) h)
      rw [hj.1, hk₀]
    · exact hj.2.1.trans hg₀.symm
    · change boundaryType (finiteChartCode _ _ _ _ (retentionGroups p b j ω h m)) =
        boundaryType (finiteChartCode _ _ _ _ (retentionGroups p b j₀ ω h m))
      rw [hj.2.1, hg₀, hj.2.2, ht₀]
  refine ⟨c, ?_⟩
  filter_upwards [ha, hc] with j haj hcj
  refine ⟨?_, hcj⟩
  rw [← hcj]
  exact ⟨haj, rfl⟩

theorem supported_of_grouped {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    (hk : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, eventuallyAdmissible p ω h m →
      ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = k)
    (ht : ∀ h g, ∀ᵐ m ∂mosaicMarkLaw, eventuallyAdmissible p ω h m →
      ∃ t, ∀ᶠ j in atTop,
        boundaryType (finiteChartCode (p.finite j ω) (p.scale j) h m g) = t)
    (H : GroupedSupport p b ω) : P550.SupportedCharts p b ω (fun _ => True) := by
  obtain ⟨h, E, hE, hpos, HE⟩ := H
  obtain ⟨F, hF, hFp, hFE, HF⟩ := support_subset_ae mosaicMarkLaw hE hpos
    ((hk h).and (ae_all_iff.mpr (ht h)))
  refine ⟨h, F, hF, hFp, fun m hm => ?_⟩
  obtain ⟨ha, hl, hlc, hf, hg⟩ := HE m (hFE hm)
  obtain ⟨c, hc⟩ := stable_code p b ω h m ha ((HF m hm).1 ha) hg
    (fun g => (HF m hm).2 g ha)
  refine ⟨c, trivial, hl, hlc, ?_⟩
  filter_upwards [hf, hc] with j hj hcj
  exact ⟨hj.1, hj.2, hcj⟩

theorem Gap1_of_parts (hk : KeysStable) (ht : BoundariesStable)
    (hg : GroupsLocalized) : P550.Gap1 := by
  intro hfan Ω _ p hp hm B b hb
  have HK := ae_all_iff.mpr (hk hfan Ω p hp hm)
  have HT := ae_all_iff.mpr (fun h => ae_all_iff.mpr (ht hfan Ω p hp hm h))
  filter_upwards [HK, HT, hg hfan Ω p hp hm B b hb] with ω hK hT hG
  exact fun hc H => supported_of_grouped p b ω hK hT (hG hc H)

theorem grouped_of_ownership {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω)
    (hg : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, eventuallyAdmissible p ω h m →
      ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g)
    (H : P550.RetentionSupport p b ω) : GroupedSupport p b ω := by
  obtain ⟨h, E, hE, hpos, HE⟩ := H
  obtain ⟨F, hF, hFp, hFE, HF⟩ := support_subset_ae mosaicMarkLaw hE hpos (hg h)
  refine ⟨h, F, hF, hFp, fun m hm => ?_⟩
  obtain ⟨ha, hl, hlc, hf⟩ := HE m (hFE hm)
  exact ⟨ha, hl, hlc, hf, HF m hm ha⟩

theorem localized_of_ownership (hg : OwnershipStable) : GroupsLocalized := by
  intro _ Ω _ p hp hm B b hb
  filter_upwards [hg Ω p hp hm B b hb] with ω hG hc H
  exact grouped_of_ownership p b ω (hG hc) H

theorem clean_of_regular {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (h : RegularBuffers p b) :
    ∀ᵐ ω ∂p.law, CleanAt p b ω := ae_all_iff.mpr h

theorem regular_of_gap1 (h : P550.Gap1) : RegularGap1 := by
  intro hfan Ω _ p hp hm B b hb hr
  filter_upwards [h hfan Ω p hp hm B b hb, clean_of_regular p b hr] with ω h1 h2
  exact h1 h2

#print axioms Gap1_of_parts
#print axioms regular_of_gap1
end CriticalFK.P864
