import CriticalFK.S01StatementsLocalLaws
import MoT.S08KB
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem measurableSet_null_sections {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] {U : Window} {M : Ω → Measure ℂ}
    (hM : Measurable M) (hlocal : ∀ ω, LocalMeasure U (M ω))
    {A : X → Set ℂ} (hA : MeasurableSet {p : X × ℂ | p.2 ∈ A p.1}) :
    MeasurableSet {p : X × Ω | M p.2 (A p.1) = 0} := by
  obtain ⟨K, hK, hKU⟩ := MoT.S08K.exists_exhaust U
  have he : {p : X × Ω | M p.2 (A p.1) = 0} =
      ⋂ n, {p : X × Ω | (M p.2).restrict (K n) (A p.1) = 0} := by
    ext p
    have hs : MeasurableSet (A p.1) := measurable_prodMk_left hA
    simp only [mem_iInter, mem_setOf_eq, Measure.restrict_apply hs]
    constructor
    · intro h n
      exact measure_mono_null inter_subset_left h
    · intro h
      apply measure_mono_null (t := (points U)ᶜ ∪ ⋃ n, A p.1 ∩ K n)
        (fun z hz => ?_) (measure_union_null (hlocal p.2).1 (measure_iUnion_null h))
      by_cases hzU : z ∈ points U
      · rw [← hKU] at hzU
        obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
        exact Or.inr (mem_iUnion.mpr ⟨n, hz, hn⟩)
      · exact Or.inl hzU
  rw [he]
  apply MeasurableSet.iInter
  intro n
  exact MoT.S08K.measurableSet_section
    (m := fun ω => (M ω).restrict (K n))
    (Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter (hK n).1.measurableSet)).comp hM)
    (fun ω => by
      rw [Measure.restrict_apply_univ]
      exact (hlocal ω).2 _ (hK n).1 (hK n).2) hA

/-- A fixed locally finite measure vanishes on almost every translate of a
Lebesgue-null Borel set. -/
theorem ae_translate_null (μ : Measure ℂ) [SFinite μ]
    {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ a : ℂ ∂volume, μ ((fun z => z + a) ⁻¹' N) = 0 := by
  have h : ∀ᵐ z ∂μ, ∀ᵐ a : ℂ ∂volume, z + a ∉ N := by
    apply ae_of_all
    intro z
    rw [ae_iff]
    simp only [not_not]
    change volume ((fun a : ℂ => z + a) ⁻¹' N) = 0
    rw [measure_preimage_add]
    exact h0
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 + p.2 ∉ N} :=
    (measurable_fst.add measurable_snd) hN.compl
  have h' := (Measure.ae_ae_comm hm).mp h
  filter_upwards [h'] with a ha
  change μ {z | z + a ∈ N} = 0
  simpa only [ae_iff, not_not] using ha

/-- Tonelli selects a deterministic translate whose mass is zero almost surely.
No expectation of the original random mass occurs. -/
theorem exists_translate_ae_null {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {M : Ω → Measure ℂ}
    (hM : Measurable M) (hlocal : ∀ ω, LocalMeasure ⊤ (M ω))
    {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∃ a : ℂ, ∀ᵐ ω ∂P, M ω ((fun z => z + a) ⁻¹' N) = 0 := by
  have H : ∀ᵐ ω ∂P, ∀ᵐ a : ℂ ∂volume,
      M ω ((fun z => z + a) ⁻¹' N) = 0 := by
    apply ae_of_all
    intro ω
    letI : IsFiniteMeasureOnCompacts (M ω) :=
      ⟨fun K hK => (hlocal ω).2 K hK (subset_univ _)⟩
    exact ae_translate_null (M ω) hN h0
  have hm : MeasurableSet {p : ℂ × Ω |
      M p.2 ((fun z => z + p.1) ⁻¹' N) = 0} :=
    measurableSet_null_sections hM hlocal
      (A := fun a : ℂ => (fun z => z + a) ⁻¹' N)
      ((measurable_snd.add measurable_fst) hN)
  exact ((Measure.ae_ae_comm hm).mpr H).exists

#print axioms exists_translate_ae_null
end CriticalFK.P52
