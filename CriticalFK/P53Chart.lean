import CriticalFK.P53Selector
import MoT.S03A4
import IGBlueprint.Lib.N76_1

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Function
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03A2

theorem aemeasurable_on_support {U : Window} {μ : Measure ℂ}
    (hμ : μ (points U)ᶜ = 0) {f : ℂ → ℂ} (hf : ContinuousOn f (points U)) :
    AEMeasurable f μ := by
  have he : μ.restrict (points U) = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hμ)
  rw [← he]
  exact hf.aemeasurable U.isOpen.measurableSet

theorem conf_inverse_cont {U V : Window} {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U) :
    ContinuousOn (invFunOn f (points V)) (points U) := by
  have hi : f '' points V = points U := hf.2.image_eq
  rw [← hi]
  have ho := MoT.S03A4.conf_opn hf.conf (points V) subset_rfl V.isOpen
  refine (continuousOn_open_iff ho).2 fun O hO => ?_
  have he : f '' points V ∩ invFunOn f (points V) ⁻¹' O = f '' (points V ∩ O) := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      rw [mem_preimage, hf.2.injOn.leftInvOn_invFunOn ht] at h
      exact ⟨t, ⟨ht, h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩
      exact ⟨mem_image_of_mem f ht, by
        rw [mem_preimage, hf.2.injOn.leftInvOn_invFunOn ht]; exact h⟩
  rw [he]
  exact MoT.S03A4.conf_opn hf.conf _ inter_subset_left (V.isOpen.inter hO)

theorem localMeasure_map_conf {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {μ : Measure ℂ} (hμ : LocalMeasure V μ) :
    LocalMeasure U (μ.map f) := by
  have hm := aemeasurable_on_support hμ.1 hf.1.continuousOn
  refine ⟨?_, fun K hK hKU => ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hm
      (show MeasurableSet (points U)ᶜ from U.isOpen.measurableSet.compl)]
    exact measure_mono_null (fun x hx hxV => hx (hf.2.mapsTo hxV)) hμ.1
  · rw [Measure.map_apply_of_aemeasurable hm hK.measurableSet]
    have hGV : invFunOn f (points V) '' K ⊆ points V := by
      rintro _ ⟨y, hy, rfl⟩
      exact invFunOn_mem (hf.2.surjOn (hKU hy))
    calc μ (f ⁻¹' K) ≤ μ (invFunOn f (points V) '' K ∪ (points V)ᶜ) :=
          measure_mono fun x hx => by
            by_cases hxV : x ∈ points V
            · exact Or.inl ⟨f x, hx, hf.2.injOn.leftInvOn_invFunOn hxV⟩
            · exact Or.inr hxV
      _ ≤ μ (invFunOn f (points V) '' K) + μ (points V)ᶜ := measure_union_le _ _
      _ < ⊤ := by
        rw [hμ.1, add_zero]
        exact hμ.2 _ (hK.image_of_continuousOn ((conf_inverse_cont hf).mono hKU)) hGV

theorem vague_map_conf {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hm : ∀ n, (m n) (points V)ᶜ = 0) (H : Vg (points V) m μ) :
    Vg (points U) (fun n => (m n).map f) (μ.map f) := by
  have hl := localMeasure_map_conf hf ⟨H.1, H.2.1⟩
  refine ⟨hl.1, hl.2, fun φ hφ hc hs => ?_⟩
  have hGV : MapsTo (invFunOn f (points V)) (points U) (points V) :=
    fun y hy => invFunOn_mem (hf.2.surjOn hy)
  have hFG : ∀ y ∈ points U, f (invFunOn f (points V) y) = y :=
    fun y hy => invFunOn_eq (hf.2.surjOn hy)
  obtain ⟨hgc, hgs, hgt⟩ := Lib.N76_1.pull_test V.isOpen hf.1.continuousOn
    (conf_inverse_cont hf) hf.2.mapsTo hGV
    (fun x hx => hf.2.injOn.leftInvOn_invFunOn hx) hFG hφ hc hs
  let g : ℂ → ℝ := fun x => if x ∈ points V then φ (f x) else 0
  have hcut : ∀ ρ : Measure ℂ, ρ (points V)ᶜ = 0 →
      ∫ y, φ y ∂(ρ.map f) = ∫ x, g x ∂ρ := by
    intro ρ hρ
    rw [integral_map (aemeasurable_on_support hρ hf.1.continuousOn) hφ.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    simp only [g, if_pos (not_not.1 hx)]
  simpa only [hcut _ H.1, hcut _ (hm _)] using H.2.2 g hgc hgs hgt

theorem map_eq_of_conf_values {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {μ ν : Measure ℂ}
    (hμ : μ (points V)ᶜ = 0) (hν : ν (points U)ᶜ = 0)
    (H : ∀ B ⊆ points V, MeasurableSet B → μ B = ν (f '' B)) : μ.map f = ν := by
  have hm := aemeasurable_on_support hμ hf.1.continuousOn
  have hrest : μ.restrict (points V) = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hμ)
  have hrest' : ν.restrict (points U) = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hν)
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hm hB]
  have hpre : MeasurableSet (f ⁻¹' B ∩ points V) :=
    by
      have hm' := hf.1.continuousOn.measurable_piecewise
        (continuousOn_const (c := (0 : ℂ))) V.isOpen.measurableSet
      convert (hm' hB).inter (show MeasurableSet (points V) from V.isOpen.measurableSet) using 1
      ext x
      by_cases hx : x ∈ points V <;> simp [hx]
  have he : f '' (f ⁻¹' B ∩ points V) = B ∩ points U := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxB, hxV⟩, rfl⟩
      exact ⟨hxB, hf.2.mapsTo hxV⟩
    · rintro ⟨hyB, hyU⟩
      obtain ⟨x, hxV, rfl⟩ := hf.2.surjOn hyU
      exact ⟨x, ⟨hyB, hxV⟩, rfl⟩
  calc μ (f ⁻¹' B) = μ (f ⁻¹' B ∩ points V) := by
        rw [← hrest, Measure.restrict_apply'
          (show MeasurableSet (points V) from V.isOpen.measurableSet)]
        rw [hrest]
    _ = ν (B ∩ points U) := by rw [H _ inter_subset_right hpre, he]
    _ = ν B := by rw [← Measure.restrict_apply hB, hrest']

end CriticalFK.P53
