import CriticalFK.P61BoundarySubsequence
import IGBlueprint.Lib.N76_1

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P61.Boundary
open MoT.S03A2

lemma vague_map {V W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W) {F G : ℝ → ℝ}
    (hF : Measurable F) (hFc : ContinuousOn F V) (hGc : ContinuousOn G W)
    (hFW : MapsTo F V W) (hGV : MapsTo G W V)
    (hGF : ∀ x ∈ V, G (F x) = x) (hFG : ∀ y ∈ W, F (G y) = y)
    {m : ℕ → Measure ℝ} (hm : ∀ n, m n Vᶜ = 0) {μ : Measure ℝ}
    (H : Vg V m μ) : Vg W (fun n => (m n).map F) (μ.map F) := by
  refine ⟨?_, fun K hK hKW => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.map_apply hF hW.measurableSet.compl]
    exact measure_mono_null (fun x hx hxV => hx (hFW hxV)) H.1
  · rw [Measure.map_apply hF hK.measurableSet]
    have hGK : IsCompact (G '' K) := hK.image_of_continuousOn (hGc.mono hKW)
    have hGKV : G '' K ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact hGV (hKW hy)
    calc
      μ (F ⁻¹' K) ≤ μ (G '' K ∪ Vᶜ) := measure_mono fun x hx => by
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨F x, hx, hGF x hxV⟩
        · exact Or.inr hxV
      _ ≤ μ (G '' K) + μ Vᶜ := measure_union_le _ _
      _ < ⊤ := by rw [H.1, add_zero]; exact H.2.1 _ hGK hGKV
  · obtain ⟨hgc, hgs, hgt⟩ := Lib.N76_1.pull_test hV hFc hGc hFW hGV hGF hFG hf hc hs
    let g : ℝ → ℝ := fun x => if x ∈ V then f (F x) else 0
    have hcut : ∀ ρ : Measure ℝ, ρ Vᶜ = 0 → ∫ y, f y ∂(ρ.map F) = ∫ x, g x ∂ρ := by
      intro ρ hρ
      rw [integral_map hF.aemeasurable hf.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
      simp only [g, if_pos (not_not.1 hx)]
    simpa only [hcut _ H.1, hcut _ (hm _)] using H.2.2 g hgc hgs hgt

lemma map_eq_of_values {V W : Set ℝ} (hV : IsOpen V) {F G : ℝ → ℝ}
    (hF : Measurable F) (hFW : MapsTo F V W) (hGV : MapsTo G W V)
    (hFG : ∀ y ∈ W, F (G y) = y) {μ ν : Measure ℝ}
    (hμ : μ Vᶜ = 0) (hν : ν Wᶜ = 0)
    (H : ∀ B ⊆ V, MeasurableSet B → μ B = ν (F '' B)) : μ.map F = ν := by
  have hr : μ.restrict V = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)
  have hr' : ν.restrict W = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν)
  ext B hB
  rw [Measure.map_apply hF hB]
  have he : F '' (F ⁻¹' B ∩ V) = B ∩ W := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxB, hxV⟩, rfl⟩; exact ⟨hxB, hFW hxV⟩
    · intro hy
      refine ⟨G y, ⟨?_, hGV hy.2⟩, hFG y hy.2⟩
      simpa only [mem_preimage, hFG y hy.2] using hy.1
  calc
    μ (F ⁻¹' B) = μ (F ⁻¹' B ∩ V) := by
      rw [← hr, Measure.restrict_apply (hF hB), hr]
    _ = ν (B ∩ W) := by rw [H _ inter_subset_right ((hF hB).inter hV.measurableSet), he]
    _ = ν B := by rw [← Measure.restrict_apply hB, hr']

lemma vague_smul_limit {U : Set ℝ} {m : ℕ → Measure ℝ} {μ : Measure ℝ}
    (H : Vg U m μ) {a : ℕ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hc : 0 ≤ c) (ht : Tendsto a atTop (𝓝 c)) :
    Vg U (fun n => ENNReal.ofReal (a n) • m n) (ENNReal.ofReal c • μ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Measure.smul_apply, H.1]
  · intro K hK hKU
    simpa only [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKU)
  · intro f hf hfc hfs
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (ha _),
      ENNReal.toReal_ofReal hc, smul_eq_mul] using ht.mul (H.2.2 f hf hfc hfs)

end CriticalFK.P61.Boundary
