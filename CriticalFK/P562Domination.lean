import CriticalFK.P562Records
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562

/-- An adaptive choice among countably many dominated readers remains dominated.
The choice may inspect the tape; no conditional-independence claim is used. -/
theorem countable_selection_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (g : X → Y) (f : ℕ → X → Y)
    (hg : Measurable g) (hf : ∀ n, Measurable (f n))
    (ha : ∀ n, μ.map (f n) ≪ ν) (hc : ∀ᵐ x ∂μ, ∃ n, g x = f n x) :
    μ.map g ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  rw [Measure.map_apply hg hs]
  have hnull : ∀ n, μ ((f n) ⁻¹' s) = 0 := by
    intro n
    simpa only [Measure.map_apply (hf n) hs] using ha n hn
  have hout : ∀ᵐ x ∂μ, ∀ n, f n x ∉ s := by
    rw [ae_all_iff]
    intro n
    exact (measure_eq_zero_iff_ae_notMem).mp (hnull n)
  apply (measure_eq_zero_iff_ae_notMem).mpr
  filter_upwards [hc, hout] with x hx hnx
  obtain ⟨n, hn⟩ := hx
  simpa only [Set.mem_preimage, hn] using hnx n

/-- A countable key needs only support inclusion; the tape marginal needs
absolute continuity. Dependence between the two is allowed. -/
theorem countable_key_ac {X K U : Type*}
    [MeasurableSpace X] [MeasurableSpace K] [MeasurableSpace U]
    [Countable K] [MeasurableSingletonClass K]
    (μ : Measure X) (ρ : Measure K) (ν : Measure U) [SFinite ν]
    (k : X → K) (u : X → U) (hk : Measurable k) (hu : Measurable u)
    (hks : ∀ a, μ {x | k x = a} ≠ 0 → ρ {a} ≠ 0)
    (huac : μ.map u ≪ ν) :
    μ.map (fun x => (k x,u x)) ≪ ρ.prod ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  rw [Measure.map_apply (hk.prodMk hu) hs]
  have hsec : ∀ a, ρ {a} ≠ 0 → ν {v | (a,v) ∈ s} = 0 := by
    intro a ha
    have hsub : {a} ×ˢ {v | (a,v) ∈ s} ⊆ s := by
      rintro ⟨a',v⟩ ⟨ha',hv⟩
      have he : a' = a := ha'
      subst a'
      exact hv
    have hz := measure_mono_null hsub hn
    rw [Measure.prod_prod] at hz
    exact (mul_eq_zero.mp hz).resolve_left ha
  have heq : (fun x => (k x,u x)) ⁻¹' s =
      ⋃ a : K, {x | k x = a} ∩ u ⁻¹' {v | (a,v) ∈ s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx; exact ⟨k x,rfl,hx⟩
    · rintro ⟨a,rfl,hx⟩; exact hx
  rw [heq]
  apply measure_iUnion_null
  intro a
  by_cases ha : μ {x | k x = a} = 0
  · exact measure_mono_null inter_subset_left ha
  · have hz := huac (hsec a (hks a ha))
    have hsa : MeasurableSet {v : U | (a,v) ∈ s} :=
      hs.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hu hsa] at hz
    exact measure_mono_null inter_subset_right hz

end CriticalFK.P562
