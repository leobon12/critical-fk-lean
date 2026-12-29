import CriticalFK.P493JointNoise
import CriticalFK.P493Probability

/-! A subsequence criterion for a uniform bound over conditional couplings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493
variable {O X Y : Type} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
  [StandardBorelSpace Y]

theorem eventually_all_couplings (ρ : Measure O) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : ℕ → Measure (O × Y))
    (R : ℕ → Y → Set (O × X))
    (hR : ∀ n y, NullMeasurableSet (R n y) (ρ.prod μ))
    (hseq : ∀ r : ℕ → ℕ, StrictMono r →
      ∀ f : ℕ → (O × X) × I → Y, (∀ n, Measurable (f n)) →
      (∀ n, ((ρ.prod μ).prod (volume : Measure I)).map
        (fun z => (z.1.1, f n z)) = κ (r n)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ z ∂(ρ.prod μ).prod (volume : Measure I),
          ∀ᶠ n in atTop, z.1 ∉ R (r (s n)) (f (s n) z))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ Q : Measure ((O × X) × Y), IsProbabilityMeasure Q →
      Q.map Prod.fst = ρ.prod μ →
      Q.map (fun z => (z.1.1, z.2)) = κ n → Q (kernelBad (R n)) ≤ η := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ Q : Measure ((O × X) × Y),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = ρ.prod μ ∧
      Q.map (fun z => (z.1.1, z.2)) = κ n ∧ η < Q (kernelBad (R n)) := by
    simp only [not_eventually, not_forall, not_imp, not_le] at hn
    exact hn.mono fun n ⟨Q, hQ, hr, hc, hb⟩ => ⟨Q, hQ, hr, hc, hb⟩
  obtain ⟨r, hr, hrbad⟩ := extraction_of_frequently_atTop hf
  choose Q hQ hrow hcol hbad using hrbad
  obtain ⟨f, hfm, hfl⟩ := noise_right_sequence (ρ.prod μ) Q hQ hrow
  have hproj : Measurable (fun z : (O × X) × Y => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hpair (n : ℕ) : Measurable (fun z : (O × X) × I => (z.1, f n z)) :=
    measurable_fst.prodMk (hfm n)
  have hfcol (n : ℕ) : ((ρ.prod μ).prod (volume : Measure I)).map
      (fun z => (z.1.1, f n z)) = κ (r n) := by
    have he := congrArg (Measure.map (fun z : (O × X) × Y => (z.1.1, z.2))) (hfl n)
    rw [Measure.map_map hproj (hpair n), hcol n] at he
    exact he
  obtain ⟨s, hs, hgood⟩ := hseq r hr f hfm hfcol
  let E : ℕ → Set ((O × X) × I) := fun n =>
    (fun z => (z.1, f (s n) z)) ⁻¹' kernelBad (R (r (s n)))
  have hnull (n : ℕ) : NullMeasurableSet (kernelBad (R (r n))) (Q n) :=
    kernelBad_nullMeasurable ρ μ (hR (r n)) (Q n) (hrow n)
  have hE (n : ℕ) : NullMeasurableSet (E n) ((ρ.prod μ).prod (volume : Measure I)) := by
    have hq : Measure.QuasiMeasurePreserving (fun z : (O × X) × I => (z.1, f (s n) z))
        ((ρ.prod μ).prod (volume : Measure I)) (Q (s n)) :=
      ⟨hpair (s n), by rw [hfl (s n)]⟩
    exact (hnull (s n)).preimage hq
  have hevent := eventually_event_probability_lt ((ρ.prod μ).prod (volume : Measure I))
    E hE hgood hη
  obtain ⟨n, hn⟩ := hevent.exists
  have he : ((ρ.prod μ).prod (volume : Measure I)) (E n) =
      Q (s n) (kernelBad (R (r (s n)))) := by
    have hm := hnull (s n)
    rw [← hfl (s n)] at hm
    rw [← hfl (s n)]
    exact (Measure.map_apply₀ (hpair (s n)).aemeasurable hm).symm
  rw [he] at hn
  exact (hbad (s n)).not_ge hn.le

#print axioms eventually_all_couplings
end CriticalFK.P493
