import CriticalFK.P59Probability

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59

/-- A joint limit followed by existing fixed-parameter limits. No interchange
of two merely iterated limits is used. -/
lemma inMeasure_iterated {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {k : Filter κ} [NeBot k]
    {X : ι → κ → Ω → ℝ} {Z : ι → Ω → ℝ} {Y : Ω → ℝ}
    (hX : TendstoInMeasure P (fun p : ι × κ => X p.1 p.2) (l ×ˢ k) Y)
    (hZ : ∀ᶠ i in l, TendstoInMeasure P (X i) k (Z i)) :
    TendstoInMeasure P Z l Y := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have he := (ENNReal.tendsto_nhds_zero.1 (hX (ε / 2) (half_pos hε)))
    (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_prod_iff.1 he
  filter_upwards [hs, hZ] with i hi hzi
  have hzj := (ENNReal.tendsto_nhds_zero.1
    (tendstoInMeasure_iff_norm.1 hzi (ε / 2) (half_pos hε)))
    (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨j, hjt, hj⟩ := (ht.and hzj).exists
  have hsub : {ω | ε ≤ ‖Z i ω - Y ω‖} ⊆
      {ω | ε / 2 ≤ ‖X i j ω - Y ω‖} ∪ {ω | ε / 2 ≤ ‖X i j ω - Z i ω‖} := by
    intro ω hω
    by_contra hn
    have h1 : ‖X i j ω - Y ω‖ < ε / 2 := lt_of_not_ge (fun h => hn (Or.inl h))
    have h2 : ‖X i j ω - Z i ω‖ < ε / 2 := lt_of_not_ge (fun h => hn (Or.inr h))
    have heq : Z i ω - Y ω = (X i j ω - Y ω) - (X i j ω - Z i ω) := by ring
    change ε ≤ ‖Z i ω - Y ω‖ at hω
    rw [heq] at hω
    linarith [norm_sub_le (X i j ω - Y ω) (X i j ω - Z i ω)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hst hi hjt) hj).trans_eq (ENNReal.add_halves η)))

end CriticalFK.P59
