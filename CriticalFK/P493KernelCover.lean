import CriticalFK.P493EncodedKernel
import CriticalFK.P493Kernels

/-! Separate exceptional sets for a countable conditional filling law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O X Y : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

def kernelBad (R : Y → Set (O × X)) : Set ((O × X) × Y) :=
  {z | z.1 ∈ R z.2}

theorem kernel_exceptional_cover (ρ : Measure O) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {κ : O → Measure Y} (hκ : Measurable κ)
    (hκp : ∀ o, IsProbabilityMeasure (κ o))
    (e : Y → ℕ) (d : ℕ → Y) (hde : ∀ y, d (e y) = y)
    {R : Y → Set (O × X)} (hR : ∀ y, NullMeasurableSet (R y) (ρ.prod μ))
    {η : ℝ≥0∞}
    (hbad : ∀ Q : Measure ((O × X) × Y), IsProbabilityMeasure Q →
      Q.map Prod.fst = ρ.prod μ →
      Q.map (fun z => (z.1.1, z.2)) = countableKernelLaw ρ κ →
      Q (kernelBad R) ≤ η) :
    ∃ U : Set (O × X), ∃ W : Set (O × Y),
      MeasurableSet U ∧ MeasurableSet W ∧
      (ρ.prod μ) U ≤ 2 * η ∧ countableKernelLaw ρ κ W ≤ 2 * η ∧
      ∀ o x y, (o, x) ∈ R y → (o, x) ∈ U ∨ (o, y) ∈ W := by
  have hD : Measurable (fun z : (O × X) × ℕ => (z.1, d z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable d).comp measurable_snd)
  have hE : Measurable (fun z : O × Y => (z.1, e z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable e).comp measurable_snd)
  have hcol : Measurable (fun z : (O × X) × ℕ => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hcol' : Measurable (fun z : (O × X) × Y => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hd : Measurable (fun z : O × ℕ => (z.1, d z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable d).comp measurable_snd)
  have hbound (Q : Measure ((O × X) × ℕ)) (hQ : IsProbabilityMeasure Q)
      (hr : Q.map Prod.fst = ρ.prod μ)
      (hc : Q.map (fun z => (z.1.1, z.2)) =
        countableDensityLaw ρ (encodedWeights κ e)) :
      Q (countableBad fun n => R (d n)) ≤ η := by
    let Q' := Q.map (fun z => (z.1, d z.2))
    have hQ' : IsProbabilityMeasure Q' :=
      (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 hQ
    have hr' : Q'.map Prod.fst = ρ.prod μ := by
      dsimp only [Q']
      rw [Measure.map_map measurable_fst hD]
      exact hr
    have hc' : Q'.map (fun z => (z.1.1, z.2)) = countableKernelLaw ρ κ := by
      dsimp only [Q']
      rw [Measure.map_map hcol' hD]
      have heq : Q.map ((fun z : O × ℕ => (z.1, d z.2)) ∘
          (fun z : (O × X) × ℕ => (z.1.1, z.2))) = countableKernelLaw ρ κ := by
        rw [← Measure.map_map hd hcol, hc, countableKernelLaw_decode ρ hκ e d hde]
      exact heq
    exact (Measure.le_map_apply hD.aemeasurable (kernelBad R)).trans
      (hbad Q' hQ' hr' hc')
  obtain ⟨U, W, hU, hW, hUm, hWm, hcover⟩ := null_exceptional_cover ρ μ
    (fun n => hR (d n)) (measurable_encodedWeights hκ e)
    (encodedWeights_sum hκp e) hbound
  refine ⟨U, (fun z : O × Y => (z.1, e z.2)) ⁻¹' W,
    hU, hE hW, hUm, ?_, ?_⟩
  · rw [← Measure.map_apply hE hW, countableKernelLaw_encode ρ hκ e]
    exact hWm
  · intro o x y hy
    exact hcover o x (e y) (by simpa only [hde] using hy)

theorem countableKernelLaw_bare {O : Type} [MeasurableSpace O]
    (ρ : Measure O) {p : O → ℕ} (hp : Measurable p) :
    countableKernelLaw ρ (fun o => bareLaw (p o)) = S48.filled ρ p := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hκ : Measurable (fun o => bareLaw (p o)) :=
    (measurable_of_countable bareLaw).comp hp
  rw [lintegral_countableKernelLaw ρ hκ hg, lintegral_filled ρ hp hg]

theorem filling_exceptional_cover {O X : Type} [MeasurableSpace O] [MeasurableSpace X]
    (ρ : Measure O) [IsProbabilityMeasure ρ] (μ : Measure X) [IsProbabilityMeasure μ]
    {p : O → ℕ} (hp : Measurable p)
    {R : S08.Filling → Set (O × X)}
    (hR : ∀ C, NullMeasurableSet (R C) (ρ.prod μ)) {η : ℝ≥0∞}
    (hbad : ∀ Q : Measure ((O × X) × S08.Filling), IsProbabilityMeasure Q →
      Q.map Prod.fst = ρ.prod μ →
      Q.map (fun z => (z.1.1, z.2)) = S48.filled ρ p →
      Q (kernelBad R) ≤ η) :
    ∃ U : Set (O × X), ∃ W : Set (O × S08.Filling),
      MeasurableSet U ∧ MeasurableSet W ∧
      (ρ.prod μ) U ≤ 2 * η ∧ S48.filled ρ p W ≤ 2 * η ∧
      ∀ o x C, (o, x) ∈ R C → (o, x) ∈ U ∨ (o, C) ∈ W := by
  letI := Encodable.ofCountable S08.Filling
  have hn : Nonempty S08.Filling := nonempty_of_isProbabilityMeasure (bareLaw 0)
  let C₀ : S08.Filling := Classical.choice hn
  have hκ : Measurable (fun o => bareLaw (p o)) :=
    (measurable_of_countable bareLaw).comp hp
  have he := countableKernelLaw_bare ρ hp
  obtain ⟨U, W, hU, hW, hUm, hWm, hc⟩ := kernel_exceptional_cover ρ μ hκ
    (fun _ => bareLaw_probability _) Encodable.encode
    (fun n => (Encodable.decode n).getD C₀)
    (fun C => by simp only [Encodable.encodek, Option.getD_some]) hR
    (fun Q hQ hr hcol => hbad Q hQ hr (hcol.trans he))
  exact ⟨U, W, hU, hW, hUm, he ▸ hWm, hc⟩

#print axioms kernel_exceptional_cover
#print axioms countableKernelLaw_bare
#print axioms filling_exceptional_cover
end CriticalFK.P493
