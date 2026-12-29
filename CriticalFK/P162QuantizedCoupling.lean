import CriticalFK.P162InvarianceCriterion
import CriticalFK.P162ResidualMoments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma quantized_mean_bound {X G : Type} [MeasurableSpace X] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → G) (hf : Measurable f) (t : X → ℝ) (ht : Measurable t)
    (v : G → ℝ) {R : ℝ} (hR : 0 ≤ R) (htb : ∀ x, |t x| ≤ R) (hvb : ∀ c, |v c| ≤ R) :
    |(∫ x, (t x - v (f x)) ∂μ) - ∫ x, (t x - v (f x)) ∂ν| ≤
      |(∫ x, t x ∂μ) - ∫ x, t x ∂ν| + R * labelError (μ.map f) (ν.map f) := by
  have hv : Measurable v := measurable_of_countable _
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable t ρ :=
    Integrable.of_bound ht.aestronglyMeasurable R (.of_forall htb)
  have hj (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable (fun x => v (f x)) ρ :=
    Integrable.of_bound (hv.comp hf).aestronglyMeasurable R (.of_forall fun x => hvb (f x))
  rw [integral_sub (hi μ) (hj μ), integral_sub (hi ν) (hj ν)]
  have H := label_integral_sub_le (μ.map f) (ν.map f) v hvb
  rw [integral_map hf.aemeasurable hv.aestronglyMeasurable,
    integral_map hf.aemeasurable hv.aestronglyMeasurable] at H
  calc
    _ = |((∫ x, t x ∂μ) - ∫ x, t x ∂ν) -
        ((∫ x, v (f x) ∂μ) - ∫ x, v (f x) ∂ν)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add_right H _)

/-- Match finite observations and retain their bounded residuals. -/
theorem quantized_stepApproximation {G : Type} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G]
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : (ℝ × ℝ) → G) (hf : Measurable f)
    (t : (ℝ × ℝ) → ℝ × ℝ) (ht : Measurable t) (v : G → ℝ × ℝ)
    {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (htb : ∀ x, |(t x).1| ≤ R ∧ |(t x).2| ≤ R)
    (hvb : ∀ c, |(v c).1| ≤ R ∧ |(v c).2| ≤ R)
    (he : labelError (μ.map f) (ν.map f) ≤ d / (R + 1))
    (hbμ : μ.real {x | t x ≠ x} ≤ d) (hbν : ν.real {x | t x ≠ x} ≤ d)
    (hm1 : |(∫ x, (t x).1 ∂μ) - ∫ x, (t x).1 ∂ν| ≤ d)
    (hm2 : |(∫ x, (t x).2 ∂μ) - ∫ x, (t x).2 ∂ν| ≤ d)
    (hvμ1 : (∫ x, ((t x).1 - (v (f x)).1) ^ 2 ∂μ) ≤ d)
    (hvμ2 : (∫ x, ((t x).2 - (v (f x)).2) ^ 2 ∂μ) ≤ d)
    (hvν1 : (∫ x, ((t x).1 - (v (f x)).1) ^ 2 ∂ν) ≤ d)
    (hvν2 : (∫ x, ((t x).2 - (v (f x)).2) ^ 2 ∂ν) ≤ d) :
    StepApproximation μ ν (4 * d) := by
  obtain ⟨γ, hγ, h1, h2, hmis⟩ := exists_label_coupling μ ν f f hf hf
  let _ := hγ
  let e : (ℝ × ℝ) → ℝ × ℝ := fun x => t x - v (f x)
  have hv : Measurable v := measurable_of_countable _
  have hme : Measurable e := ht.sub (hv.comp hf)
  have heb (x) : |(e x).1| ≤ 2 * R ∧ |(e x).2| ≤ 2 * R := by
    constructor
    · exact (abs_sub _ _).trans (by linarith [(htb x).1, (hvb (f x)).1])
    · exact (abs_sub _ _).trans (by linarith [(htb x).2, (hvb (f x)).2])
  let r : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun p => e p.1 - e p.2
  have he1 : labelError (μ.map f) (ν.map f) ≤ d :=
    he.trans (div_le_self hd (by linarith))
  have heR : R * labelError (μ.map f) (ν.map f) ≤ d := by
    have H := (le_div_iff₀ (by linarith : 0 < R + 1)).mp he
    nlinarith [labelError_nonneg (μ.map f) (ν.map f)]
  refine ⟨γ, hγ, h1, h2, r, (hme.comp measurable_fst).sub (hme.comp measurable_snd),
    ⟨4 * R, fun p => ⟨(abs_sub _ _).trans (by linarith [(heb p.1).1, (heb p.2).1]),
      (abs_sub _ _).trans (by linarith [(heb p.1).2, (heb p.2).2])⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : MeasurableSet {x | t x ≠ x} := (measurableSet_eq_fun ht measurable_id).compl
    have hB1 : γ.real {p | t p.1 ≠ p.1} = μ.real {x | t x ≠ x} := by
      simp only [← h1, measureReal_def, Measure.map_apply measurable_fst hB]; rfl
    have hB2 : γ.real {p | t p.2 ≠ p.2} = ν.real {x | t x ≠ x} := by
      simp only [← h2, measureReal_def, Measure.map_apply measurable_snd hB]; rfl
    have hmis' : γ.real {p | f p.1 ≠ f p.2} ≤ d := by
      have H := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hmis
      rw [ENNReal.toReal_ofReal (labelError_nonneg _ _)] at H
      exact H.trans he1
    have H : {p | p.1 - p.2 ≠ r p} ⊆
        {p | t p.1 ≠ p.1} ∪ {p | t p.2 ≠ p.2} ∪ {p | f p.1 ≠ f p.2} := by
      intro p hp
      by_contra hn
      simp only [mem_union, mem_setOf_eq, not_or, not_not] at hn
      apply hp
      dsimp [r, e]
      rw [hn.1.1, hn.1.2, hn.2]
      abel
    have H' := (measureReal_mono (μ := γ) H (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    rw [hB1, hB2] at H'
    linarith
  · rw [show (fun p => (r p).1) = (fun p => (e p.1).1 - (e p.2).1) from rfl,
      coupled_residual_mean h1 h2 hme.fst hme.fst (fun x => (heb x).1) (fun x => (heb x).1)]
    have H := quantized_mean_bound μ ν f hf (fun x => (t x).1) ht.fst
      (fun c => (v c).1) hR (fun x => (htb x).1) (fun c => (hvb c).1)
    change |(∫ x, ((t x).1 - (v (f x)).1) ∂μ) - ∫ x, ((t x).1 - (v (f x)).1) ∂ν| ≤ _
    linarith
  · rw [show (fun p => (r p).2) = (fun p => (e p.1).2 - (e p.2).2) from rfl,
      coupled_residual_mean h1 h2 hme.snd hme.snd (fun x => (heb x).2) (fun x => (heb x).2)]
    have H := quantized_mean_bound μ ν f hf (fun x => (t x).2) ht.snd
      (fun c => (v c).2) hR (fun x => (htb x).2) (fun c => (hvb c).2)
    change |(∫ x, ((t x).2 - (v (f x)).2) ∂μ) - ∫ x, ((t x).2 - (v (f x)).2) ∂ν| ≤ _
    linarith
  · exact (coupled_residual_second h1 h2 hme.fst hme.fst (by positivity : 0 ≤ 2 * R)
      (fun x => (heb x).1) (fun x => (heb x).1)).trans (by dsimp [e]; linarith)
  · exact (coupled_residual_second h1 h2 hme.snd hme.snd (by positivity : 0 ≤ 2 * R)
      (fun x => (heb x).2) (fun x => (heb x).2)).trans (by dsimp [e]; linarith)

end CriticalFK.P162
