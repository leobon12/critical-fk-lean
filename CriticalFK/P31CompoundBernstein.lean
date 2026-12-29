import CriticalFK.P31CompoundMaximal
import CriticalFK.P31ChernoffAlgebra

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem compound_maximal_one_sided {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {δ V : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, |f x| ≤ δ)
    (hV : 0 < V) (hv : (∫ x, (f x) ^ 2 ∂μ) ≤ V)
    {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    P {ω | ∃ t ≤ T, u < compound μ f (N ω) t} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * (T * V + δ * u / 3)))) := by
  have hTV : 0 < (T : ℝ) * V := mul_pos (by exact_mod_cast hT) hV
  let θ := u / (T * V + δ * u / 3)
  have hθ : 0 < θ := (chernoff_parameter hTV hδ hu).1
  have hθδ : θ * δ < 3 := (chernoff_parameter hTV hδ hu).2
  refine (compound_maximal_chernoff hN hm hf hδ hb hT hθ hθδ u).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hd : 0 < 2 * (1 - θ * δ / 3) := by linarith
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (mul_nonneg T.coe_nonneg (sq_nonneg θ))) hd.le
  calc
    _ ≤ T * θ ^ 2 * V / (2 * (1 - θ * δ / 3)) - θ * u := sub_le_sub_right hle _
    _ = θ ^ 2 * (T * V) / (2 * (1 - θ * δ / 3)) - θ * u := by ring
    _ = _ := chernoff_optimum hTV hδ hu

lemma compound_neg {μ : Measure ℝ} {ν : Measure JumpSpace} {f : ℝ → ℝ}
    (hf : Measurable f) (t : ℝ≥0) :
    compound μ (fun x => -f x) ν t = -compound μ f ν t := by
  simpa only [neg_one_mul] using compound_mul (μ := μ) (η := ν) hf (-1) t

theorem compound_maximal_bernstein {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {δ V : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, |f x| ≤ δ)
    (hV : 0 < V) (hv : (∫ x, (f x) ^ 2 ∂μ) ≤ V)
    {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < |compound μ f (N ω) t|} P ∧
      P {ω | ∃ t ≤ T, u < |compound μ f (N ω) t|} ≤
        ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (T * V + δ * u / 3)))) := by
  have hnb : ∀ x, |-f x| ≤ δ := fun x => (abs_neg _).trans_le (hb x)
  have hnv : (∫ x, (-f x) ^ 2 ∂μ) ≤ V := by simpa only [neg_sq] using hv
  have hp := compound_maximal_one_sided hN hm hf hδ hb hV hv hT hu
  have hn := compound_maximal_one_sided hN hm hf.neg hδ hnb hV hnv hT hu
  have hpm := (compound_maximal_exp hN hm hf hb hT u).1
  have hnm := (compound_maximal_exp hN hm hf.neg hnb hT u).1
  have he : {ω | ∃ t ≤ T, u < |compound μ f (N ω) t|} =
      {ω | ∃ t ≤ T, u < compound μ f (N ω) t} ∪
        {ω | ∃ t ≤ T, u < compound μ (fun x => -f x) (N ω) t} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, compound_neg hf, lt_abs]
    constructor
    · rintro ⟨t, ht, h | h⟩
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨t, ht, by linarith⟩
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, ht, Or.inl h⟩
      · exact ⟨t, ht, Or.inr (by linarith)⟩
  rw [he]
  refine ⟨hpm.union hnm, ?_⟩
  refine (measure_union_le _ _).trans ((add_le_add hp hn).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

end CriticalFK.P31
