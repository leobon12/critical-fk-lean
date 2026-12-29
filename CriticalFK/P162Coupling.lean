import MoT.S06P6A
import Mathlib.Probability.Independence.InfinitePi

/-! Finite observation couplings, lifted to the actual increments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

section FiniteLabels
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

def labelError (μ ν : Measure G) : ℝ := ∑ a, |μ.real {a} - ν.real {a}|

lemma labelError_nonneg (μ ν : Measure G) : 0 ≤ labelError μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma measure_le_add_labelError (μ ν : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (B : Set G) :
    μ B ≤ ν B + ENNReal.ofReal (labelError μ ν) := by
  have hsum (ρ : Measure G) [IsProbabilityMeasure ρ] :
      (∑ a ∈ B.toFinset, ρ.real {a}) = ρ.real B := by
    simpa using sum_measureReal_singleton (μ := ρ) B.toFinset
  have h : μ.real B - ν.real B ≤ labelError μ ν := by
    rw [← hsum μ, ← hsum ν, ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun a _ => le_abs_self _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have h' : μ.real B ≤ ν.real B + labelError μ ν := by linarith
  have := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_add measureReal_nonneg (labelError_nonneg _ _),
    ofReal_measureReal, ofReal_measureReal] at this
  exact this

/-- A coupling of the observations can be lifted without changing either law. -/
theorem exists_label_coupling {X Y : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → G) (g : Y → G) (hf : Measurable f) (hg : Measurable g) :
    ∃ γ : Measure (X × Y), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      γ {p | f p.1 ≠ g p.2} ≤ ENNReal.ofReal (labelError (μ.map f) (ν.map g)) := by
  obtain ⟨θ, hθ, h1, h2, hb⟩ := MoT.S06P6.exists_max_coupling
    (Kernel.const Unit (μ.map f)) (Kernel.const Unit (ν.map g))
  let _ := hθ
  obtain ⟨γ, hγ, hγ1, hγ2, hγl⟩ := MoT.S06P6.exists_glue hf hg (h1 ()) (h2 ())
  refine ⟨γ, hγ, hγ1, hγ2, ?_⟩
  have hm : MeasurableSet {p : G × G | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have he : γ {p | f p.1 ≠ g p.2} = θ () {p | p.1 ≠ p.2} := by
    rw [← hγl, Measure.map_apply (hf.prodMap hg) hm]
    rfl
  rw [he]
  exact hb () _ fun B _ => measure_le_add_labelError _ _ B

end FiniteLabels

/-- A coupling of one step gives a coupling of the two iid sequences. -/
theorem iid_coupling_marginals {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
    [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν) :
    (Measure.infinitePi (fun _ : ℕ => γ)).map (fun w i => (w i).1) =
      Measure.infinitePi (fun _ : ℕ => μ) ∧
    (Measure.infinitePi (fun _ : ℕ => γ)).map (fun w i => (w i).2) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  constructor
  · rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
    simp only [h1]
  · rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    simp only [h2]

/-- Union bound for any exceptional increment in a finite prefix. -/
lemma iid_bad_prefix {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {B : Set X} (hB : MeasurableSet B) (N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ i < N, w i ∈ B} ≤ N * μ B := by
  have he : {w : ℕ → X | ∃ i < N, w i ∈ B} =
      ⋃ i ∈ Finset.range N, (fun w : ℕ → X => w i) ⁻¹' B := by
    ext w
    simp
  rw [he]
  refine (measure_biUnion_finset_le _ _).trans_eq ?_
  have heval i : (Measure.infinitePi (fun _ : ℕ => μ)) ((fun w => w i) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply (measurable_pi_apply i) hB, Measure.infinitePi_map_eval]
  simp only [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end CriticalFK.P162
