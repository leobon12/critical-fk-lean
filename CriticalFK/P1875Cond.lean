import CriticalFK.P1467Select
import CriticalFK.P1466Core

/-! P1875: the conditional probability of an event which is read from a function g of the sample and a local part L of the fields,
if the conditional law of g is a kernel of the local part (pure measure theory). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875

/-- Success probability as a function of the local part. -/
def chance {L Y B : Type} [MeasurableSpace L] [MeasurableSpace Y] (Q : Kernel L Y) (b : L → B) (A : Set B) (S : Set (L × Y))
    (v : L) : ℝ≥0∞ := if b v ∈ A then Q v {y | (v, y) ∈ S} else 0

variable {L Y B : Type} [MeasurableSpace L] [MeasurableSpace Y] [MeasurableSpace B]

theorem chance_measurable {Q : Kernel L Y} [IsMarkovKernel Q] {b : L → B} (hb : Measurable b) {A : Set B} (hA : MeasurableSet A)
    {S : Set (L × Y)} (hS : MeasurableSet S) : Measurable (chance Q b A S) :=
  Measurable.ite (hb hA) (Kernel.measurable_kernel_prodMk_left hS) measurable_const

omit [MeasurableSpace B] in
theorem chance_le {Q : Kernel L Y} [IsMarkovKernel Q] (b : L → B) (A : Set B) (S : Set (L × Y)) (v : L) : chance Q b A S v ≤ 1 := by
  unfold chance; split_ifs
  · exact prob_le_one
  · exact zero_le_one

/-- The event. -/
def hits {X F : Type} (fields : X → F) (l : F → L) (g : X → Y) (b : L → B) (A : Set B) (S : Set (L × Y)) : Set X :=
  {ω | b (l (fields ω)) ∈ A ∧ (l (fields ω), g ω) ∈ S}

theorem given_hits {X F : Type} [MeasurableSpace X] [MeasurableSpace F] [StandardBorelSpace F] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {fields : X → F} (hf : Measurable fields) (K : Kernel F X) [IsMarkovKernel K]
    (hK : μ.map (fun ω => (fields ω, ω)) = (μ.map fields).compProd K) {l : F → L} (hl : Measurable l) {g : X → Y} (hg : Measurable g)
    {Q : Kernel L Y} [IsMarkovKernel Q] {b : L → B} (hb : Measurable b) {A : Set B} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂μ, b (l (fields ω)) ∈ A → condDistrib g fields μ (fields ω) = Q (l (fields ω)))
    {S : Set (L × Y)} (hS : MeasurableSet S) {N : Set X} (hN : MeasurableSet N) (hNae : ∀ᵐ ω ∂μ, ω ∈ N) :
    ∀ᵐ v ∂μ.map fields, K v (N ∩ hits fields l g b A S) = chance Q b A S (l v) := by
  have hS' (u : L) : MeasurableSet {y | (u, y) ∈ S} := measurable_prodMk_left hS
  have hae : ∀ᵐ v ∂μ.map fields, b (l v) ∈ A → condDistrib g fields μ v {y | (l v, y) ∈ S} = Q (l v) {y | (l v, y) ∈ S} := by
    have hm : MeasurableSet {v | b (l v) ∈ A → condDistrib g fields μ v {y | (l v, y) ∈ S} = Q (l v) {y | (l v, y) ∈ S}} := by
      have h1 : Measurable fun v => condDistrib g fields μ v {y | (l v, y) ∈ S} :=
        Kernel.measurable_kernel_prodMk_left (κ := condDistrib g fields μ) (t := {p : F × Y | (l p.1, p.2) ∈ S})
          (hS.preimage ((hl.comp measurable_fst).prodMk measurable_snd))
      have h2 : Measurable fun v => Q (l v) {y | (l v, y) ∈ S} := (Kernel.measurable_kernel_prodMk_left hS).comp hl
      have h3 := measurableSet_eq_fun h1 h2
      have h4 : MeasurableSet {v | b (l v) ∈ A} := hb.comp hl hA
      refine (h4.compl.union h3).congr ?_
      ext v; exact imp_iff_not_or.symm
    rw [ae_map_iff hf.aemeasurable hm]
    filter_upwards [h] with ω hω hA
    rw [hω hA]
  filter_upwards [hae, P1467.ae_fibre μ hf K hK hN hNae, P1466.map_given hf hK hg] with v h1 h2 h3
  by_cases hv : b (l v) ∈ A
  · have e : K v (N ∩ hits fields l g b A S) = K v (g ⁻¹' {y | (l v, y) ∈ S}) := by
      refine measure_congr ?_
      filter_upwards [h2] with ω ⟨hω, hωv⟩
      refine propext ⟨fun h => ?_, fun h => ⟨hω, ?_⟩⟩
      · have := h.2.2; rw [hωv] at this; exact this
      · change b (l (fields ω)) ∈ A ∧ (l (fields ω), g ω) ∈ S
        rw [hωv]; exact ⟨hv, h⟩
    rw [e, ← Measure.map_apply hg (hS' _), ← h3, h1 hv]
    exact (ite_eq_left hv).symm
  · have e : K v (N ∩ hits fields l g b A S) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h2] with ω ⟨_, hωv⟩ h
      have := h.2.1; rw [hωv] at this; exact hv this
    rw [e]; exact (ite_eq_right hv).symm

/-- The mean of the chance. -/
theorem mean_hits {X F : Type} [MeasurableSpace X] [MeasurableSpace F] (μ : Measure X) [IsProbabilityMeasure μ] {fields : X → F}
    (hf : Measurable fields) (K : Kernel F X) [IsMarkovKernel K]
    (hK : μ.map (fun ω => (fields ω, ω)) = (μ.map fields).compProd K) {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ v, K v E ∂μ.map fields = μ E := by
  have h : (μ.map fields).compProd K (Prod.snd ⁻¹' E) = μ E := by
    have hm : Measurable fun ω => (fields ω, ω) := hf.prodMk measurable_id
    rw [← hK, Measure.map_apply hm (measurable_snd hE)]; rfl
  rw [← h, Measure.compProd_apply (measurable_snd hE)]
  rfl

end CriticalFK.P1875
