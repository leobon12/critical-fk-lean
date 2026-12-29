import CriticalFK.P191Couple
import MoT.S06P6A

/-! P908: two readouts whose laws agree on a set of large mass are equal with large probability in a suitable coupling. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P908

theorem couple_of_agree {E F G : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F]
    [MeasurableSpace G] [StandardBorelSpace G] {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : E → G} {g : F → G} (hf : Measurable f) (hg : Measurable g) {S : Set G}
    (h : (μ.map f).restrict S = (ν.map g).restrict S) {ε : ℝ} (he : μ.map f Sᶜ ≤ ENNReal.ofReal ε) :
    P191.CoupledUpTo ε μ ν (fun x y => f x = g y) := by
  have p1 : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  obtain ⟨θ, h1, h2, h3, h4⟩ := MoT.S06P6.exists_max_coupling (Kernel.const Unit (μ.map f)) (Kernel.const Unit (ν.map g))
  have h5 : θ () {p | p.1 ≠ p.2} ≤ ENNReal.ofReal ε := by
    refine h4 () _ fun B hB => ?_
    change μ.map f B ≤ ν.map g B + _
    calc μ.map f B ≤ μ.map f (B ∩ S) + μ.map f Sᶜ := by
          refine (measure_mono (fun x hx => ?_)).trans (measure_union_le _ _)
          by_cases hs : x ∈ S
          · exact Or.inl ⟨hx, hs⟩
          · exact Or.inr hs
      _ ≤ ν.map g B + ENNReal.ofReal ε := by
          refine add_le_add ?_ he
          rw [← Measure.restrict_apply hB, h, Measure.restrict_apply hB]
          exact measure_mono inter_subset_left
  obtain ⟨q, q0, q1, q2, q3⟩ := MoT.S06P6.exists_glue hf hg (l := θ ()) (h2 ()) (h3 ())
  refine ⟨q, q0, q1, q2, ?_⟩
  have hm : MeasurableSet {p : G × G | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have : {z : E × F | ¬ f z.1 = g z.2} = Prod.map f g ⁻¹' {p | p.1 ≠ p.2} := rfl
  rw [this, ← Measure.map_apply (hf.prodMap hg) hm, q3]
  exact h5

end CriticalFK.P908
#print axioms CriticalFK.P908.couple_of_agree
