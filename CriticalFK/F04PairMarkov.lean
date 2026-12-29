import CriticalFK.F04Independence
import CriticalFK.F04ProcessFacts

/-! # Independence of the complete future of the raw pair from its complete past. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Markov
open MoT.Lev

lemma scalar_past_future {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsLevy X P)
    (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    IndepFun (fun ω (s : Iic t) => X s ω)
      (fun ω (u : ℝ≥0) => X (t + u) ω - X t ω) P := by
  have h := MoT.S32L6C.indep_past hm hX.zero hX.indep t
  have he : (⨆ s : Iic t, MeasurableSpace.comap (X s) inferInstance) =
      MeasurableSpace.comap (fun ω (s : Iic t) => X s ω) MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun s => by rw [MeasurableSpace.comap_comp]; rfl
  rw [he] at h
  exact h

theorem raw_past_future {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) (t : ℝ≥0) :
    IndepFun (fun w (s : Iic t) => w.val s)
      (fun w (u : ℝ≥0) => w.val (t + u) - w.val t) P := by
  letI := hP.1
  have hmL : ∀ s, Measurable (fun w : CadlagPath => (w.val s).1) := fun s =>
    ((measurable_pi_apply s).comp measurable_subtype_coe).fst
  have hmR : ∀ s, Measurable (fun w : CadlagPath => (w.val s).2) := fun s =>
    ((measurable_pi_apply s).comp measurable_subtype_coe).snd
  let past : (ℝ≥0 → ℝ) → Iic t → ℝ := fun w s => w s
  let future : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun w u => w (t + u) - w t
  have hmp : Measurable past := Measurable.of_eval fun s => measurable_pi_apply (s : ℝ≥0)
  have hmf : Measurable future := Measurable.of_eval fun u =>
    (measurable_pi_apply (t + u)).sub (measurable_pi_apply t)
  have hp := hP.2.2.2.1.comp (hmp.prodMk hmf) (hmp.prodMk hmf)
  have hi := Independence.regroup_independent
    (Measurable.of_eval fun s : Iic t => hmL s)
    (Measurable.of_eval fun u : ℝ≥0 => (hmL (t + u)).sub (hmL t))
    (Measurable.of_eval fun s : Iic t => hmR s)
    (Measurable.of_eval fun u : ℝ≥0 => (hmR (t + u)).sub (hmR t))
    (scalar_past_future hP.2.1 hmL t) (scalar_past_future hP.2.2.1 hmR t) hp
  let mergePast : (Iic t → ℝ) × (Iic t → ℝ) → Iic t → ℝ × ℝ :=
    fun p s => (p.1 s, p.2 s)
  let mergeFuture : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0 → ℝ × ℝ :=
    fun p s => (p.1 s, p.2 s)
  have hmp' : Measurable mergePast := Measurable.of_eval fun s =>
    ((measurable_pi_apply s).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  have hmf' : Measurable mergeFuture := Measurable.of_eval fun s =>
    ((measurable_pi_apply s).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  exact hi.comp hmp' hmf'

theorem raw_increment_filtration {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) :
    IsIncrFilt (augFilt (fun t (w : CadlagPath) => w.val t) P)
      (fun t (w : CadlagPath) => w.val t) P := by
  letI := hP.1
  apply isIncrFilt_augFilt (X := fun t (w : CadlagPath) => w.val t)
    (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)
  intro t
  have he : (⨆ s : Iic t, MeasurableSpace.comap (fun w : CadlagPath => w.val s) inferInstance) =
      MeasurableSpace.comap (fun w : CadlagPath => fun s : Iic t => w.val s)
        MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun s => by rw [MeasurableSpace.comap_comp]; rfl
  rw [he]
  exact raw_past_future hP t

#print axioms raw_past_future
#print axioms raw_increment_filtration

end CriticalFK.F04.Markov
