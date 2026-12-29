import LQGMetric.Papers.DFGPS.L2_17CoreSl
import Mathlib.Probability.ProductMeasure

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CriticalFK.P13

/-- A metric Slutsky lemma for a sequence of laws on varying samples. -/
theorem tendsto_laws_of_close {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (r : E → E) (hr : Continuous r)
    (hconv : Tendsto (fun n => (P n).map r) atTop (𝓝 Q))
    (hclose : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => (P n : Measure E) {x | δ ≤ dist x (r x)}) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 Q) := by
  let M : Measure (ℕ → E) := Measure.infinitePi (fun n => (P n : Measure E))
  have : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  have heval (n : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω n) M (P n) :=
    measurePreserving_eval_infinitePi (fun n => (P n : Measure E)) n
  have hint (n : ℕ) (f : E → ℝ) (hf : Measurable f) :
      (∫ ω, f (ω n) ∂M) = ∫ x, f x ∂(P n : Measure E) := by
    rw [← (heval n).map_eq]
    exact (integral_map (heval n).measurable.aemeasurable hf.aestronglyMeasurable).symm
  have h := LQGMetric.DFGPS.L217.tendsto_integral_of_close
    (P := M) (P' := (Q : Measure E))
    (Zn := fun n ω => r (ω n)) (Zh := fun n ω => ω n) (Z := id)
    (fun n => hr.measurable.comp (measurable_pi_apply n))
    (fun n => measurable_pi_apply n) measurable_id
    (fun f => by
      have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f
      have heq (n : ℕ) : (∫ ω, f (r (ω n)) ∂M) =
          ∫ x, f (r x) ∂(P n : Measure E) :=
        hint n (fun x => f (r x)) (f.continuous.measurable.comp hr.measurable)
      simpa only [heq,
        ProbabilityMeasure.toMeasure_map,
        integral_map hr.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
        id_eq] using ht)
    (fun δ hδ => by
      have hm : MeasurableSet {x : E | δ ≤ dist x (r x)} :=
        (isClosed_le continuous_const (continuous_id.dist hr)).measurableSet
      have heq (n : ℕ) : M {ω | δ ≤ dist (ω n) (r (ω n))} =
          (P n : Measure E) {x | δ ≤ dist x (r x)} :=
        (heval n).measure_preimage hm.nullMeasurableSet
      simpa only [heq] using hclose δ hδ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simpa only [hint _ _ f.continuous.measurable, id_eq] using h f

/-- Adjoining a nonnegative coordinate converging in probability to zero. -/
theorem mesh_law_iff {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : ℕ → ProbabilityMeasure (E × ℝ≥0)) (Q : ProbabilityMeasure E) :
    Tendsto P atTop (𝓝 (Q.map (fun x => (x, (0 : ℝ≥0))))) ↔
      Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 Q) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (P n : Measure (E × ℝ≥0)) {x | ε < (x.2 : ℝ)})
          atTop (𝓝 0) := by
  have hi : Continuous (fun x : E => (x, (0 : ℝ≥0))) := by fun_prop
  have hproj : (Q.map (fun x => (x, (0 : ℝ≥0)))).map Prod.fst = Q := by
    apply Subtype.ext
    change ((Q : Measure E).map (fun x => (x, (0 : ℝ≥0)))).map Prod.fst = Q
    rw [Measure.map_map measurable_fst hi.measurable]
    exact Measure.map_id
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [hproj] using
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst
    · intro ε hε
      have hclosed : IsClosed {x : E × ℝ≥0 | ε ≤ (x.2 : ℝ)} :=
        isClosed_le continuous_const (NNReal.continuous_coe.comp continuous_snd)
      have hz : (Q.map (fun x => (x, (0 : ℝ≥0))) : Measure (E × ℝ≥0))
          {x | ε ≤ (x.2 : ℝ)} = 0 := by
        rw [ProbabilityMeasure.map_apply' _ hi.measurable.aemeasurable hclosed.measurableSet]
        simp [Set.preimage, not_le.mpr hε]
      have hc : Tendsto (fun n => (P n : Measure (E × ℝ≥0))
          {x | ε ≤ (x.2 : ℝ)}) atTop (𝓝 0) := by
        apply tendsto_of_le_liminf_of_limsup_le (a := (0 : ℝ≥0∞)) (by positivity)
        simpa only [hz] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hclosed
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) (fun _ => measure_mono (fun x hx => (show ε < (x.2 : ℝ) from hx).le))
  · rintro ⟨h, hm⟩
    let r : E × ℝ≥0 → E × ℝ≥0 := fun x => (x.1, 0)
    have hr : Continuous r := by fun_prop
    apply tendsto_laws_of_close P _ r hr
    · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hi
      have heq (n : ℕ) : ((P n).map Prod.fst).map (fun x => (x, (0 : ℝ≥0))) =
          (P n).map r := by
        apply Subtype.ext
        exact Measure.map_map hi.measurable measurable_fst
      simpa only [heq] using ht
    · intro δ hδ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hm (δ / 2) (by positivity)) (fun _ => bot_le) (fun n => measure_mono ?_)
      intro x hx
      have hd : dist x (r x) = (x.2 : ℝ) := by
        simp [r, Prod.dist_eq, NNReal.dist_eq]
      change δ / 2 < (x.2 : ℝ)
      change δ ≤ dist x (r x) at hx
      rw [hd] at hx
      linarith

#print axioms mesh_law_iff

end CriticalFK.P13
