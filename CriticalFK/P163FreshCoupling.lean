import CriticalFK.P163FreshLaws

/-! Finite fresh iteration with exact, unmodified sequential marginals. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma measurableSet_freshMarked {P : ℕ → ℝ} (hP : ∀ n, 1 < P n)
    (b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths)
    (hb : ∀ n i, Measurable (b n i)) (k : ℕ) :
    MeasurableSet {x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) |
      ∀ i < k, MarkedPreterminal P (fun n => b n i (x.1 n)) (fun n => x.1 n i) (x.2 i)} := by
  have := countable_lengths
  have he : {x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) |
      ∀ i < k, MarkedPreterminal P (fun n => b n i (x.1 n)) (fun n => x.1 n i) (x.2 i)} =
      {x | ∀ i < k, ∀ τ, ∀ᶠ n in atTop,
        singleRel τ (P n) (b n i (x.1 n)) (x.1 n i) (singleCell τ (x.2 i))} := by
    ext x; simp only [singleRel_iff hP]
  rw [he]
  simp only [eventually_atTop, setOf_forall, setOf_exists]
  refine .iInter fun i => .iInter fun _ => .iInter fun τ => .iUnion fun N => .iInter fun n =>
    .iInter fun _ => ?_
  have hr : MeasurableSet {q : (SideLengths × ℕ) × PeelingSequence |
      singleRel τ (P n) q.1.1 q.2 q.1.2} := by
    have : Measurable fun q : (SideLengths × ℕ) × PeelingSequence =>
        singleRel τ (P n) q.1.1 q.2 q.1.2 :=
      measurable_from_prod_countable_right fun q =>
        measurableSet_setOfPred.1 (measurableSet_singleRel τ (P n) q.1 q.2)
    exact measurableSet_setOfPred.2 this
  have hx : Measurable fun x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) => x.1 n :=
    (measurable_pi_apply n).comp measurable_fst
  exact hr.preimage ((((hb n i).comp hx).prodMk ((measurable_singleCell τ).comp
    ((measurable_pi_apply i).comp measurable_snd))).prodMk ((measurable_pi_apply i).comp hx))

theorem fresh_finite_of (h1 : S07.L5_1) (h2 : S08.L5_10b)
    (H : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) : FreshFiniteCoupling := by
  have := countable_step
  have := countable_lengths
  intro P b z hs k
  have hPast : P166.Past P b z := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have he := fresh_laws_eq h1 h2 H hs
  have hsteps := fresh_steps h1 h2 hs k (fun j _ => he j)
  obtain ⟨ι, hι, μ, hμ, hw, hv, hm⟩ := P166.coupling (routeSys h1 h2)
    (routeSys_approx h1 h2 H) (fun _ => none) emptyCorner hPast hsteps
  let F : ((ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath)) →
      (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) :=
    fun x => (fun n => P166.trunc (fun _ => none) k (x.1 n), P166.trunc emptyCorner k x.2)
  have hF : Measurable F := (Measurable.of_eval fun n => (P166.measurable_trunc _ _).comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk
      ((P166.measurable_trunc _ _).comp measurable_snd)
  refine ⟨ι, hι, μ.map F, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hp : Measurable (fun x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) => x.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hp hF]
    exact hw n k
  · rw [Measure.map_map measurable_snd hF]
    exact (hv k).trans (he k)
  · apply (ae_map_iff hF.aemeasurable (measurableSet_freshMarked
      (fun n => fresh_scales hs (ι n)) (fun n => b (ι n)) (fun n i => hs.2.2.1 (ι n) i) k)).2
    filter_upwards [hm] with x hx i hi
    have hh := (routeSys_marked h1 h2 (fun n => fresh_scales hs (ι n))).1
      (hx i (by exact_mod_cast hi))
    have hb : ∀ n, b (ι n) i (P166.trunc (fun _ => none) k (x.1 n)) = b (ι n) i (x.1 n) := by
      intro n
      apply hs.1 (ι n) i
      intro j hj
      exact P166.trunc_apply _ (hj.trans hi) _
    simpa only [F, Function.comp_apply, P166.trunc_apply _ hi, hb] using hh

#print axioms fresh_finite_of
end CriticalFK.P163
