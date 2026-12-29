import CriticalFK.P1289Outline
import CriticalFK.P162Adapters
import CriticalFK.I01StatementsCoupling

/-! Borel prefix tests, including absent roots and arbitrary durations. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1289
open I01 P559

theorem measurable_rootPath : Measurable rootPath := by
  have h : Measurable (fun v : Unit ⊕ S12.PrimaryNode =>
      match v with | .inl _ => stepWordPath 0 [] | .inr v => v.2.2.2.2.2.2.1) :=
    measurable_const.sumElim (by fun_prop)
  exact h.comp (measurable_pi_apply [])

theorem measurable_rootDuration : Measurable rootDuration := by
  have h : Measurable (fun v : Unit ⊕ S12.PrimaryNode =>
      match v with | .inl _ => 0 | .inr v => v.2.2.2.2.1) :=
    measurable_const.sumElim (by fun_prop)
  exact h.comp (measurable_pi_apply [])

/-- The stopped increment path retains the endpoint of the tested interval. -/
def stoppedIncrements (t : ℝ≥0) (w : S12.SidePath) : S12.SidePath :=
  ⟨fun s => w (min s t) - w 0, (P162.cadlag_stop w.cadlag t).sub IsCadlag.const⟩

theorem measurable_stoppedIncrements (t : ℝ≥0) : Measurable (stoppedIncrements t) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro s
  exact (GMCTilings.CadlagPath.measurable_eval (min s t)).sub
    (GMCTilings.CadlagPath.measurable_eval 0)

theorem prefixAgree_iff_stopped (T U : S12.PrimaryInput) (t : ℝ≥0) :
    PrefixAgree T U t ↔ stoppedIncrements t (rootPath T) =
      stoppedIncrements t (rootPath U) := by
  constructor
  · intro h
    apply GMCTilings.CadlagPath.ext
    funext s
    exact h _ (min_le_right s t)
  · intro h s hs
    have he := congrArg (fun w : S12.SidePath => w s) h
    simpa only [stoppedIncrements, min_eq_left hs] using he

theorem measurableSet_prefixAgree {X : Type*} [MeasurableSpace X]
    {T U : X → S12.PrimaryInput} (hT : Measurable T) (hU : Measurable U) (t : ℝ≥0) :
    MeasurableSet {x | PrefixAgree (T x) (U x) t} := by
  simp only [prefixAgree_iff_stopped]
  exact measurableSet_eq_fun
    ((measurable_stoppedIncrements t).comp (measurable_rootPath.comp hT))
    ((measurable_stoppedIncrements t).comp (measurable_rootPath.comp hU))

theorem prefixAgree_mono {T U : S12.PrimaryInput} {s t : ℝ≥0}
    (h : PrefixAgree T U t) (hst : s ≤ t) : PrefixAgree T U s :=
  fun r hr => h r (hr.trans hst)

theorem strict_iff_rational (T U : S12.PrimaryInput) (t : ℝ≥0) :
    (∃ s > t, PrefixAgree T U s ∧ (s : ℝ≥0∞) < rootDuration T ∧
      (s : ℝ≥0∞) < rootDuration U) ↔
    ∃ q : ℚ, t < Real.toNNReal q ∧ PrefixAgree T U (Real.toNNReal q) ∧
      (Real.toNNReal q : ℝ≥0∞) < rootDuration T ∧
      (Real.toNNReal q : ℝ≥0∞) < rootDuration U := by
  constructor
  · rintro ⟨s, hts, hp, hT, hU⟩
    obtain ⟨q, htq, hqs⟩ := exists_rat_btwn (show (t : ℝ) < s from hts)
    have hq : 0 ≤ (q : ℝ) := t.coe_nonneg.trans htq.le
    have htq' : t < Real.toNNReal q := Real.lt_toNNReal_iff_coe_lt.2 htq
    have hqs' : Real.toNNReal q < s := by
      rw [Real.toNNReal_lt_iff_lt_coe hq]
      exact hqs
    exact ⟨q, htq', prefixAgree_mono hp hqs'.le,
      lt_trans (ENNReal.coe_lt_coe.mpr hqs') hT,
      lt_trans (ENNReal.coe_lt_coe.mpr hqs') hU⟩
  · rintro ⟨q, hq, hp, hT, hU⟩
    exact ⟨_, hq, hp, hT, hU⟩

theorem measurableSet_strict {X : Type*} [MeasurableSpace X]
    {T U : X → S12.PrimaryInput} (hT : Measurable T) (hU : Measurable U) (t : ℝ≥0) :
    MeasurableSet {x | ∃ s > t, PrefixAgree (T x) (U x) s ∧
      (s : ℝ≥0∞) < rootDuration (T x) ∧ (s : ℝ≥0∞) < rootDuration (U x)} := by
  simp only [strict_iff_rational]
  simp_rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  exact (MeasurableSet.const _).inter ((measurableSet_prefixAgree hT hU _).inter
    ((measurableSet_lt measurable_const (measurable_rootDuration.comp hT)).inter
      (measurableSet_lt measurable_const (measurable_rootDuration.comp hU))))

theorem TestReaders_of : TestReaders := by
  intro c b n
  have hT : Measurable (fun x : BlockJoint c =>
      payloadTree (x.2.1 b).2 (prefixTest n).1 (prefixTest n).2.1) := by
    unfold payloadTree
    fun_prop
  have hU : Measurable (fun x : BlockJoint c => x.2.2.2.2 (some b) (prefixTest n).1) := by
    fun_prop
  refine ⟨measurableSet_strict hT hU _, ?_⟩
  apply measurable_to_bool
  simpa only [jointPrefix, preimage, mem_singleton_iff, decide_eq_true_eq] using
    measurableSet_prefixAgree hT hU (prefixTest n).time

/-- The primary realization gives global finite-reader measurability, rather
than only an almost-everywhere version on its law. -/
theorem finitePrimary_measurable (hf : I01.FiniteFanRealization) {P : ℝ} (hP : 0 < P) :
    Measurable (fun x : PalmSample => finitePrimary x P (pairAreaUnit P)) := by
  have : IsProbabilityMeasure (pairLaw P) := (hf P hP).2.1
  obtain ⟨z, hz⟩ := (hf P hP).2.2.exists
  exact Measurable.of_eval hz.2.1

theorem FiniteReaders_of (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel) :
    FiniteReaders := by
  intro hf Ω _ p F L hp c _ j
  have hstage : Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) :=
    ((hp.1.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd
  have hprimary : Measurable (fun z : Ω × MosaicMarks =>
      finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) :=
    (finitePrimary_measurable hf (hp.1.1.2.1 j).1).comp
      ((hp.1.1.2.1 j).2.1.comp measurable_fst)
  have hblock (b : Fin c.blocks) : Measurable (fun z : Ω × MosaicMarks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) := by
    convert (hr.2 c b (p.scale j) (F j c b) (hp.2.1.1 j c b)).comp hstage using 1
    funext z
    rfl
  have hcut : Measurable (fun z : Ω × MosaicMarks =>
      finiteChartCut c (p.finite j z.1) (p.scale j) z.2) := by
    convert (hc c (p.scale j)).comp hstage using 1
    funext z
    rfl
  unfold finiteJointAt
  exact hprimary.prodMk ((Measurable.of_eval hblock).prodMk hcut)

#print axioms TestReaders_of
#print axioms FiniteReaders_of
end CriticalFK.P1289
