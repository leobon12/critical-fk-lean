import CriticalFK.P32BrownianRecords
import MoT.Pf.S27_F3j

/-! The right-continuous passage process stays in the Brownian record set. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S27_F3

abbrev Time (x : ℝ≥0 → ℝ) (a : ℝ≥0) : ℝ≥0 := lineTime x a

lemma below_before {x : ℝ≥0 → ℝ} {a : ℝ≥0} {u : ℝ≥0}
    (hu : u < Time x a) : -(a : ℝ) ≤ x u := by
  exact not_lt.1 fun h => (not_le.2 hu) (csInf_le (OrderBot.bddBelow _) h)

/-- A continuous path reaches the passage level exactly. -/
lemma at_level {x : ℝ≥0 → ℝ} (hx : Continuous x) (h0 : x 0 = 0)
    (a : ℝ≥0) (hne : {t | x t < -(a : ℝ)}.Nonempty) :
    x (Time x a) = -(a : ℝ) := by
  apply le_antisymm
  · have hcl : IsClosed {t | x t ≤ -(a : ℝ)} := isClosed_le hx continuous_const
    have hi : Time x a ∈ closure {t | x t < -(a : ℝ)} :=
      csInf_mem_closure hne (OrderBot.bddBelow _)
    exact hcl.closure_subset (closure_mono
      (show {t | x t < -(a : ℝ)} ⊆ {t | x t ≤ -(a : ℝ)} from
        fun t ht => (show x t < -(a : ℝ) from ht).le) hi)
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ Time x a) with ht | ht
    · rw [← ht, h0]
      exact neg_nonpos.2 a.coe_nonneg
    · have : (𝓝[<] Time x a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      exact ge_of_tendsto (hx.continuousWithinAt (s := Iio (Time x a)))
        (eventually_nhdsWithin_of_forall fun u hu => below_before hu)

lemma time_record {x : ℝ≥0 → ℝ} (hx : Continuous x) (h0 : x 0 = 0)
    (a : ℝ≥0) (hne : {t | x t < -(a : ℝ)}.Nonempty) :
    Time x a ∈ recordTimes x := by
  rw [BrownianRecords.mem_recordTimes hx]
  intro u hu
  rcases hu.eq_or_lt with rfl | hu
  · exact le_rfl
  · rw [at_level hx h0 a hne]
    exact below_before hu

lemma range_subset_records {x : ℝ≥0 → ℝ} (hx : Continuous x) (h0 : x 0 = 0)
    (hne : ∀ a : ℝ≥0, {t | x t < -(a : ℝ)}.Nonempty) :
    closure (range (Time x)) ⊆ recordTimes x := by
  refine closure_minimal (range_subset_iff.2 fun a => time_record hx h0 a (hne a))
    isClosed_closure

lemma cadlag_time {x : ℝ≥0 → ℝ}
    (hne : ∀ a : ℝ≥0, {t | x t < -(a : ℝ)}.Nonempty) :
    IsCadlag (fun a => (Time x a : ℝ)) := lineTime_isCadlag hne

lemma monotone_time {x : ℝ≥0 → ℝ}
    (hne : ∀ a : ℝ≥0, {t | x t < -(a : ℝ)}.Nonempty) :
    Monotone (Time x) := fun a b hab => lineTime_mono (hne b) (by exact_mod_cast hab)

lemma zero_time {x : ℝ≥0 → ℝ}
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, x t < 0) : Time x 0 = 0 := by
  apply le_antisymm _ zero_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨t, ht, hx⟩ := hx ε hε
  exact (csInf_le (OrderBot.bddBelow _)
    (show t ∈ {t | x t < -((0 : ℝ≥0) : ℝ)} by simpa using hx)).trans ht

/-- Countable observation gives an a.e. measurable passage time. -/
lemma aemeasurable_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (a : ℝ≥0)
    (hne : ∀ᵐ ω ∂P, {t | X t ω < -(a : ℝ)}.Nonempty) :
    AEMeasurable (fun ω => Time (X · ω) a) P := by
  have hpath : AEMeasurable (fun ω (t : ℚ≥0) => X t ω) P :=
    aemeasurable_pi_iff.2 fun t => hm t
  have hf : Measurable (fun x : ℚ≥0 → ℝ =>
      (⨅ q : ℚ≥0, if x q < -(a : ℝ) then ((q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal) := by
    refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q => ?_)
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply q) measurable_const)
      measurable_const measurable_const
  refine (hf.comp_aemeasurable hpath).congr ?_
  filter_upwards [hc, hne] with ω hc hn
  exact levelTime_eq hc hn

#print axioms range_subset_records
#print axioms aemeasurable_time

end CriticalFK.P32.Passage
