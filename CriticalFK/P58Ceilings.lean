import CriticalFK.S31StatementsCircles
import CriticalFK.S01StatementsLocal
import IGBlueprint.Lib.N25_2GffLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma diskLaw_probability (z : ℂ) (r : ℝ) : IsProbabilityMeasure (S01.diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero

/-- A smaller radius cutoff gives a strict ceiling at every later log time. -/
theorem ceilings_of_ceiling (h : S01.U2_1_Ceiling) : S31.D1_Ceilings := by
  intro z r hr K hK hKD
  letI := diskLaw_probability z r
  obtain ⟨e, he, hballs, _, hlim⟩ := h z r hr K hK hKD
  obtain ⟨t, ht⟩ := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
    (gt_mem_nhds (show 0 < e / 2 from half_pos he.1)) |>.exists
  let t₀ := max 1 t
  have hexp : Real.exp (-t₀) < e / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right 1 t))).trans_lt ht
  have hsmall : ∀ s ≥ t₀, Real.exp (-s) ∈ Ioo (0 : ℝ) e := by
    intro s hs
    refine ⟨Real.exp_pos _, ?_⟩
    exact ((Real.exp_le_exp.mpr (neg_le_neg hs)).trans_lt hexp).trans (by linarith [he.1])
  refine ⟨t₀, ⟨hr, hK, hKD, le_max_left _ _, ?_⟩, ?_⟩
  · intro x hx
    exact (Metric.closedBall_subset_closedBall (by linarith : 2 * Real.exp (-t₀) ≤ e)).trans
      (hballs x hx)
  · have hshift : Tendsto (fun b : ℝ => b - 1) atTop atTop := by
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [eventually_ge_atTop (a + 1)] with b hb
      linarith
    have hlo := hlim.comp hshift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
    · intro b
      apply measure_mono
      intro g hg x hx s hs
      have hg' := hg x hx (Real.exp (-s)) (hsmall s hs)
      have heq : Real.log (1 / Real.exp (-s)) = s := by
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      simp only [heq] at hg'
      change quantumCircle g x (Real.exp (-s)) < 2 * s + b
      linarith
    · intro b
      exact prob_le_one

end CriticalFK.P58
