import CriticalFK.P1398Lift
import CriticalFK.P1398Ref
import CriticalFK.P1398Count

/-! P1398: the four main offsets cost only a bounded entropy on average over the levels
(second piece of the plan for L10.14, pp. 187-189). No hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1398
open I01 P577

lemma log_total {h b N C D : ℝ} (d k : ℕ) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    Real.log (Real.exp (h * N) * (3 * Real.exp ((b - 1) * N)) ^ d * C * (1+D)^k) =
      h * N + d * (Real.log 3 + (b-1) * N) + Real.log C + k * Real.log (1+D) := by
  have h1 : (0:ℝ) < 1 + D := by linarith
  have h2 : (0:ℝ) < C := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_exp]

theorem Gap2_of : CriticalFK.P577.Gap2 := by
  intro c buffers s interval _ hs hf e a he
  obtain ⟨m,D,C,hm,hD,hC,hcost⟩ := class_cost hs hf he.1 he.2.1 a
  obtain ⟨κ,hκ,hcount⟩ := level_count hs
  have hb1 : 0 ≤ c.exponents.b - 1 := by linarith [(P398.valid_facts hs.1).2.1]
  have hB : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hlC := Real.log_nonneg hC
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set V := Real.log (1+D) with hV
  have hV0 : 0 ≤ V := Real.log_nonneg (by linarith)
  set U := 1 + c.failureExponent + c.moment * (Real.log 3 + (c.exponents.b - 1)) + Real.log C with hU
  have hU0 : 0 ≤ U := by positivity
  refine ⟨ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (m * U / κ + V), by finiteness, ?_⟩
  filter_upwards [hcost, hcount] with n h1 h2
  obtain ⟨hN,hL⟩ := h2
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  have h3 := offsets_cost (S20.logLevels c (s n)) (levelLaw c buffers s interval e a n)
    (fun i => referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i))
    (fun i => boxLaw e (levelTime c (s n) i) (levelPerimeter c (s n) i)) (lvlBox c (s n) e)
    (fun i _ => (Measure.restrict_le_self univ).trans (liftedRecords_le_one hf e a n i))
    (fun i _ => by
      have := referenceRecord_probability e (levelTime c (s n) i) (levelPerimeter c (s n) i)
      exact prob_le_one)
    (fun i => inferInstance) (fun i => by rw [lvlBox, boxCard_eq]; omega)
    (fun i _ k o => ref_split e _ _ k o)
    (fun i _ o h => by
      rw [levelLaw, Measure.restrict_apply .of_discrete] at h
      obtain ⟨R,rfl,hR⟩ := nonempty_of_measure_ne_zero h
      exact box_singleton e _ _ fun j b => regular_box hR j b)
  refine h3.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  refine average_classes (S20.logLevels c (s n)) hm (levelCost c buffers s interval e a n)
    hU0 hV0 hκ hN' hL fun S hSL hS => (h1 S hSL hS).trans ?_
  rw [log_total _ _ hC hD, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hV, hU]
  have e1 : (1:ℝ) ≤ 1 * (s n).N := by linarith
  have e2 : Real.log C ≤ Real.log C * (s n).N := le_mul_of_one_le_right hlC hN'
  have e3 : (c.moment : ℝ) * Real.log 3 ≤ c.moment * Real.log 3 * (s n).N :=
    le_mul_of_one_le_right (by positivity) hN'
  nlinarith

#print axioms Gap2_of

end CriticalFK.P1398
