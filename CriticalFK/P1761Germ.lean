import CriticalFK.P1761Assemble
import CriticalFK.P1604Window
import CriticalFK.P1545Main

/-! P1761: `FieldGerm`. In a small ball around z ≠ 0, 1 the two fields of the free sphere are dominated by the ordinary pair:
`P1604.window_ac` (windows without marks), `P342.U8_2_localclass_of` (prototype and ordinary pair), `P1545` (restriction). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01

theorem real_eq : P701.freeRealLaw = P1604.real := by
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 := (P11.measurable_localField 2).comp continuous_fst.measurable
  unfold P701.freeRealLaw P701.unitRealLaw P1604.real
  have h := Measure.map_prod_map (ST2.Pcrit : Measure ST2.State) (gaussianReal 0 1) hq measurable_id
  rw [Measure.map_id] at h
  rw [h, Measure.map_map Lib.N25_2.measurable_shiftMap (hq.prodMap measurable_id)]
  rfl

theorem germ_window_ac {z : ℂ} {n : ℕ} (hK : MarkFree (closure (points (win z n)))) :
    (P701.freeRealLaw.prod S10.auxiliaryLaw).map (P555.pairRestriction z n) ≪
      P555.ordinaryReference.map (P555.pairRestriction z n) := by
  obtain ⟨R, hR⟩ := hK.1.isBounded.subset_ball 0
  have hne : (points (win z n)).Nonempty := ⟨z, Metric.mem_ball_self (by positivity)⟩
  have h1 := P1604.window_ac hK hR
  have h2 := (P342.U8_2_localclass_of (win z n) R (unitTest (win z n)) hK.1 hR (Lib.N25_2Pin.mass_unitTest hne)).2.2.1
  rw [real_eq, P1545.reference_restrict]
  exact (h1.trans h2).trans ((P1545.ordinary_restrict _ _).prod Measure.AbsolutelyContinuous.rfl)

theorem mark_free {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ∃ N, ∀ n ≥ N, MarkFree (closure (points (win z n))) := by
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := (hlim.eventually (gt_mem_nhds (dist_pos.2 h0))).and (hlim.eventually (gt_mem_nhds (dist_pos.2 h1)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun n hn => ?_⟩
  have hs : closure (points (win z n)) ⊆ Metric.closedBall z (1 / ((n : ℝ) + 1)) := Metric.closure_ball_subset_closedBall
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs, fun h => ?_, fun h => ?_⟩
  · have := Metric.mem_closedBall'.1 (hs h)
    exact absurd (hN n hn).1 (not_lt.2 this)
  · have := Metric.mem_closedBall'.1 (hs h)
    exact absurd (hN n hn).2 (not_lt.2 this)

theorem domination {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    P555.LocalDomination (P701.freeRealLaw.prod S10.auxiliaryLaw) P555.ordinaryReference z := by
  obtain ⟨N, hN⟩ := mark_free h0 h1
  let P := P701.freeRealLaw.prod S10.auxiliaryLaw
  refine ⟨fun n => if N ≤ n then P else 0, fun n m h => ?_, fun n => ?_, fun A _ => ?_, fun n => ?_⟩
  · by_cases hn : N ≤ n
    · simp only [ite_eq_left hn, ite_eq_left (hn.trans h)]; exact le_rfl
    · simp only [ite_eq_right hn]; exact Measure.zero_le _
  · by_cases hn : N ≤ n
    · simp only [ite_eq_left hn]; exact le_rfl
    · simp only [ite_eq_right hn]; exact Measure.zero_le _
  · refine le_antisymm (le_iSup_of_le N (by simp only [ite_eq_left (le_refl N)]; exact le_rfl)) (iSup_le fun n => ?_)
    by_cases hn : N ≤ n
    · simp only [ite_eq_left hn]; exact le_rfl
    · simp only [ite_eq_right hn, Measure.coe_zero, Pi.zero_apply]; exact zero_le
  · by_cases hn : N ≤ n
    · simp only [ite_eq_left hn]; exact germ_window_ac (hN n hn)
    · simp only [ite_eq_right hn, Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _

/-- **The germ of the fields.** -/
theorem fieldGerm : FieldGerm := by
  have h (w : ℂ) : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ w := by
    simp [ae_iff]
  filter_upwards [h 0, h 1] with z h0 h1
  exact domination h0 h1

end CriticalFK.P1761
#print axioms CriticalFK.P1761.fieldGerm
