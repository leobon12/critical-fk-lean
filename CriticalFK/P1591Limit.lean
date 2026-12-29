import CriticalFK.P1591Prob

/-! P1591, part 7: the jumps after a small time carry almost all of the area. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04

/-- The jumps of the path after the time `t`. -/
def lateJumps (t : ℝ≥0) (v : CornerPath) : {j // IsJump v j ∧ t < j.1} ≃ {j // IsJump (rest t v) j ∧ True} where
  toFun j := ⟨(j.1.1 - t, j.1.2), by
    have h0 : 0 < j.1.1 - t := tsub_pos_of_lt j.2.2
    have e : t + (j.1.1 - t) = j.1.1 := add_tsub_cancel_of_le j.2.2.le
    refine ⟨⟨h0, ?_, ?_⟩, trivial⟩
    · change ((j.1.1 - t : ℝ≥0) : ℝ≥0∞) < v.1 - t
      rw [lt_tsub_iff_left, ← ENNReal.coe_add, e]; exact j.2.1.2.1
    · change sideJump (rest t v) j.1.2 (j.1.1 - t) ≠ 0
      rw [rest_jump h0, e]; exact j.2.1.2.2⟩
  invFun j := ⟨(t + j.1.1, j.1.2), by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact lt_of_lt_of_le j.2.1.1 le_add_self
    · change ((t + j.1.1 : ℝ≥0) : ℝ≥0∞) < v.1
      rw [ENNReal.coe_add]; exact lt_tsub_iff_left.1 j.2.1.2.1
    · change sideJump v j.1.2 (t + j.1.1) ≠ 0
      rw [← rest_jump j.2.1.1]; exact j.2.1.2.2
    · exact lt_add_of_pos_right t j.2.1.1⟩
  left_inv j := Subtype.ext (Prod.ext (add_tsub_cancel_of_le j.2.2.le) rfl)
  right_inv j := Subtype.ext (Prod.ext (add_tsub_cancel_left t j.1.1) rfl)

theorem prob_rest (t : ℝ≥0) (v : CornerPath) (c : ℝ≥0∞) : prob c (rest t v) = chance P1193.areaLaw (wt v fun j => t < j.1) c := by
  have h := over_jumps (ρ := P1193.areaLaw) (lateJumps t v) one_pos (fun j => ?_) c
  · rw [one_pow, ENNReal.ofReal_one, div_one] at h
    exact h
  · have h0 : 0 < j.1.1 - t := tsub_pos_of_lt j.2.2
    have e : t + (j.1.1 - t) = j.1.1 := add_tsub_cancel_of_le j.2.2.le
    change |sideJump (rest t v) j.1.2 (j.1.1 - t)| = _
    rw [rest_jump h0, e, one_mul]

/-- Times which decrease to 0. -/
def tick (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) + 1)⁻¹

theorem tick_pos (k : ℕ) : 0 < tick k := by unfold tick; positivity
theorem tick_anti : Antitone tick := fun a b h => by
  unfold tick; gcongr
theorem tick_zero : Tendsto tick atTop (𝓝 0) := by
  refine NNReal.tendsto_coe.1 ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_)
  simp [tick]

/-- The chances increase to the chance for the whole path. -/
theorem prob_tendsto (v : CornerPath) (c : ℝ≥0∞) : Tendsto (fun k => prob c (rest (tick k) v)) atTop (𝓝 (prob c v)) := by
  simp only [prob_rest]
  have hw : ∀ k n, wt v (fun j => tick k < j.1) n ≤ wt v (fun _ => True) n := fun k n => by
    unfold wt; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.imp fun j hj => ⟨hj.1, trivial⟩) h2
    · exact zero_le
    · exact le_rfl
  have hm : ∀ k l, k ≤ l → ∀ n, wt v (fun j => tick k < j.1) n ≤ wt v (fun j => tick l < j.1) n := fun k l hkl n => by
    unfold wt; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.imp fun j hj => ⟨hj.1, (tick_anti hkl).trans_lt hj.2⟩) h2
    · exact zero_le
    · exact le_rfl
  have he : ∀ n, ∀ᶠ k in atTop, wt v (fun j => tick k < j.1) n = wt v (fun _ => True) n := fun n => by
    by_cases h : ∃ j, jumpEnumeration v n = some j
    · obtain ⟨j, hj⟩ := h
      have h0 : 0 < j.1 := (((P142.isJumpEnumeration.2 v).1 j).2 ⟨n, hj⟩).1
      filter_upwards [tick_zero.eventually (gt_mem_nhds h0)] with k hk
      unfold wt
      rw [ite_eq_left ⟨j, hj, hk⟩, ite_eq_left ⟨j, hj, trivial⟩]
    · refine .of_forall fun k => ?_
      unfold wt
      rw [ite_eq_right fun ⟨j, hj, _⟩ => h ⟨j, hj⟩, ite_eq_right fun ⟨j, hj, _⟩ => h ⟨j, hj⟩]
  let S : ℕ → Set (ℕ → ℝ≥0∞) := fun k => {A | c < ∑' n, wt v (fun j => tick k < j.1) n * A n}
  have hS : Monotone S := fun k l hkl A (hA : c < _) => hA.trans_le (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (hm k l hkl n) _)
  have hU : {A : ℕ → ℝ≥0∞ | c < ∑' n, wt v (fun _ => True) n * A n} = ⋃ k, S k := by
    ext A
    rw [mem_iUnion]
    refine ⟨fun hA => ?_, fun ⟨k, hk⟩ => lt_of_lt_of_le (show c < _ from hk) (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (hw k n) _)⟩
    have hA' : c < ∑' n, wt v (fun _ => True) n * A n := hA
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hA'
    obtain ⟨F, hF⟩ := hA'
    obtain ⟨k, hk⟩ := ((F.eventually_all).2 fun n _ => he n).exists
    refine ⟨k, hF.trans_le ?_⟩
    rw [Finset.sum_congr rfl fun n hn => by rw [← hk n hn]]
    exact ENNReal.sum_le_tsum F
  have h := tendsto_measure_iUnion_atTop (μ := Measure.infinitePi fun _ : ℕ => P1193.areaLaw) hS
  rw [← hU] at h
  exact h

/-- **The split at a small time replaces the split at the start.** -/
theorem above_limit {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (c : ℝ≥0∞) :
    Tendsto (fun k => ∫⁻ v in {v | (tick k : ℝ≥0∞) < v.1}, above c (v.2.val (tick k)) ∂cornerLaw z) atTop (𝓝 (above c z)) := by
  have := (corner_spec hz).1
  have e : ∀ k, ∫⁻ v in {v | (tick k : ℝ≥0∞) < v.1}, above c (v.2.val (tick k)) ∂cornerLaw z =
      ∫⁻ v, {v : CornerPath | (tick k : ℝ≥0∞) < v.1}.indicator (fun v => prob c (rest (tick k) v)) v ∂cornerLaw z := fun k => by
    have mk : Measurable fun v : CornerPath => cornerLaw (v.2.val (tick k)) :=
      corner_measurable.comp ((measurable_pi_apply (tick k)).comp (measurable_subtype_coe.comp measurable_snd))
    have h := congrArg (fun m : Measure CornerPath => ∫⁻ v, prob c v ∂m) (markov hz (tick k))
    beta_reduce at h
    rw [lintegral_map (prob_measurable c) (measurable_rest _), Measure.lintegral_bind mk.aemeasurable (prob_measurable c).aemeasurable] at h
    rw [lintegral_indicator (live_meas _)]
    exact h.symm
  simp only [e]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun k => ((prob_measurable c).comp (measurable_rest _)).indicator (live_meas _))
    (fun k => .of_forall fun v => ?_) (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
  · exact (indicator_le_self _ _ v).trans (prob_le _ _)
  · filter_upwards [(corner_spec hz).2.2.1] with v hv
    refine (prob_tendsto v c).congr' ?_
    have h1 : Tendsto (fun k => (tick k : ℝ≥0∞)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_coe.2 tick_zero; rwa [ENNReal.coe_zero] at this
    filter_upwards [h1.eventually (gt_mem_nhds hv.2.1)] with k hk
    exact (indicator_of_mem (show v ∈ {v : CornerPath | (tick k : ℝ≥0∞) < v.1} from hk) (fun v => prob c (rest (tick k) v))).symm

/-- The path starts continuously. -/
theorem start_tendsto (v : CornerPath) : Tendsto (fun k => v.2.val (tick k)) atTop (𝓝 (v.2.val 0)) := by
  refine (v.2.2.isRightContinuous 0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tick_zero, .of_forall fun k => tick_pos k⟩)

end CriticalFK.P1591
