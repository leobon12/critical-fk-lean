import CriticalFK.P1975Defs
import CriticalFK.P1943
import CriticalFK.P228Geometry
import CriticalFK.P105Cuts

/-! P1975: almost surely the ray to a uniform target is a good cut (`P228.Start`), and no jump ends exactly at a second uniform target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open P1854 S07
open P1943 (height)

/-! ### Dips at the start -/

theorem dips_meas (a : S07.Side) : MeasurableSet {v : CornerPath | ∀ T : ℝ≥0, 0 < T → ∃ t < T, sidePath v a t < sidePath v a 0} := by
  have e : {v : CornerPath | ∀ T : ℝ≥0, 0 < T → ∃ t < T, sidePath v a t < sidePath v a 0} =
      ⋂ n : ℕ, ⋃ k : ℕ, {v | TopologicalSpace.denseSeq ℝ≥0 k < 1 / ((n : ℝ≥0) + 1) ∧ sidePath v a (TopologicalSpace.denseSeq ℝ≥0 k) < sidePath v a 0} := by
    ext v
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h n
      obtain ⟨t, h1, h2⟩ := h (1 / ((n : ℝ≥0) + 1)) (by positivity)
      have c1 : ContinuousWithinAt (sidePath v a) (Ioi t) t := (P142.cadlag_side v a).isRightContinuous t
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (c1.tendsto.eventually_lt_const h2)
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := t) (b := min u (1 / ((n : ℝ≥0) + 1))))
        (nonempty_Ioo.2 (lt_min hu h1))
      exact ⟨k, hk.2.trans_le (min_le_right _ _), hsub ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩⟩
    · intro h T hT
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hT
      obtain ⟨k, h1, h2⟩ := h n
      exact ⟨_, h1.trans hn, h2⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  by_cases h : TopologicalSpace.denseSeq ℝ≥0 k < 1 / ((n : ℝ≥0) + 1)
  · simp only [h, true_and]
    exact measurableSet_lt (P142.measurable_side a _) (P142.measurable_side a _)
  · simp only [h, false_and, ofPred_false, MeasurableSet.empty]

theorem dips_ae : ∀ᵐ v ∂uniformSplitLaw 1, P228.DipsAtStart v := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have h : ∀ a, ∀ᵐ v ∂uniformSplitLaw 1, ∀ T : ℝ≥0, 0 < T → ∃ t < T, sidePath v a t < sidePath v a 0 := fun a => by
    unfold uniformSplitLaw
    refine P105.ae_bind_of hk.aemeasurable (dips_meas a) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_))
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    exact (P228.ae_dips P149.L5_1_of hz).mono fun v hv => hv a
  filter_upwards [h .left, h .right] with v h1 h2 a
  cases a
  exacts [h1, h2]

/-! ### The ray to a uniform target -/

theorem start_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
    (h10 : S44.P5_3_mixed) (h12 : S09.LabelInput_critical) (h13 : S44.Q16_source) (hJ : S44.R_jumpNodes) :
    ∀ᵐ w ∂P650.law, Cutting w.1.1 w.1.2.2 w.1.2.1 := by
  obtain ⟨hp, hl⟩ := P1943.path_law h1 h2 h3 h4 h5
  have k0 := dips_ae
  rw [← hl] at k0
  have hR := P650.ae_always (P475.always_reg P201.U6_1a_new P460.Q13_trunk_of h6 h2 P463.Q13_transport_of
    (P460.Q13_loops_of P201.U6_1a_new) h1 h4)
  filter_upwards [ae_of_ae_map hp k0, P650.pres_inp.quasiMeasurePreserving.ae (P1943.aim_ae h1 h2 h3 h4 h5 h10 hJ),
    P650.explored_ae h1 h10 h12 h13 hp, P650.disk_ae P1943.disks_ok, P650.frac_ae, hR] with w a b c d e f
  refine ⟨⟨b.good.marks, b.good.sound.fin.fair.1, b.good.sound.fin.fair.2, c.labels.1, c.labels.2.1, c.polar, c.simple, c.jumps, c.matched,
    fun a => ?_, fun n x hx => ?_⟩, P1943.parent_of d.1 d.2 e, fun a => ?_, a⟩
  · have h := continuousOn_iff_continuous_domRestrict.1 (c.labels.2.2.2 a).2
    exact h.congr fun r => by
      dsimp only [Set.domRestrict, S09.branchPoint]
      split_ifs with hr
      · rfl
      · exact (hr r.property).elim
  · have P := P1718.piece_of f (m := n) (c := x) hx
    have e1 : ((x.disk.1.2.2 : Measure ℂ) univ).toReal = x.perimeter := by rw [P.len.2.1, ENNReal.toReal_ofReal P.per.le]
    rw [e1]; exact P.len
  · exact congrArg (coordinate a) c.start

/-! ### No jump ends at the second target -/

theorem strict_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) :
    ∀ᵐ x ∂P650.law.prod unif, ∀ n j, jumpEnumeration (P650.path x.1) n = some j → (∀ a t, 0 ≤ sidePath (P650.path x.1) a t) →
      height (sidePath (P650.path x.1) .left 0) x.2 j.2 ≠ S48.lowest (P650.path x.1) j.2 j.1 := by
  obtain ⟨hp, hl⟩ := P1943.path_law h1 h2 h3 h4 h5
  have hu : IsProbabilityMeasure (uniformSplitLaw 1) := by rw [← hl]; exact (Measure.isProbabilityMeasure_map_iff hp).2 inferInstance
  have he : ∀ n, Measurable fun v : CornerPath => P912.ends v (P660.jumpAt v n).1 (decide ((P660.jumpAt v n).2 = .left)) := fun n => by
    have hj := P660.measurable_jumpAt n
    have hb : Measurable fun v : CornerPath => decide ((P660.jumpAt v n).2 = .left) :=
      (show Measurable fun a : S07.Side => decide (a = .left) from fun _ _ => trivial).comp hj.snd
    exact P912.measurable_varying (f := fun (v : CornerPath) l => P912.ends v (P660.jumpAt v n).1 l)
      (fun l => (P912.measurable_ends l).comp (measurable_id.prodMk hj.fst)) hb
  have ne : ∀ F : CornerPath → ℝ, Measurable F → ∀ᵐ y ∂(uniformSplitLaw 1).prod unif, y.2 ≠ F y.1 := fun F mF => by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd (mF.comp measurable_fst)).compl).2 (Eventually.of_forall fun v => ?_)
    exact ae_restrict_of_ae (Measure.ae_ne volume (F v))
  have key := P1943.ae_pull hp hl (σ := unif) (P := fun v p => ∀ n, p ≠ (P912.ends v (P660.jumpAt v n).1 (decide ((P660.jumpAt v n).2 = .left))).1 ∧
      p ≠ (P912.ends v (P660.jumpAt v n).1 (decide ((P660.jumpAt v n).2 = .left))).2.1)
    (ae_all_iff.2 fun n => (ne _ (he n).fst).and (ne _ (he n).snd.fst))
  filter_upwards [key] with x hx n j hj h0 e
  have ht : 0 < j.1 := (((P142.isJumpEnumeration.2 (P650.path x.1)).1 j).2 ⟨_, hj⟩).1
  obtain ⟨k1, k2⟩ := hx n
  have ej : P660.jumpAt (P650.path x.1) n = j := by unfold P660.jumpAt; rw [hj]; rfl
  rw [ej] at k1 k2
  rw [P912.lowest_eq h0 _ ht] at e
  obtain ⟨t, a⟩ := j
  cases a
  · simp only [P912.ends, decide_true, ite_true] at k1
    simp only [height] at e
    exact k1 (by linarith)
  · simp only [P912.ends, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false] at k2
    simp only [height] at e
    exact k2 (by linarith)

end CriticalFK.P1975
