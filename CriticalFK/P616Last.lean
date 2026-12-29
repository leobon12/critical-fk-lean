import CriticalFK.P616Centre

/-! P616: the last passage time `lastTime` is measurable, for continuous deficits which tend to infinity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P616
open CriticalFK.S49

/-- Paths which start at 0, are continuous and tend to infinity on the outer side. -/
def Up (w : Paths) : Prop := Continuous (deficit w) ∧ deficit w 0 = 0 ∧ Tendsto (deficit w) atTop atTop

variable {w : Paths} {M : ℝ}

theorem Up.bdd (h : Up w) (M : ℝ) : BddAbove {t | 0 ≤ t ∧ deficit w t ≤ M} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.2.2.eventually_gt_atTop M)
  exact ⟨N, fun t ht => not_lt.1 fun hl => absurd (hN t hl.le) (not_lt.2 ht.2)⟩

theorem Up.mem (h : Up w) (hM : 0 ≤ M) : 0 ≤ lastTime w M ∧ deficit w (lastTime w M) ≤ M := by
  have hc : IsClosed {t | 0 ≤ t ∧ deficit w t ≤ M} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le h.1 continuous_const)
  exact hc.csSup_mem ⟨0, le_rfl, h.2.1.le.trans hM⟩ (h.bdd M)

theorem Up.after (h : Up w) (hM : 0 ≤ M) {t : ℝ} (ht : lastTime w M < t) : M < deficit w t := by
  by_contra hn
  exact absurd (le_csSup (h.bdd M) ⟨(h.mem hM).1.trans ht.le, not_lt.1 hn⟩) (not_le.2 ht)

/-- `c ≤ lastTime` through the values at rational times. -/
theorem Up.le_iff (h : Up w) (hM : 0 ≤ M) {c : ℝ} (hc : 0 < c) :
    c ≤ lastTime w M ↔ ∀ n : ℕ, ∃ q : ℚ, c < q ∧ deficit w q < M + 1 / ((n : ℝ) + 1) := by
  constructor
  · intro hl n
    have h1 : deficit w (lastTime w M) < M + 1 / ((n : ℝ) + 1) := lt_add_of_le_of_pos (h.mem hM).2 (by positivity)
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 (h.1.continuousAt.eventually (gt_mem_nhds h1))
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn (lt_add_of_pos_right (lastTime w M) he)
    refine ⟨q, hl.trans_lt h2, hb ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 h2)]; linarith
  · intro H
    by_contra hn
    rw [not_le] at hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.2.2.eventually_gt_atTop (M + 1))
    have hne : (Icc c (max c N)).Nonempty := ⟨c, le_rfl, le_max_left _ _⟩
    obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn hne h.1.continuousOn
    have h1 : M < deficit w s := h.after hM (hn.trans_le hs.1)
    obtain ⟨n, hn2⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    obtain ⟨q, h2, h3⟩ := H n
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    rcases le_total (q : ℝ) (max c N) with hq | hq
    · have := hm ⟨h2.le, hq⟩
      simp only [mem_setOf_eq] at this
      linarith
    · have := hN q ((le_max_right _ _).trans hq)
      linarith

theorem deficit_meas (t : ℝ) : Measurable fun w : Paths => deficit w t := by
  have h : ∀ s : ℝ≥0, Measurable fun b : S01.VectorPath => MoT.condPos 1 0 b s := fun s => by
    unfold MoT.condPos; fun_prop
  unfold deficit S01.radialDeficit
  split_ifs
  · exact (h _).comp measurable_fst
  · exact (h _).comp measurable_snd

/-- A measurable version on good paths and nonnegative heights. -/
theorem lastTime_meas {G : Set Paths} (hG : ∀ w ∈ G, Up w) :
    Measurable fun p : (G ×ˢ Ici (0 : ℝ) : Set (Paths × ℝ)) => lastTime p.1.1 p.1.2 := by
  refine measurable_of_Ici fun c => ?_
  rcases le_or_gt c 0 with hc | hc
  · have : (fun p : (G ×ˢ Ici (0 : ℝ) : Set (Paths × ℝ)) => lastTime p.1.1 p.1.2) ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun p => hc.trans ((hG _ p.2.1).mem p.2.2).1
    rw [this]; exact MeasurableSet.univ
  · have : (fun p : (G ×ˢ Ici (0 : ℝ) : Set (Paths × ℝ)) => lastTime p.1.1 p.1.2) ⁻¹' Ici c =
        ⋂ n : ℕ, ⋃ q : ℚ, {p | c < q ∧ deficit p.1.1 q < p.1.2 + 1 / ((n : ℝ) + 1)} := by
      ext p
      simp only [mem_preimage, mem_Ici, mem_iInter, mem_iUnion, mem_setOf_eq]
      exact (hG _ p.2.1).le_iff p.2.2 hc
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
    by_cases hq : c < q
    · simp only [hq, true_and]
      exact measurableSet_lt ((deficit_meas q).comp (measurable_fst.comp measurable_subtype_coe))
        ((measurable_snd.comp measurable_subtype_coe).add_const _)
    · simp only [hq, false_and, setOf_false]; exact MeasurableSet.empty

end CriticalFK.P616
