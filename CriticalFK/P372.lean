import CriticalFK.P372Circuit
import CriticalFK.P372Lower
import CriticalFK.P372Record

/-! P372. The three general statements of Section 9: measurable budgets, strict retests,
regularization. None of them has a hypothesis. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

theorem exists_radii {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ q : Radii, Real.exp q.a = x ∧ Real.exp q.b = y := by
  have h := Real.log_lt_log hx hxy
  exact ⟨⟨Real.log x, Real.log x + (Real.log y - Real.log x) / 3,
    Real.log y - (Real.log y - Real.log x) / 3, Real.log y, by linarith, by linarith,
    by linarith⟩, Real.exp_log hx, Real.exp_log (hx.trans hxy)⟩

theorem measurable_normalizedWinding {Ω : Type*} [MeasurableSpace Ω] {O : Window}
    {W : ℕ → Type*} {E : PassageData Ω O W} (hE : MeasurableReader E) (g : S15.ShellGeometry)
    (s : S15.Shell) (j : ℕ) : Measurable (normalizedWinding E g s j) :=
  (measurable_windingCost hE j g s).div_const _

theorem measurable_normalizedTraversal {Ω : Type*} [MeasurableSpace Ω] {O : Window}
    {W : ℕ → Type*} {E : PassageData Ω O W} (hE : MeasurableReader E) (g : S15.ShellGeometry)
    (s : S15.Shell) (j : ℕ) : Measurable (normalizedTraversal E g s j) :=
  (measurable_traversalCost hE j g s).div_const _

/-- U9.retest. No hypotheses. -/
theorem U9_retest_of : S17.U9_retest := by
  intro Ω _ _ O W μ hμ E D g s hpos hread hE hD hb hreg η hη hη1
  obtain ⟨hr0, hrR⟩ := band_pos hb
  obtain ⟨q, hqa, hqb⟩ := exists_radii hr0 hrR
  have hO : ∀ w, Real.exp q.a < dist w s.center → dist w s.center < Real.exp q.b →
      w ∈ (O : Set ℂ) := fun w _ h => hb.2.2.2 (Metric.mem_closedBall.2 (by
    rw [hqb] at h
    exact h.le.trans (mul_le_mul_of_nonneg_right hb.1.2.2.2.1.le hb.2.1.le)))
  -- the two reference cutoffs
  obtain ⟨M, hM⟩ := exists_large (μ := μ)
    (A := fun n : ℕ => {ω | RefBound s.center q (D ω) ((n : ℝ) + 1)})
    (fun m n hmn ω h => RefBound.mono h (by have := (Nat.cast_le (α := ℝ)).2 hmn; linarith))
    (by filter_upwards [hreg] with ω hω
        obtain ⟨n, hn⟩ := exists_refBound hω.1 hO
        exact ⟨n, hn.mono (by linarith)⟩) hη
  obtain ⟨a, ha⟩ := exists_large (μ := μ)
    (A := fun n : ℕ => {ω | ∀ p ∈ crossPairs O g s, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ D ω p})
    (fun m n hmn ω h p hp => (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by have := (Nat.cast_le (α := ℝ)).2 hmn; linarith))).trans (h p hp))
    (by filter_upwards [hreg] with ω hω
        exact exists_advance hω.1 (isCompact_crossPairs hb) (crossPairs_ne hb)) hη
  refine ⟨(M : ℝ) + 1, 1 / ((a : ℝ) + 1), by positivity, by positivity, ?_, ?_, ?_⟩
  · intro C hC t ht
    refine (limsup_measure_le (fun j => measurableSet_lt measurable_const
      (measurable_normalizedWinding hread g s j)) ?_).trans hM
    filter_upwards [hC] with ω hω hA
    filter_upwards [winding_eventually hpos hE hqa hqb (by positivity) hA hω ht] with j hj
    exact not_lt.2 hj
  · intro c hc hL t ht
    refine (limsup_measure_le (fun j => measurableSet_lt
      (measurable_normalizedTraversal hread g s j) measurable_const) ?_).trans ha
    filter_upwards [hL] with ω hω hA
    by_contra hcon
    have hcon : ∃ᶠ j in atTop, normalizedTraversal E g s j ω < ENNReal.ofReal t := by
      simpa [Filter.Frequently] using hcon
    obtain ⟨p, hp, h⟩ := limit_pair hω (isCompact_envelope hb) (isCompact_crossPairs hb)
      (t := t.toNNReal) (hcon.mono fun j hj => traversal_witness hpos hj)
    have h1 : ENNReal.ofReal ((c : ℝ) * (1 / ((a : ℝ) + 1))) ≤ ENNReal.ofReal t := by
      rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (mul_le_mul_right (hA p hp) _).trans h
    have h2 : 0 < (c : ℝ) * (1 / ((a : ℝ) + 1)) :=
      mul_pos (by exact_mod_cast hc) (by positivity)
    exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff h2).2 ht))
  · intro hL t
    have hL' : ∀ᵐ ω ∂μ, ∀ n : ℕ, LowerAt E (D ω) n ω := ae_all_iff.2 fun n => hL n
    have hlt : ENNReal.ofReal t < ((t.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal, ENNReal.coe_lt_coe]; exact lt_add_one _
    have fin : ∀ F : ℕ → Set Ω, (∀ j, MeasurableSet (F j)) →
        (∀ᵐ ω ∂μ, ω ∈ univ → ∀ᶠ j in atTop, ω ∉ F j) →
        limsup (fun j => μ (F j)) atTop = 0 := fun F hF h =>
      le_antisymm ((limsup_measure_le hF h).trans (by simp)) zero_le
    constructor
    · refine fin _ (fun j => measurableSet_le (measurable_normalizedTraversal hread g s j)
        measurable_const) ?_
      filter_upwards [hL', hreg] with ω hω hr _
      filter_upwards [eventually_none hr.1 hω (isCompact_envelope hb) (isCompact_crossPairs hb)
        (crossPairs_ne hb) (t.toNNReal + 1)] with j hj hmem
      exact hj (traversal_witness hpos (lt_of_le_of_lt hmem hlt))
    · refine fin _ (fun j => measurableSet_le (measurable_normalizedWinding hread g s j)
        measurable_const) ?_
      filter_upwards [hL', hreg] with ω hω hr _
      filter_upwards [eventually_none hr.1 hω (isCompact_envelope hb) (isCompact_farPairs hb)
        (farPairs_ne hb) (t.toNNReal + 1), hr.2 _ (half_pos hr0)] with j hj hm hmem
      exact hj (winding_witness hpos hE.1 hb hm (lt_of_le_of_lt hmem hlt))

example : S17.passage_budget_measurable := passage_budget_measurable_of
example : S17.U9_regularization := U9_regularization_of

end CriticalFK.P372

#print axioms CriticalFK.P372.passage_budget_measurable_of
#print axioms CriticalFK.P372.U9_retest_of
#print axioms CriticalFK.P372.U9_regularization_of
