import CriticalFK.P542Cover
import CriticalFK.I01StatementsRawBuffers
import CriticalFK.I01StatementsDiagonal

/-! P542: the two parts of Corollary 8.4 from the budgets, for one reader, and the repaired texts. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

section Readers
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℕ → ST1.Sphere ≃ₜ ST1.Sphere}
  {scale : ℕ → ℝ}

/-- C8.4b for one chart reader, in the family `ringFam`. -/
theorem c84b_iff (R : ℝ) : S15.C8_4b (sphereChartReaders P F scale R).toRawReadouts ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ z s, Allowed R z s →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (F ω j) R ⟨z, s, 1, 2⟩) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with ω hω z s hz
    exact hω ⟨z, s, 1, 2⟩ ⟨rfl, rfl, hz.2⟩ ⟨hz.1, one_pos, one_lt_two⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with ω hω r hr hv
    obtain ⟨z, s, i, o⟩ := r
    obtain ⟨rfl, rfl, hr⟩ := hr
    exact hω z s ⟨hv.1, hr⟩

/-- C8.4a for one chart reader from C8.4b in all charts. The chart radius R does not matter for C8.4a. -/
theorem c84a_of_c84b (h : ∀ R : ℝ, 0 < R → S15.C8_4b (sphereChartReaders P F scale R).toRawReadouts) (R : ℝ) :
    S15.C8_4a (sphereChartReaders P F scale R).toRawReadouts := by
  have h1 : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ z s, Allowed n z s →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (F ω j) n ⟨z, s, 1, 2⟩) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨1, one_pos, Eventually.of_forall fun ω z s hz => ?_⟩
      have := hz.2.1 (Metric.mem_closedBall_self (by linarith [hz.1]))
      simp at this
    · exact (c84b_iff _).1 (h n (by exact_mod_cast hn))
  choose c hc h1 using h1
  change ∀ᵐ ω ∂P, _
  filter_upwards [ae_all_iff.2 h1] with ω hω δ hδ
  obtain ⟨e, he, h2⟩ := advance_of_rings (f := F ω) (fun n => ⟨c n, hc n, hω n⟩) hδ
  refine ⟨e, he, ?_⟩
  filter_upwards [h2] with j hj
  refine hj.trans (P30.comparison' roundArea fun γ hγ => ⟨γ, ?_, ContinuousMap.id _, Or.inl monotone_id, rfl⟩)
  obtain ⟨a, b, hab⟩ := hγ
  exact ⟨a, b, le_trans hab (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _)⟩

/-- C8.4b from the budgets in the chart. -/
theorem c84b_of_budget {R : ℝ} (hP : Tendsto scale atTop atTop)
    (h : S15.U8_5_raw_on (sphereChartReaders P F scale R)) :
    S15.C8_4b (sphereChartReaders P F scale R).toRawReadouts := by
  obtain ⟨c, C, a, hc, hC, ha, h⟩ := h hP
  refine (c84b_iff R).2 ⟨ringConst c C, ringConst_pos hc hC, ?_⟩
  change ∀ᵐ ω ∂P, _ at h
  filter_upwards [h] with ω hω z s hz
  exact ring_of_budget hc hC ha hz.1 (hω _ (ordinary_ball hz)) (by norm_num) le_rfl
where
  ordinary_ball {R : ℝ} {z : ℂ} {s : ℝ} (hz : Allowed R z s) : chartOrdinaryTest R (Metric.ball z (3 * s)) := by
    have h1 : closure (Metric.ball z (3 * s)) ⊆ Metric.closedBall z (4 * s) :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hz.1]))
    exact ⟨Metric.isOpen_ball, (isCompact_closedBall z (4 * s)).of_isClosed_subset isClosed_closure h1,
      h1.trans hz.2.1, fun h => hz.2.2.1 (h1 h), fun h => hz.2.2.2 (h1 h)⟩

end Readers

/-! The repaired texts are installed. -/

abbrev U8_5_raw_on' : Prop := I01.U8_5_raw_on
abbrev C8_4a' : Prop := I01.C8_4a
abbrev C8_4b' : Prop := I01.C8_4b
abbrev U8_5_volume' : Prop := I01.U8_5_volume

theorem C8_4a'_of (h : C8_4b') : C8_4a' := fun Ω _ x hx hs hl R _ =>
  c84a_of_c84b (fun R' hR' => h Ω x hx hs hl R' hR') R

end CriticalFK.P542
