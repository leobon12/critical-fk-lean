import CriticalFK.P1178Plan
import CriticalFK.P1153Kid

/-! P1381: the child whose perimeter has an isolated limit is found by one rational request. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1381
open S48 I01

theorem peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  unfold F05.peelingTime
  positivity

/-- The third gap of P1178: numerical selection of the child from a matching. -/
theorem Gap3_of : CriticalFK.P1178.Gap3 := by
  intro Ω _ p ω a b w Λ m τ hP hτ0 hτΛ hm hsize huniq hper hb htr hM
  set K : ℝ≥0 := (Λ + 2).toNNReal with hKdef
  have hτ0' : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hτK : τ ≤ K := by
    rw [hKdef, Real.le_toNNReal_iff_coe_le (by linarith)]
    linarith
  have hfin : ∀ η : ℝ, 0 < η → {σ | σ ≤ K ∧ η ≤ |P1153.G w σ|}.Finite :=
    fun η hη => P1153.finite_big w K hη
  obtain ⟨κ, hκ, hκm, hne⟩ := P1153.cutoff_exists hfin (show 0 < m / 2 by positivity)
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := P1153.sep_exists hfin hκ' hne
  have hF := hfin (m / 2) (by positivity)
  obtain ⟨ε₁, hε₁, hF1⟩ := P1153.margin hF.toFinset fun σ => abs (|P1153.G w σ| - m)
  have hτJ : τ ∈ J := ((hS ε₀ le_rfl).mem τ).mpr ⟨hτK, by rw [hsize]; linarith⟩
  obtain ⟨ε, hε, e0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ / 2 ∧ 3 * ε ≤ ε₁ ∧
      3 * ε ≤ m / 2 ∧ ε ≤ τ / 2 ∧ ε ≤ (Λ - τ) / 2 := by
    have h5 : 0 < Λ - τ := by linarith
    refine ⟨min (ε₀ / 2) (min (ε₁ / 3) (min (m / 6) (min (τ / 2) ((Λ - τ) / 2)))),
      by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · have := (min_le_right (ε₀ / 2) _).trans
        (min_le_left (ε₁ / 3) (min (m / 6) (min ((τ : ℝ) / 2) ((Λ - τ) / 2))))
      linarith
    · have := (min_le_right (ε₀ / 2) _).trans ((min_le_right (ε₁ / 3) _).trans
        (min_le_left (m / 6) (min ((τ : ℝ) / 2) ((Λ - τ) / 2))))
      linarith
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  have hclose : ∀ᶠ j in atTop,
      |(P660.perAt (p.finite j ω) b : ℝ) / p.scale j - m| < ε := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hper) ε hε
  refine ⟨decide (0 < P1153.G w τ), κ, P1153.rk (P1153.G w) J τ, (τ + Λ) / 2, ε₀ / 2, hκ,
    by positivity, by linarith, by linarith, ?_⟩
  filter_upwards [hM ε hε, hclose, hb a ε hε, htr, hP.eventually_gt_atTop 1]
    with j ⟨R, M⟩ hper hring ⟨s, e, c, hs, hc, hd⟩ hP1
  have hP0 : 0 < p.scale j := one_pos.trans hP1
  have hT := peelingTime_pos hP1
  have S := hS ε (by linarith)
  refine ⟨fun d hd => ?_, s, e, c, ?_, ?_, ?_, hc, hd⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    have h1 := P1153.size_gap M (κ := κ) (η := ε₀ / 2)
      (fun σ hσ => by linarith [(hS ε₀ le_rfl).gap σ hσ]) hi
    have h2 : (stepSize d.step : ℝ) - κ * p.scale j =
        ((stepSize d.step : ℝ) / p.scale j - κ) * p.scale j := by field_simp
    rw [h2, abs_mul, abs_of_pos hP0]
    exact mul_le_mul_of_nonneg_right h1 hP0.le
  all_goals
    obtain ⟨σ, hσ⟩ := M.all s (List.getElem?_eq_some_iff.mp hs).1
    have hστ : σ = τ := by
      have hem := List.mem_of_getElem? hs
      have htrace : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by
        simp [requestTrace, hc]
      obtain ⟨k1, k2⟩ := P1153.child_size (htrace ▸ hem)
        (by positivity : 0 ≤ ε * p.scale j) (hring e hem)
      rw [P660.perAt_eq hd, P505.detachedCaller_disk] at hper
      have k3 := (div_le_div_iff_of_pos_right hP0).mpr k1
      have k4 := (div_le_div_iff_of_pos_right hP0).mpr k2
      rw [sub_div, mul_div_cancel_right₀ _ hP0.ne'] at k4
      have k5 := abs_le.mp (M.size hσ hs)
      have k6 := abs_lt.mp hper
      have hσK := (M.dom hσ).2
      refine huniq σ hσK ?_
      by_contra hn
      have k7 := hF1 σ (hF.mem_toFinset.mpr ⟨hσK, by linarith⟩)
        (abs_pos.mpr (sub_ne_zero.mpr hn))
      have k8 : abs (|P1153.G w σ| - m) ≤ 3 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    subst hστ
    have hnear := abs_le.mp (M.near hσ)
  · have h := P1153.jump_rank M S hP0 hσ hτJ
    simp [requestJump, h, hs]
  · have h : 0 < (s : ℝ) / F05.peelingTime (p.scale j) := by linarith
    have h' := (div_pos_iff_of_pos_right hT).mp h
    exact_mod_cast h'
  · exact (div_le_iff₀ hT).mp (by linarith)

end CriticalFK.P1381
#print axioms CriticalFK.P1381.Gap3_of
