import CriticalFK.P2012Plan
import CriticalFK.P2012Read
import CriticalFK.P2013Tends

/-! P2096: the clock of one converging sequence of regular samples: the cuts tend to their times, the side lengths of the polygons tend to the path. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2096
open I01 S08 S09 P579 P1491 P2012 P2013

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}

/-- `sideOf` and `idx` are inverse to each other. -/
theorem side_idx (b : F14.Side) : sideOf (idx b) = continuumSide b := by cases b <;> rfl

section Numbers
variable (S : Stage red d e ρ w J h τ s X view σ)
include S

theorem recd (n : ℕ) : Rec e (ρ n) (unitPerimeter (ρ n)) (w n).2 := rec_of S.valid (S.tested n)

theorem flow {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ l, Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l := by
  refine exists_flow S.traced hU S.clock (fun n => ?_) ?_ fun n u hu => (drew_main (S.joined n)).fill hu
  · have h1 : 1 < (w n).2.trace.perimeter := one_of fun h0 => by
      have h2 := (recd S n).cut.2
      rw [h0] at h2; exact absurd h2 (Nat.not_lt_zero _)
    exact_mod_cast h1
  · filter_upwards [S.traced.target] with n h1
    exact ⟨h1.1, h1.2, steps_lengths _ (w n).2.main (w n).2.target (w n).2.coins h1.1 h1.2⟩

/-- The order of the constants. -/
theorem consts : 0 < e.regime.eta ∧ e.regime.eta < e.regime.outerBefore ∧ e.regime.eta < e.regime.outerAfter ∧ e.regime.outerBefore < τ := by
  obtain ⟨h1, h2, -⟩ := S.valid.1
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
  refine ⟨h1, h3, h4, ?_⟩
  have R := recd S 0
  have h5 := R.cut.1
  rw [S.base 0] at h5
  have h6 : ((e.regime.outerBefore : ℚ) : ℝ) * ρ 0 < (τ : ℝ) * ρ 0 := by
    by_contra hc
    exact absurd h5 (not_lt.2 (Nat.floor_le_floor (not_lt.1 hc)))
  exact_mod_cast lt_of_mul_lt_mul_right h6 R.hr.le

theorem at_coe {q : ℚ} (hq : 0 ≤ q) : (at' s q : ℝ) = q / s :=
  Real.coe_toNNReal _ (div_nonneg (by exact_mod_cast hq) S.traced.size_pos.le)

theorem at_lt {q q' : ℚ} (h0 : 0 < q') (hq : q < q') : at' s q < at' s q' := by
  have hs := S.traced.size_pos
  refine (Real.toNNReal_lt_toNNReal_iff (div_pos (by exact_mod_cast h0) hs)).2 ?_
  exact div_lt_div_of_pos_right (by exact_mod_cast hq) hs

theorem still {q : ℚ} (hq : 0 < q) (a : S07.Side) : S07.contourBefore X.path a (at' s q) = S07.contourAfter X.path a (at' s q) :=
  le_antisymm (P183.before_le_after _ _ _) (not_lt.1 fun hc => S.quiet q hq a (P184.isJump_of_duration hc))

theorem still_height {q : ℚ} (hq : 0 < q) (hl : (at' s q : ℝ≥0∞) < X.path.1) (a : S07.Side) :
    S07.sideLeft X.path a (at' s q) = S07.sidePath X.path a (at' s q) := by
  by_contra hc
  refine S.quiet q hq a ⟨Real.toNNReal_pos.2 (div_pos (by exact_mod_cast hq) S.traced.size_pos), hl, fun h0 => hc ?_⟩
  unfold S07.sideJump at h0
  exact (sub_eq_zero.1 h0).symm
end Numbers

section Clock
variable {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (S : Stage red d e ρ w J h τ s X view σ)
  (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)

/-- The unit of time. -/
abbrev T (red : Bool) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (n : ℕ) : ℝ :=
  F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)

/-- The scaled side length. -/
abbrev len' (red : Bool) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (n : ℕ) (b : F14.Side) (u : ℕ) : ℝ :=
  len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n b u

include S F
omit S in
theorem T_pos (n : ℕ) : 0 < T red w J n := P165.time_pos (F.one n)

theorem base_time : Tendsto (fun n => ((w n).2.base : ℝ) / T red w J n) U (𝓝 (at' s τ : ℝ)) := by
  obtain ⟨h1, h2, -, h3⟩ := consts S
  exact (F.cut_ratio S.clock (h1.trans (h2.trans h3))).congr fun n => by rw [S.base n]

theorem minus_time {q : ℚ} (h0 : 0 < q) (hq : q ≤ e.regime.outerBefore) :
    Tendsto (fun n => (((w n).2.base - ⌊(q:ℝ) * ρ n⌋₊ : ℕ) : ℝ) / T red w J n) U (𝓝 (at' s (τ - q) : ℝ)) := by
  obtain ⟨h1, h2, -, h3⟩ := consts S
  have h4 := (base_time S F).sub (F.cut_ratio S.clock h0)
  have e1 : (at' s τ : ℝ) - (cutTime s q : ℝ) = (at' s (τ - q) : ℝ) := by
    rw [at_coe S (h1.trans (h2.trans h3)).le, show (cutTime s q : ℝ) = _ from at_coe S h0.le, at_coe S (by linarith)]
    push_cast; ring
  rw [e1] at h4
  refine h4.congr fun n => ?_
  have h5 : ⌊(q:ℝ) * ρ n⌋₊ ≤ (w n).2.base := by
    rw [S.base n]
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast hq.trans h3.le) (recd S n).hr.le)
  rw [Nat.cast_sub h5, sub_div]

theorem plus_time {q : ℚ} (h0 : 0 < q) :
    Tendsto (fun n => (((w n).2.base + ⌊(q:ℝ) * ρ n⌋₊ : ℕ) : ℝ) / T red w J n) U (𝓝 (at' s (τ + q) : ℝ)) := by
  obtain ⟨h1, h2, -, h3⟩ := consts S
  have h4 := (base_time S F).add (F.cut_ratio S.clock h0)
  have e1 : (at' s τ : ℝ) + (cutTime s q : ℝ) = (at' s (τ + q) : ℝ) := by
    rw [at_coe S (h1.trans (h2.trans h3)).le, show (cutTime s q : ℝ) = _ from at_coe S h0.le, at_coe S (by linarith)]
    push_cast; ring
  rw [e1] at h4
  exact h4.congr fun n => by rw [Nat.cast_add, add_div]

/-- The outer cut comes not after the end. -/
theorem outer_le : (T₂ e τ s : ℝ≥0∞) ≤ X.path.1 := by
  have hfin : X.path.1 ≠ ⊤ := F.label.1.2.1.ne
  obtain ⟨h1, -, h2, -⟩ := consts S
  have h3 : (T₂ e τ s : ℝ) ≤ X.path.1.toReal := by
    refine le_of_tendsto_of_tendsto (plus_time S F (h1.trans h2)) (S.traced.steps.mono_left F.ultra) (.of_forall fun n => ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (recd S n).cut.2.le) (T_pos F n).le
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal h3).trans_eq (ENNReal.ofReal_toReal hfin)

theorem live {q : ℚ} (h : q < e.regime.outerAfter) : (at' s (τ + q) : ℝ≥0∞) < X.path.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := consts S
  exact (ENNReal.coe_lt_coe.2 (at_lt S (by linarith) (by linarith))).trans_le (outer_le S F)

omit S in
/-- Every time before the end is a limit of states whose sides tend to the path. -/
theorem state_at {t : ℝ≥0} (hl : (t : ℝ≥0∞) < X.path.1) : ∃ u : ℕ → ℕ, Tendsto (fun n => (u n : ℝ) / T red w J n) U (𝓝 (t:ℝ)) ∧
    ∀ b, Tendsto (fun n => len' red w J n b (u n)) U (𝓝 (S07.sidePath X.path (continuumSide b) t)) := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  have hF := F.frame H h2
  have htH := (ENNReal.coe_lt_coe.1 h1).le
  refine ⟨fun n => P165.count ((drawnMain red (w n).2 (J n)).trace.perimeter) (l n t), ?_, fun a => ?_⟩
  · have h0 : Tendsto (fun n => 1 / T red w J n) U (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (P33.tendsto_peelingTime.comp F.lim)
    rw [Metric.tendsto_nhds] at h0 ⊢
    intro ε hε
    filter_upwards [hF.near _ (half_pos hε), h0 _ (half_pos hε)] with n h3 h4
    have hp := T_pos F n
    have h5 := abs_lt.1 (h3.1 t htH)
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.2 hp)] at h4
    set c := P165.count ((drawnMain red (w n).2 (J n)).trace.perimeter) (l n t) with hc
    have h6 : (P187.tm ((drawnMain red (w n).2 (J n)).trace.perimeter) c : ℝ) ≤ l n t :=
      NNReal.coe_le_coe.2 ((P187.le_count (F.one n)).1 le_rfl)
    have h7 : (l n t : ℝ) < P187.tm ((drawnMain red (w n).2 (J n)).trace.perimeter) (c+1) := by
      refine NNReal.coe_lt_coe.2 (not_le.1 fun hh => ?_)
      have := (P187.le_count (F.one n)).2 hh
      omega
    rw [P187.coe_tm (F.one n)] at h6 h7
    rw [Nat.cast_add, Nat.cast_one, add_div] at h7
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h5.1, h5.2]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hF.value hε] with n hn using hn t htH a

/-- At a cut time the sides of ALL states near this time tend to the path. -/
theorem at_quiet {q : ℚ} (hq : 0 < q) (hl : (at' s q : ℝ≥0∞) < X.path.1) {u : ℕ → ℕ}
    (hu : Tendsto (fun n => (u n : ℝ) / T red w J n) U (𝓝 (at' s q : ℝ))) (b : F14.Side) :
    Tendsto (fun n => len' red w J n b (u n)) U (𝓝 (S07.sidePath X.path (continuumSide b) (at' s q))) := by
  rcases F.mid_or_late u with ⟨t, p, hm⟩ | hL
  · obtain rfl : t = at' s q := NNReal.coe_injective (tendsto_nhds_unique (F.mid_time hm) hu)
    have h1 := F.mid_side hm b
    have h2 : stateHeight X.path (continuumSide b) (at' s q) p = S07.sidePath X.path (continuumSide b) (at' s q) := by
      cases p
      · exact still_height S hq hl _
      · rfl
    rwa [h2] at h1
  · exfalso
    obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
    have h3 : (at' s q : ℝ) < H := ENNReal.coe_lt_coe.1 h1
    obtain ⟨n, h4, h5⟩ := ((hu.eventually (gt_mem_nhds h3)).and (hL H h2)).exists
    rw [div_lt_iff₀ (T_pos F n)] at h4
    exact absurd h5 (not_le.2 h4)

theorem base_side (b : F14.Side) : Tendsto (fun n => len' red w J n b (w n).2.base) U (𝓝 (mid τ s X (continuumSide b))) := by
  obtain ⟨h1, h2, h3, h4⟩ := consts S
  have h5 := live S F (q := 0) (h1.trans h3)
  rw [add_zero] at h5
  exact at_quiet S F (by linarith) h5 (base_time S F) b

omit S F in
/-- Differences of lengths are differences of the coordinates of the path. -/
theorem len_sub (n : ℕ) (b : F14.Side) (u v : ℕ) : len' red w J n b u - len' red w J n b v =
    (((w n).2.trace.path u (idx b) - (w n).2.trace.path v (idx b) : ℤ) : ℝ) / (drawnMain red (w n).2 (J n)).trace.perimeter := by
  unfold len'
  rw [Flow.len_eq, Flow.len_eq, ← sub_div]
  change (_ + ((w n).2.trace.path u (idx b) : ℝ) - (_ + ((w n).2.trace.path v (idx b) : ℝ))) / _ = _
  push_cast; ring

omit S in
theorem unit_const (c : ℝ) : Tendsto (fun n => c * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter) U (𝓝 (c / s)) := by
  have := F.unit_ratio.const_mul c
  rw [mul_one_div] at this
  exact this.congr fun n => (mul_div_assoc _ _ _).symm
end Clock

end CriticalFK.P2096
