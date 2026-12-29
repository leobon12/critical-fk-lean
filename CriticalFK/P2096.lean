import CriticalFK.P2096Clock

/-! P2096: `P2012.Gap1`: the numbers of the retained blocks at the four cuts pass to the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2096
open I01 S08 S09 P579 P1491 P2012 P2013

/-- Heights between two times: bounds for the path, also from the left, are bounds for the contour. -/
theorem height_between {v : S07.CornerPath} (hv : S07.CornerRegular v) {a : S07.Side} {t₁ t₂ : ℝ≥0} (h2 : (t₂ : ℝ≥0∞) < v.1) {m k : ℝ}
    (e1 : S07.sideLeft v a t₁ = S07.sidePath v a t₁) (e2 : S07.sideLeft v a t₂ = S07.sidePath v a t₂)
    (H : ∀ t, t₁ ≤ t → t < t₂ → |S07.sidePath v a t - m| ≤ k) (hlt : t₁ < t₂)
    {r : ℝ} (hr : r ∈ Icc (S07.contourBefore v a t₁) (S07.contourBefore v a t₂)) : |S07.contourHeight v a r - m| ≤ k := by
  have left : ∀ t, t₁ < t → t ≤ t₂ → |S07.sideLeft v a t - m| ≤ k := fun t g1 g2 => by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨t₁, g1⟩
    refine le_of_tendsto ((P183.tendsto_sideLeft v a t).sub_const m).abs ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds g1)] with q hq hq'
    exact H q (le_of_lt hq') (lt_of_lt_of_le hq g2)
  have g0 : 1 ≤ r := by
    have := P183.before_ge v a t₁
    linarith [hr.1, t₁.2]
  have g1 : r < S07.contourEnd v a :=
    hr.2.trans_lt ((P183.before_le_after _ _ _).trans_lt (P183.after_lt_end hv.2.1 _ h2))
  obtain ⟨t, h4, h5, h6⟩ := P489.exists_time hv g0 g1
  have h7 : t ≤ t₂ := by
    by_contra hc
    have := P183.after_lt_before v a (not_le.1 hc)
    have := P183.before_le_after v a t₂
    linarith [hr.2]
  have h8 : t₁ ≤ t := by
    by_contra hc
    have := P183.after_lt_before v a (not_le.1 hc)
    linarith [hr.1]
  have b1 : |S07.sideLeft v a t - m| ≤ k := by
    rcases h8.eq_or_lt with rfl | h9
    · rw [e1]; exact H _ le_rfl hlt
    · exact left t h9 h7
  have b2 : |S07.sidePath v a t - m| ≤ k := by
    rcases h7.eq_or_lt with rfl | h9
    · rw [← e2]; exact left _ hlt le_rfl
    · exact H t h8 h9
  obtain ⟨q, hq, rfl⟩ := P142.exists_ratio h5 h6
  rw [P228.height_param hv h4 hq]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> nlinarith [hq.1, hq.2, b1.1, b1.2, b2.1, b2.2]

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}
  {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (S : Stage red d e ρ w J h τ s X view σ)
  (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)
include S F

/-- States between the inner cuts have heights near those of the base. -/
theorem osc_lim {u : ℕ → ℕ} {b : F14.Side} {z : ℝ} (hz : Tendsto (fun n => len' red w J n b (u n)) U (𝓝 z))
    (h1 : ∀ᶠ n in U, (w n).2.base - innerCut e (ρ n) ≤ u n ∧ u n ≤ (w n).2.base + innerCut e (ρ n)) :
    |z - mid τ s X (continuumSide b)| ≤ vv e s := by
  refine le_of_tendsto_of_tendsto (hz.sub (base_side S F b)).abs (unit_const F (e.regime.v : ℝ)) ?_
  filter_upwards [h1] with n h2
  have hp := F.pos n
  rw [len_sub, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right ((recd S n).osc (u n) h2.1 h2.2 (idx b)) hp.le

theorem path_osc (b : F14.Side) (t : ℝ≥0) (h1 : S₁ e τ s ≤ t) (h2 : t < S₂ e τ s) :
    |S07.sidePath X.path (continuumSide b) t - mid τ s X (continuumSide b)| ≤ vv e s := by
  obtain ⟨c1, c2, c3, c4⟩ := consts S
  have hm := minus_time S F c1 c2.le
  have hp := plus_time S F c1
  have hl := live S F c3
  rcases h1.eq_or_lt with rfl | h1
  · refine osc_lim S F (at_quiet S F (q := τ - e.regime.eta) (by linarith) ((ENNReal.coe_lt_coe.2 h2).trans hl) hm b) (.of_forall fun n => ?_)
    exact ⟨le_rfl, (Nat.sub_le _ _).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨u, h3, h4⟩ := state_at F ((ENNReal.coe_lt_coe.2 h2).trans hl)
    refine osc_lim S F (h4 b) ?_
    filter_upwards [hm.eventually_lt h3 (NNReal.coe_lt_coe.2 h1), h3.eventually_lt hp (NNReal.coe_lt_coe.2 h2)] with n g1 g2
    have hT := T_pos F n
    exact ⟨by exact_mod_cast ((div_lt_div_iff_of_pos_right hT).1 g1).le, by exact_mod_cast ((div_lt_div_iff_of_pos_right hT).1 g2).le⟩

/-- States with a dip: the limit is a position with a dip, not before the time `t₁` and not after the time `t₂`. -/
theorem dip_lim {u m m' : ℕ → ℕ} {b : F14.Side} {t₁ t₂ : ℝ≥0}
    (k2 : (t₂ : ℝ≥0∞) < X.path.1 → ∀ a, S07.contourBefore X.path a t₂ = S07.contourAfter X.path a t₂)
    (g1 : Tendsto (fun n => (m n : ℝ) / T red w J n) U (𝓝 (t₁:ℝ))) (g2 : Tendsto (fun n => (m' n : ℝ) / T red w J n) U (𝓝 (t₂:ℝ)))
    (hlt : (t₁ : ℝ≥0∞) < X.path.1)
    (hu : ∀ n, m n ≤ u n ∧ u n ≤ m' n ∧ m' n ≤ (w n).2.trace.steps.length ∧
      (((w n).2.trace.path (u n) (idx b) - (w n).2.trace.path (w n).2.base (idx b) : ℤ) : ℝ) ≤ -(10 * (e.regime.D : ℝ) * unitPerimeter (ρ n))) :
    ∃ r ∈ Icc (S07.contourBefore X.path (continuumSide b) t₁)
        (if (t₂ : ℝ≥0∞) < X.path.1 then S07.contourBefore X.path (continuumSide b) t₂ else S07.contourEnd X.path (continuumSide b)),
      S07.contourHeight X.path (continuumSide b) r ≤ mid τ s X (continuumSide b) - 10 * DD e s := by
  have hv : S07.CornerRegular X.path := F.label.1
  have hc := unit_const F (-(10 * (e.regime.D : ℝ)))
  have hb := base_side S F b
  have hD : -(10 * (e.regime.D : ℝ)) / s = -(10 * DD e s) := by unfold DD; ring
  rw [hD] at hc
  have key : ∀ n, len' red w J n b (u n) - len' red w J n b (w n).2.base ≤
      -(10 * (e.regime.D : ℝ)) * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter := fun n => by
    rw [len_sub]
    refine div_le_div_of_nonneg_right ((hu n).2.2.2.trans_eq (by ring)) (F.pos n).le
  rcases F.mid_or_late u with ⟨t, p, hm⟩ | hL
  · have hut := F.mid_time hm
    have i1 : t₁ ≤ t := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto g1 hut (.of_forall fun n =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hu n).1) (T_pos F n).le))
    have i2 : t ≤ t₂ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hut g2 (.of_forall fun n =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hu n).2.1) (T_pos F n).le))
    have j0 := P183.before_le_after X.path (continuumSide b) t
    have j1 : S07.contourBefore X.path (continuumSide b) t ≤ stateCoordinate X.path (continuumSide b) t p ∧
        stateCoordinate X.path (continuumSide b) t p ≤ S07.contourAfter X.path (continuumSide b) t := by
      unfold stateCoordinate; split_ifs <;> exact ⟨by linarith, by linarith⟩
    refine ⟨stateCoordinate X.path (continuumSide b) t p, ⟨?_, ?_⟩, ?_⟩
    · rcases i1.eq_or_lt with rfl | i1
      · exact j1.1
      · have := P183.after_lt_before X.path (continuumSide b) i1
        have := P183.before_le_after X.path (continuumSide b) t₁
        linarith [j1.1]
    · split_ifs with h2
      · rcases i2.eq_or_lt with rfl | i2
        · exact j1.2.trans (k2 h2 _).ge
        · exact j1.2.trans (P183.after_lt_before X.path (continuumSide b) i2).le
      · exact (P183.coordinate_mem F.label _ p hm.1).2.le
    · rw [show S07.contourHeight X.path (continuumSide b) (stateCoordinate X.path (continuumSide b) t p) = _ from
        P183.height_state F.label _ p hm.1 (mid_pos hm)]
      have := le_of_tendsto_of_tendsto ((F.mid_side hm b).sub hb) hc (.of_forall key)
      change stateHeight X.path (continuumSide b) t p ≤ _
      linarith
  · have h2 : ¬ (t₂ : ℝ≥0∞) < X.path.1 := fun h2 => by
      obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
      have h5 : (t₂ : ℝ) < H := ENNReal.coe_lt_coe.1 h3
      obtain ⟨n, h6, h7⟩ := ((g2.eventually (gt_mem_nhds h5)).and (hL H h4)).exists
      rw [div_lt_iff₀ (T_pos F n)] at h6
      have h8 : (u n : ℝ) ≤ m' n := by exact_mod_cast (hu n).2.1
      exact absurd h7 (not_le.2 (h8.trans_lt h6))
    rw [ite_eq_right h2]
    refine ⟨_, ⟨(P183.before_le_after _ _ _).trans (P183.after_lt_end hv.2.1 _ hlt).le, le_rfl⟩, ?_⟩
    rw [P183.height_end hv]
    have := le_of_tendsto_of_tendsto (hb.neg) hc (by
      filter_upwards [F.lens] with n h3
      obtain ⟨c, -, -, -, -, h4⟩ := h3 (u n) ((hu n).2.1.trans (hu n).2.2.1)
      have h5 : 0 ≤ len' red w J n b (u n) := by
        unfold len'
        rw [h4 b]; exact div_nonneg (Nat.cast_nonneg _) (F.pos n).le
      linarith [key n])
    linarith

/-- **The four cuts.** -/
theorem cut_of : Cut e τ s X := by
  obtain ⟨c1, c2, c3, c4⟩ := consts S
  have hv : S07.CornerRegular X.path := F.label.1
  have hl := live S F c3
  have l1 : T₁ e τ s < S₁ e τ s := at_lt S (by linarith) (by linarith)
  have l2 : S₁ e τ s < at' s τ := at_lt S (by linarith) (by linarith)
  have l3 : at' s τ < S₂ e τ s := at_lt S (by linarith) (by linarith)
  have l4 : S₂ e τ s < T₂ e τ s := at_lt S (by linarith) (by linarith)
  have hlS : (S₁ e τ s : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 (l2.trans l3)).trans hl
  have hlT : (T₁ e τ s : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 l1).trans hlS
  have hlb : (at' s τ : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 l3).trans hl
  have q1 := still S (q := τ - e.regime.outerBefore) (by linarith)
  have q2 := still S (q := τ - e.regime.eta) (by linarith)
  have q3 := still S (q := τ + e.regime.eta) (by linarith)
  have q4 := still S (q := τ + e.regime.outerAfter) (by linarith)
  have q5 := still S (q := τ) (by linarith)
  have step : ∀ {t t' : ℝ≥0}, t < t' → ∀ a, S07.contourBefore X.path a t < S07.contourBefore X.path a t' := fun h a =>
    (P183.before_le_after _ _ _).trans_lt (P183.after_lt_before _ a h)
  refine ⟨⟨l1.trans (l2.trans (l3.trans l4)), hlT, fun a => ⟨rfl, q1 a⟩, ?_⟩, hl, l2.trans l3, q2, q3, step l1, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · by_cases h1 : (T₂ e τ s : ℝ≥0∞) < X.path.1
    · exact .inl ⟨h1, fun a => ⟨ite_eq_left h1, (ite_eq_left h1).trans (q4 a)⟩⟩
    · exact .inr ⟨not_lt.1 h1, fun a => ite_eq_right h1⟩
  · unfold high
    split_ifs with h1
    · exact step l4 a
    · exact (P183.before_le_after _ _ _).trans_lt (P183.after_lt_end hv.2.1 _ hl)
  · intro r hr
    obtain ⟨b, rfl⟩ := P490.side_surj a
    exact height_between hv hl (still_height S (q := τ - e.regime.eta) (by linarith) hlS _) (still_height S (q := τ + e.regime.eta) (by linarith) hl _)
      (path_osc S F b) (l2.trans l3) hr
  · refine ⟨S07.contourAfter X.path a (at' s τ), ⟨?_, ?_⟩, P183.height_state F.label a true hlb (by simp)⟩
    · rw [← q5 a]; exact (step l2 a).le
    · rw [← q5 a]; exact (step l3 a).le
  · obtain ⟨b, rfl⟩ := P490.side_surj a
    rw [← side_idx] at ha
    choose u hu using fun n => (recd S n).past (idx b) ha
    have h1 := dip_lim S F (b := b) (t₁ := T₁ e τ s) (t₂ := S₁ e τ s) (fun _ => q2) (minus_time S F (c1.trans c2) le_rfl) (minus_time S F c1 c2.le) hlT (u := u)
      fun n => ⟨(hu n).1, (hu n).2.1, (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans (recd S n).cut.2.le), (hu n).2.2⟩
    rwa [ite_eq_left hlS] at h1
  · obtain ⟨b, rfl⟩ := P490.side_surj a
    rw [← side_idx] at ha
    choose u hu using fun n => (recd S n).future (idx b) ha
    exact dip_lim S F (b := b) (fun _ => q4) (plus_time S F c1) (plus_time S F (c1.trans c3)) hl (u := u)
      fun n => ⟨(hu n).1, (hu n).2.1, (recd S n).cut.2.le, (hu n).2.2⟩

omit S F in
/-- **`P2012.Gap1`.** -/
theorem Gap1_of : CriticalFK.P2012.Gap1 := by
  intro red d e ρ w J h τ s X view σ S
  obtain ⟨l, F⟩ := flow S (U := hyperfilter ℕ) Nat.hyperfilter_le_atTop
  exact cut_of S F

end CriticalFK.P2096
#print axioms CriticalFK.P2096.Gap1_of
