import CriticalFK.P2097Read

/-! P2097: heights of the limit path between two times, from the finite explorations; the gate of one jump. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2097
open I01 S08 S09 P579 P1491 P2012 P2013

section Path
variable {v : S07.CornerPath} {a : S07.Side} {K : ℝ}

theorem right_ge {t t' : ℝ≥0} (h : t < t') (hl : (t : ℝ≥0∞) < v.1)
    (hK : ∀ q, t < q → q < t' → (q : ℝ≥0∞) < v.1 → K ≤ S07.sidePath v a q) : K ≤ S07.sidePath v a t := by
  have h1 : ContinuousWithinAt (S07.sidePath v a) (Ioi t) t := by
    have h2 := v.2.2.isRightContinuous t
    cases a
    · exact continuous_fst.continuousAt.comp_continuousWithinAt h2
    · exact continuous_snd.continuousAt.comp_continuousWithinAt h2
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t', h⟩
  obtain ⟨T, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min h (ENNReal.coe_lt_coe.1 h3))] with q hq
  exact hK q hq.1 (hq.2.trans_le (min_le_left _ _)) ((ENNReal.coe_lt_coe.2 (hq.2.trans_le (min_le_right _ _))).trans h4)

theorem left_ge {t t' : ℝ≥0} (h : t' < t) (hl : (t : ℝ≥0∞) ≤ v.1)
    (hK : ∀ q, t' < q → q < t → (q : ℝ≥0∞) < v.1 → K ≤ S07.sidePath v a q) : K ≤ S07.sideLeft v a t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨t', h⟩
  refine ge_of_tendsto (P183.tendsto_sideLeft v a t) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with q hq
  exact hK q hq.1 hq.2 ((ENNReal.coe_lt_coe.2 hq.2).trans_le hl)

/-- Heights of the contour from heights of the path. -/
theorem contour_ge (hv : S07.CornerRegular v) {t₁ t₂ : ℝ≥0} (h : t₁ < t₂) (hl : (t₁ : ℝ≥0∞) < v.1)
    (hK : ∀ q, t₁ < q → q < t₂ → (q : ℝ≥0∞) < v.1 → K ≤ S07.sidePath v a q) {r : ℝ} (h1 : S07.contourAfter v a t₁ ≤ r)
    (h2 : r ≤ S07.contourBefore v a t₂) (h3 : r < S07.contourEnd v a) : K ≤ S07.contourHeight v a r := by
  have h0 : 1 ≤ r := by linarith [P183.before_ge v a t₁, P183.before_le_after v a t₁, t₁.coe_nonneg]
  obtain ⟨t, k1, k2, k3⟩ := P489.exists_time hv h0 h3
  have e1 : t₁ ≤ t := by
    by_contra hc
    have := P183.after_lt_before v a (not_le.1 hc)
    linarith [P183.before_le_after v a t₁]
  have e2 : t ≤ t₂ := by
    by_contra hc
    have := P183.after_lt_before v a (not_le.1 hc)
    linarith [P183.before_le_after v a t₂]
  rcases e1.lt_or_eq with e1 | rfl
  swap
  · rw [show r = S07.contourAfter v a t₁ from le_antisymm k3 h1, (P142.height_tips hv k1).2]
    exact right_ge h hl hK
  have g1 : K ≤ S07.sideLeft v a t := left_ge e1 k1.le fun q h4 h5 h6 => hK q h4 (h5.trans_le e2) h6
  rcases e2.lt_or_eq with e2 | rfl
  swap
  · rw [show r = S07.contourBefore v a t from le_antisymm h2 k2, (P142.height_tips hv k1).1]
    exact g1
  obtain ⟨q, hq, rfl⟩ := P142.exists_ratio k2 k3
  rw [P228.height_param hv k1 hq]
  nlinarith [hK t e1 e2 k1, hq.1, hq.2]

/-- The height in an aperture. -/
theorem aperture_up (hv : S07.CornerRegular v) {t : ℝ≥0} (hj : S07.IsJump v (t, a)) (h : S07.sideLeft v a t ≤ S07.sidePath v a t) :
    MonotoneOn (S07.contourHeight v a) (Icc (S07.contourBefore v a t) (S07.contourAfter v a t)) := by
  intro r hr r' hr' hrr
  have hd := (P228.aperture_bounds hv hj).2.1
  obtain ⟨q, hq, rfl⟩ := P142.exists_ratio hr.1 hr.2
  obtain ⟨q', hq', rfl⟩ := P142.exists_ratio hr'.1 hr'.2
  rw [P228.height_param hv hj.2.1 hq, P228.height_param hv hj.2.1 hq']
  have : q ≤ q' := by by_contra hc; nlinarith [not_le.1 hc]
  nlinarith

theorem aperture_down (hv : S07.CornerRegular v) {t : ℝ≥0} (hj : S07.IsJump v (t, a)) (h : S07.sidePath v a t ≤ S07.sideLeft v a t) :
    AntitoneOn (S07.contourHeight v a) (Icc (S07.contourBefore v a t) (S07.contourAfter v a t)) := by
  intro r hr r' hr' hrr
  have hd := (P228.aperture_bounds hv hj).2.1
  obtain ⟨q, hq, rfl⟩ := P142.exists_ratio hr.1 hr.2
  obtain ⟨q', hq', rfl⟩ := P142.exists_ratio hr'.1 hr'.2
  rw [P228.height_param hv hj.2.1 hq, P228.height_param hv hj.2.1 hq']
  have : q ≤ q' := by by_contra hc; nlinarith [not_le.1 hc]
  nlinarith

/-- No tip lies strictly inside an aperture. -/
theorem no_tip {β : S07.CriticalBranch} {t t' : ℝ≥0} {p : ℝ} (h : Tip β t' a p) : ¬ (bef β a t < p ∧ p < aft β a t) := by
  rintro ⟨h1, h2⟩
  have k1 := P183.before_le_after (S07.branchPath β) a t'
  have b1 : bef β a t' ≤ p ∧ p ≤ aft β a t' := by rcases h.2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  rcases lt_trichotomy t t' with h3 | rfl | h3
  · have := P183.after_lt_before (S07.branchPath β) a h3
    linarith [b1.1]
  · rcases h.2 with rfl | rfl <;> linarith
  · have := P183.after_lt_before (S07.branchPath β) a h3
    linarith [b1.2]

theorem one_side (hv : S07.CornerRegular v) {t : ℝ≥0} {a a' : S07.Side} (h : S07.IsJump v (t, a)) (h' : S07.IsJump v (t, a')) : a = a' := by
  have h1 := h.2.2
  have h2 := h'.2.2
  rcases hv.2.2.2.2.2.2 t with h3 | h3 <;> cases a <;> cases a' <;> first | rfl | exact absurd h3 h1 | exact absurd h3 h2
end Path

section Heights
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {U : Ultrafilter ℕ} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
  (F : Flow U ρ G x h s X view σ l)
include F

/-- States whose number tends to a time before the end. -/
theorem to_mid {i : ℕ → ℕ} {t : ℝ≥0} (hi : Tendsto (fun n => (i n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (t:ℝ)))
    (ht : (t : ℝ≥0∞) < X.path.1) : ∃ p, Mid U G X.path l i t p := by
  rcases F.mid_or_late i with ⟨t', p, h1⟩ | h1
  · obtain rfl : t' = t := NNReal.coe_injective (tendsto_nhds_unique (F.mid_time h1) hi)
    exact ⟨p, h1⟩
  · exact absurd h1 (F.not_late (Eventually.of_forall fun n => le_rfl) hi ht)

/-- A lower bound for all states between two sequences passes to the path between the two times. -/
theorem between {i₁ i₂ : ℕ → ℕ} {t₁ t₂ : ℝ≥0} {κ : ℕ → ℝ} {κ' : ℝ} {b : F14.Side}
    (h1 : Tendsto (fun n => (i₁ n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (t₁:ℝ)))
    (h2 : Tendsto (fun n => (i₂ n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (t₂:ℝ)))
    (hκ : Tendsto κ U (𝓝 κ')) (hb : ∀ᶠ n in U, ∀ u, i₁ n < u → u ≤ i₂ n → κ n ≤ len G x n b u) (t : ℝ≥0) (g1 : t₁ < t) (g2 : t < t₂)
    (hl : (t : ℝ≥0∞) < X.path.1) : κ' ≤ S07.sidePath X.path (continuumSide b) t := by
  obtain ⟨H, k1, k2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  have hF := F.frame H k2
  have htH := (ENNReal.coe_lt_coe.1 k1).le
  have hv : Tendsto (fun n => len G x n b (P165.count ((G n).trace.perimeter) (l n t))) U (𝓝 (S07.sidePath X.path (continuumSide b) t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hF.value hε] with n hn using hn t htH b
  refine le_of_tendsto_of_tendsto hκ hv ?_
  have g1' : (t₁:ℝ) < t := g1
  have g2' : (t:ℝ) < t₂ := g2
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (t - t₁)/4 ∧ δ ≤ (t₂ - t)/4 :=
    ⟨min ((t - t₁)/4) ((t₂ - t)/4), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have h0 : Tendsto (fun n => 1 / F05.peelingTime ((G n).trace.perimeter : ℝ)) U (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (P33.tendsto_peelingTime.comp F.lim)
  filter_upwards [hF.near _ hδ, (Metric.tendsto_nhds.1 h1) _ hδ, (Metric.tendsto_nhds.1 h2) _ hδ, (Metric.tendsto_nhds.1 h0) _ hδ, hb]
    with n e1 e2 e3 e4 e5
  have hp := P165.time_pos (F.one n)
  have e1 := abs_lt.1 (e1.1 t htH)
  rw [Real.dist_eq] at e2 e3 e4
  have e2 := abs_lt.1 e2
  have e3 := abs_lt.1 e3
  have e4 := abs_lt.1 e4
  set u := P165.count ((G n).trace.perimeter) (l n t)
  have c1 : (u : ℝ) / F05.peelingTime ((G n).trace.perimeter) ≤ l n t := by
    have := NNReal.coe_le_coe.2 ((P187.le_count (F.one n)).1 (le_refl u))
    rwa [P187.coe_tm (F.one n)] at this
  have c2 : (l n t : ℝ) < (u : ℝ) / F05.peelingTime ((G n).trace.perimeter) + 1 / F05.peelingTime ((G n).trace.perimeter) := by
    have : ¬ u + 1 ≤ P165.count ((G n).trace.perimeter) (l n t) := Nat.not_succ_le_self _
    rw [P187.le_count (F.one n), not_le, ← NNReal.coe_lt_coe, P187.coe_tm (F.one n)] at this
    rw [← add_div]; exact_mod_cast this
  refine e5 u ?_ ?_
  · have : (i₁ n : ℝ) / F05.peelingTime ((G n).trace.perimeter) < u / F05.peelingTime ((G n).trace.perimeter) := by linarith [e1.1, e2.2, e4.2]
    exact_mod_cast (div_lt_div_iff_of_pos_right hp).1 this
  · have : (u : ℝ) / F05.peelingTime ((G n).trace.perimeter) < i₂ n / F05.peelingTime ((G n).trace.perimeter) := by linarith [e1.2, e3.1]
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).1 this).le
end Heights

end CriticalFK.P2097
