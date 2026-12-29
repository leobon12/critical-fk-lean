import CriticalFK.P1661Defs
import CriticalFK.P483Tail
import CriticalFK.P483Uniform
import CriticalFK.P661J1

/-! P1661: one sample. Dips of the side sum are rare; without a dip the scaled path is near the limit path on the
whole time axis. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1661
open F14 S08 GMCTilings

/-- The side sum is at most `δ Q` and later at least `ε Q`. -/
def Dip (Q δ ε : ℝ) (b : SideLengths) (w : List Step) : Prop :=
  ∃ (i j : ℕ) (c c' : SideLengths), i ≤ j ∧ runLengths b (w.take i) = some c ∧ runLengths b (w.take j) = some c' ∧
    (c.perimeter:ℝ) ≤ δ * Q ∧ ε * Q ≤ c'.perimeter

theorem dip_mass : ∃ C : ℝ, 0 < C ∧ ∀ (Q δ ε : ℝ), 0 < Q → 0 < δ → 0 < ε → ∀ b,
    peelingSequenceLaw b {s | Dip Q δ ε b (S48.stopWord s)} ≤ ENNReal.ofReal (C * (δ / ε) ^ 2) := by
  obtain ⟨C, hC, H⟩ := P483.dip_sum
  refine ⟨C, hC, fun Q δ ε hQ hδ hε b => ?_⟩
  have e : C * (δ / ε) ^ 2 = C * (δ * Q / (ε * Q)) ^ 2 := by congr 2; field_simp
  rw [e]
  refine le_trans (measure_mono ?_) ((P483.prefix_le b (P483.dip (δ * Q) (ε * Q) b)).trans
    (H (δ * Q) (ε * Q) (by positivity) (by positivity) b))
  rintro s ⟨i, j, c, c', hij, h1, h2, h3, h4⟩
  set w := S48.stopWord s with hws
  have hw : w.take j = w.take i ++ (w.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (w.take j), List.take_take, min_eq_left hij]
  rw [hw, P483.append_lengths, h1, Option.bind_some] at h2
  obtain ⟨t, h5, h6⟩ := P483.exists_dip _ _ b c c' h1 h3 h2 h4
  rw [← hw] at h5
  refine ⟨t, h6, fun n a hn => P483.stopWord_get ?_⟩
  obtain ⟨r, hr⟩ := h5.trans (List.take_prefix j w)
  rw [← hws, ← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn

/-- All prefixes of the word are admissible. -/
theorem admissible_word (b : SideLengths) : ∀ᵐ s ∂peelingSequenceLaw b, ∀ i,
    ∃ c, runLengths b ((S48.stopWord s).take i) = some c := by
  have h : peelingSequenceLaw b {s | ∃ w : List Step, ¬ (runLengths b w).isSome ∧
      ∀ i a, w[i]? = some a → s i = some a} = 0 := by
    refine le_antisymm ((P483.prefix_le b fun w => ¬ (runLengths b w).isSome).trans (le_of_eq ?_)) zero_le
    refine ENNReal.tsum_eq_zero.2 fun w => ?_
    by_cases h : (runLengths b w).isSome
    · exact ite_eq_right (not_not.2 h)
    · rw [ite_eq_left h]; exact P160.mass_inadmissible w b h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs i
  by_contra hc
  refine hs ⟨(S48.stopWord s).take i, fun h => hc (Option.isSome_iff_exists.1 h), fun n a hn => P483.stopWord_get ?_⟩
  obtain ⟨r, hr⟩ := List.take_prefix i (S48.stopWord s)
  rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn

/-- One coordinate, at a time of the clock. -/
theorem sides_near {P ε : ℝ} (hP : 1 < P) {b : SideLengths} {w : List Step} {c : ℕ → SideLengths}
    (hc : ∀ i, runLengths b (w.take i) = some (c i)) {v : S07.CornerPath} {s u : ℝ≥0}
    (h : dist (vectorEval (sequencePath P b (S48.asSequence w)) s) (v.2.val u) < ε) :
    |((c ⌊s / P163.clockMesh P⌋₊).left : ℝ) / P - (v.2.val u).1| < ε ∧
    |((c ⌊s / P163.clockMesh P⌋₊).right : ℝ) / P - (v.2.val u).2| < ε := by
  have h1 := (P165.side_le_dist (continuumSide .left) _ _).trans_lt h
  have h2 := (P165.side_le_dist (continuumSide .right) _ _).trans_lt h
  rw [P488.path_word hP s .left (hc _)] at h1
  rw [P488.path_word hP s .right (hc _)] at h2
  exact ⟨h1, h2⟩

theorem limPath_one (v : S07.CornerPath) (t : ℝ≥0) :
    P661.limPath v 1 t = WithLp.toLp 2 ![(v.2.val t).1, (v.2.val t).2] := by
  rw [P661.limPath_apply]; simp

/-- Either the finite path dips, or it is near the limit path on the whole time axis. -/
theorem close_or_dip {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → List Step} {c : ℕ → ℕ → SideLengths}
    {v : S07.CornerPath} (hP : ∀ n, 1 < P n) (hPt : Tendsto P atTop atTop) (hv : S07.CornerRegular v)
    (hc : ∀ n i, runLengths (b n) ((w n).take i) = some (c n i))
    (hJ : PreterminalJ1 (fun n => sequencePath (P n) (b n) (S48.asSequence (w n))) v)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Dip (P n) δ ε (b n) (w n) ∨ ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ ε) ∧
      ∀ t, dist (P661.sidesPath (P n) (c n) (l t)) (P661.limPath v 1 t) ≤ 4 * ε := by
  obtain ⟨δ₁, hδ₁, hd⟩ := P661.end_small hv hε
  obtain ⟨h, -, h1, h2, h3⟩ := P488.exists_late ⟨hv.1, hv.2.1, hv.2.2.1⟩ (h := 0) (by simpa using hv.1)
    (δ := min δ₁ (δ/4)) (by positivity)
  have hη : 0 < min ε (δ/8) := by positivity
  filter_upwards [hJ h h1 _ hη, (hPt.const_div_atTop 2).eventually (gt_mem_nhds (show 0 < δ/4 by positivity))]
    with n ⟨l, h4, h5⟩ h6
  by_cases hdip : Dip (P n) δ ε (b n) (w n)
  · exact .inl hdip
  right
  have hP0 : 0 < P n := by linarith [hP n]
  refine ⟨truncIso l h, abs_truncIso_sub_le fun t ht => ((h4 t ht).trans_le (min_le_left _ _)).le, fun t => ?_⟩
  rw [P661.sidesPath_apply (hP n), limPath_one, truncIso_apply]
  refine (P661.dist_vec _ _ _ _).trans ?_
  rcases le_total t h with ht | ht
  · rw [truncFun_of_le _ ht]
    obtain ⟨a1, a2⟩ := sides_near (hP n) (hc n) ((h5 t ht).trans_le (min_le_left _ _))
    linarith
  · rw [truncFun_of_ge _ ht]
    set j := ⌊(l h + (t - h)) / P163.clockMesh (P n)⌋₊
    have hij : ⌊l h / P163.clockMesh (P n)⌋₊ ≤ j :=
      Nat.floor_mono (div_le_div_of_nonneg_right le_self_add zero_le)
    have a1 := (abs_le.1 (P488.sum_word (hP n) (hc n _) (h5 h le_rfl))).2
    have a2 : ((c n ⌊l h / P163.clockMesh (P n)⌋₊).perimeter : ℝ) ≤ δ * P n := by
      rw [← div_le_iff₀ hP0]
      linarith [min_le_right ε (δ/8), min_le_right δ₁ (δ/4)]
    have a3 : ((c n j).perimeter : ℝ) < ε * P n := by
      by_contra hcon
      exact hdip ⟨_, j, _, _, hij, hc n _, hc n j, a2, not_lt.1 hcon⟩
    rw [P488.perimeter_sides] at a3
    simp only [SideLengths.get] at a3
    have b1 : (0:ℝ) ≤ (c n j).left := by positivity
    have b2 : (0:ℝ) ≤ (c n j).right := by positivity
    have b3 : ((c n j).left : ℝ) / P n ≤ ε := by rw [div_le_iff₀ hP0]; linarith
    have b4 : ((c n j).right : ℝ) / P n ≤ ε := by rw [div_le_iff₀ hP0]; linarith
    have b5 : 0 ≤ ((c n j).left : ℝ) / P n := by positivity
    have b6 : 0 ≤ ((c n j).right : ℝ) / P n := by positivity
    have hth : (h:ℝ) ≤ t := by exact_mod_cast ht
    obtain ⟨d1, d2⟩ := hd t (by linarith [min_le_left δ₁ (δ/4)])
    rw [abs_le] at d1 d2
    have e1 : |((c n j).left : ℝ) / P n - (v.2.val t).1| ≤ 2 * ε := abs_le.2 ⟨by linarith, by linarith⟩
    have e2 : |((c n j).right : ℝ) / P n - (v.2.val t).2| ≤ 2 * ε := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- Nearness after a change of time is nearness in the metric. -/
theorem close_edist (z : S12.SidePath) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ m : ℕ, ∀ m' ≥ m, ∀ y : S12.SidePath,
    (∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ (1/2)^m') ∧ ∀ t, dist (y (l t)) (z t) ≤ 4 * (1/2)^m') →
      edist y z < ε := by
  by_contra hcon
  push Not at hcon
  choose k hk y hex hy using hcon
  choose l hl hd using hex
  have hhalf : Tendsto (fun m : ℕ => 4 * (1/2:ℝ)^(k m)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 4
    rw [mul_zero] at h
    exact h.comp (tendsto_atTop_mono hk tendsto_id)
  have h : Tendsto y atTop (𝓝 z) := by
    refine CadlagPath.tendsto_iff_forall_timeChange.2 fun e he T => ?_
    filter_upwards [hhalf.eventually (gt_mem_nhds he)] with m hm
    have : (0:ℝ) < (1/2)^(k m) := by positivity
    exact ⟨l m, fun t => (hl m t).trans (by linarith), fun t _ => (hd m t).trans hm.le⟩
  obtain ⟨m, hm⟩ := (EMetric.tendsto_nhds.1 h ε hε).exists
  exact absurd hm (not_lt.2 (hy m))

end CriticalFK.P1661
