import CriticalFK.P166Cut

/-! The time change maps the swallowing time to the step after the discrete fork. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

lemma count_lt {P : ℝ} (hP : 1 < P) {t : ℝ≥0} {i : ℕ} :
    t < (i + 1 : ℕ) * P164.mesh P → count P t ≤ i := by
  intro h
  refine Nat.lt_succ_iff.1 ((Nat.floor_lt zero_le).2 ?_)
  exact (div_lt_iff₀ (P164.mesh_pos hP)).2 h

lemma count_ge {P : ℝ} (hP : 1 < P) {t : ℝ≥0} {i : ℕ} (h : i ≤ count P t) :
    (i : ℕ) * P164.mesh P ≤ t :=
  (le_div_iff₀ (P164.mesh_pos hP)).1 ((Nat.le_floor_iff zero_le).1 h)

lemma count_add {P : ℝ} (hP : 1 < P) (i : ℕ) (s : ℝ≥0) :
    count P ((i : ℕ) * P164.mesh P + s) = i + count P s := by
  unfold count
  change ⌊((i : ℕ) * P164.mesh P + s) / P164.mesh P⌋₊ = i + ⌊s / P164.mesh P⌋₊
  rw [add_div, mul_div_cancel_right₀ _ (P164.mesh_pos hP).ne', add_comm, Nat.floor_add_natCast zero_le,
    add_comm]

lemma count_mesh {P : ℝ} (hP : 1 < P) (i : ℕ) : count P ((i : ℕ) * P164.mesh P) = i := by
  have := count_add hP i 0
  simpa [count] using this

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
  {a : Side} {h : ℕ → ℕ} {u : ℝ} {τ : ℝ≥0}

namespace Swallows
variable (S : Swallows P b w v a h u τ)
include S

variable {i : ℕ → ℕ} {d : ℕ → SideLengths} {j : ℕ → ℕ} {c : ℕ → SideLengths}
  (hF : ∀ᶠ n in atTop, ForkAt (b n) (w n) a (h n) (i n) (d n) (j n) (c n))
  (ht : Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (τ : ℝ)))
  (hd : Tendsto (fun n => ((d n).get a : ℝ) / P n) atTop (𝓝 (S07.sideLeft v (continuumSide a) τ)))
  (hj : Tendsto (fun n => (j n : ℝ) / P n) atTop
      (𝓝 (S07.sideLeft v (continuumSide a) τ - S07.sidePath v (continuumSide a) τ)))
include hF ht hd hj

theorem cut_time {H : ℝ≥0} (h1 : τ < H) (h2 : (H : ℝ≥0∞) < v.1) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ H, |(l t : ℝ) - t| < ε) →
      (∀ t ≤ H, dist (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) (v.2.val t) < ε) →
      l τ = (i n + 1 : ℕ) * P164.mesh (P n) := by
  obtain ⟨ε₀, hε₀, hgap⟩ := S.gap
  have hR := S.value_lt
  set R := S07.sidePath v (continuumSide a) τ with hRdef
  have hH : (0 : ℝ) < H - τ := sub_pos.2 (NNReal.coe_lt_coe.2 h1)
  let ε : ℝ := min ((H - τ) / 2) (min (ε₀ / 2) ((u - R) / 4))
  have hεa : ε ≤ (H - τ) / 2 := min_le_left _ _
  have hεb : ε ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ (u - R) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine ⟨ε, hε, ?_⟩
  have hval : Tendsto (fun n => ((d n).get a : ℝ) / P n - (j n : ℝ) / P n - 2 / P n) atTop (𝓝 R) := by
    have := (hd.sub hj).sub (P164.tendsto_const_div S.top 2)
    simpa using this
  filter_upwards [hF, S.inside, ht.eventually_lt_const (show (τ : ℝ) < τ + (H - τ) / 2 by linarith),
    hval.eventually_lt_const (show R < R + (u - R) / 4 by linarith),
    S.lim.eventually_const_lt (show u - (u - R) / 4 < u by linarith)] with n F hb htn hvn hhn l l1 l2
  have hPn : 0 < P n := by linarith [S.one n]
  have hside : ∀ t ≤ H, |((b n).get a + (disp (w n) a (count (P n) (l t)) : ℤ) : ℝ) / P n -
      S07.sidePath v (continuumSide a) t| < ε := fun t ht => by
    rw [← path_eval (S.one n)]
    exact (side_le_dist _ _ _).trans_lt (l2 t ht)
  have hafter : ((b n).get a + (disp (w n) a (i n + 1) : ℤ) : ℝ) / P n < R + (u - R) / 4 := by
    have : ((b n).get a + (disp (w n) a (i n + 1) : ℤ) : ℝ) = (d n).get a - j n - 2 := by
      exact_mod_cast F.after
    rw [this, sub_div, sub_div]; exact hvn
  apply le_antisymm
  · -- the discrete fork is not before
    rw [← l.le_symm_apply]
    set s := l.symm ((i n + 1 : ℕ) * P164.mesh (P n)) with hs
    have hls : l s = (i n + 1 : ℕ) * P164.mesh (P n) := l.apply_symm_apply _
    have hsH : s ≤ H := by
      by_contra hlt
      have h3 : l H < l s := l.strictMono (not_le.1 hlt)
      have h4 := (abs_lt.1 (l1 H le_rfl)).1
      rw [hls, ← NNReal.coe_lt_coe, mesh_succ (S.one n)] at h3
      linarith
    by_contra hlt
    have h3 := hgap s (not_le.1 hlt)
    have h4 := (abs_lt.1 (hside s hsH)).1
    rw [hls, count_mesh (S.one n)] at h4
    linarith
  · refine count_ge (S.one n) ?_
    by_contra hlt
    have h3 := F.high_le hb (count (P n) (l τ)) (by omega)
    have h4 := (abs_lt.1 (hside τ h1.le)).2
    have h5 : (h n : ℝ) / P n < ((b n).get a + (disp (w n) a (count (P n) (l τ)) : ℤ) : ℝ) / P n := by
      rw [div_lt_div_iff_of_pos_right hPn]; exact_mod_cast h3
    linarith

/-- The other side just before the fork. -/
theorem other_limit : Tendsto (fun n => ((d n).get a.other : ℝ) / P n) atTop
    (𝓝 (S07.sideLeft v (continuumSide a.other) τ)) := by
  obtain ⟨H, hH1, hH2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 S.time_lt
  have hH1' : τ < H := by exact_mod_cast hH1
  obtain ⟨ε₁, hε₁, hcut⟩ := S.cut_time hF ht hd hj hH1' hH2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hl := (side_cadlag v (continuumSide a.other)).tendsto_nhdsLT_leftLim τ
  obtain ⟨g, hg, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' S.time_pos).mp
    (hl (Metric.ball_mem_nhds _ (half_pos hε)))
  have hg' : (g : ℝ) < τ := NNReal.coe_lt_coe.2 hg
  have hmesh : Tendsto (fun n => stepTime (P n) (i n) - (P164.mesh (P n) : ℝ)) atTop (𝓝 (τ - 0)) :=
    ht.sub (mesh_tendsto S.one S.top)
  rw [sub_zero] at hmesh
  let ε' := min ε₁ (min (ε / 2) ((τ - g) / 2))
  have hε' : 0 < ε' := lt_min hε₁ (lt_min (half_pos hε) (by linarith))
  filter_upwards [hF, hcut, S.marked.1 H hH2 ε' hε',
    hmesh.eventually_const_lt (show (τ : ℝ) - (τ - g) / 2 < τ by linarith)] with n F hc ⟨l, l1, l2⟩ hm
  have hP := S.one n
  have hlτ := hc l (fun t ht => (l1 t ht).trans_le (min_le_left _ _))
    (fun t ht => (l2 t ht).trans_le (min_le_left _ _))
  set s := l.symm ((i n : ℕ) * P164.mesh (P n)) with hs
  have hls : l s = (i n : ℕ) * P164.mesh (P n) := l.apply_symm_apply _
  have hst : s < τ := by
    rw [← l.lt_iff_lt, hls, hlτ]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) (P164.mesh_pos hP)
  have hgs : g < s := by
    by_contra hle
    have h3 : l s ≤ l g := l.monotone (not_lt.1 hle)
    have h4 := (abs_lt.1 (l1 g (hg.le.trans hH1'.le))).2
    have h5 : ε' ≤ (τ - g) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h6 : ((l s : ℝ≥0) : ℝ) = stepTime (P n) (i n) - (P164.mesh (P n) : ℝ) := by
      rw [← mesh_succ hP, hls]; push_cast; ring
    have h7 : ((l s : ℝ≥0) : ℝ) ≤ l g := NNReal.coe_le_coe.2 h3
    linarith
  have h1 : dist (S07.sidePath v (continuumSide a.other) s)
      (S07.sideLeft v (continuumSide a.other) τ) < ε / 2 := hsub ⟨hgs, hst⟩
  have h2 := (side_le_dist (continuumSide a.other) _ _).trans_lt (l2 s (hst.le.trans hH1'.le))
  rw [hls, path_eval hP, count_mesh hP] at h2
  have h3 := before_get _ _ a.other _ _ F.before
  have h4 : ((d n).get a.other : ℝ) = (b n).get a.other + (disp (w n) a.other (i n) : ℤ) := by
    exact_mod_cast h3
  rw [h4]
  refine (dist_triangle _ (S07.sidePath v (continuumSide a.other) s) _).trans_lt ?_
  have h5 : ε' ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  rw [Real.dist_eq]
  have : |((b n).get a.other + (disp (w n) a.other (i n) : ℤ) : ℝ) / P n -
    S07.sidePath v (continuumSide a.other) s| < ε' := h2
  linarith
end Swallows

end CriticalFK.P166
