import CriticalFK.P166CutTime
import CriticalFK.P166GlueTime
import CriticalFK.S08DefsFamilies

/-! **Marks of a redirected route** from the marks of its parent and of the child. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- Only the late terms matter. -/
lemma marked_congr {P : ℕ → ℝ} {b b' : ℕ → SideLengths} {w w' : ℕ → PeelingSequence}
    {v : S07.CornerPath} (hb : ∀ᶠ n in atTop, b n = b' n) (hw : ∀ᶠ n in atTop, w n = w' n)
    (H : MarkedPreterminal P b w v) : MarkedPreterminal P b' w' v := by
  refine ⟨fun T hT ε hε => ?_, fun t e hj => ?_⟩
  · filter_upwards [H.1 T hT ε hε, hb, hw] with n h1 h2 h3
    rw [← h2, ← h3]; exact h1
  · obtain ⟨i, s, d, h1, h2, h3, h4, h5, h6⟩ := H.2 t e hj
    refine ⟨i, s, d, ?_, h2, h3, h4, h5, h6⟩
    filter_upwards [h1, hb, hw] with n g1 g2 g3
    rw [← g2, ← g3]; exact g1

lemma stepTime_add (P : ℝ) (i m : ℕ) : stepTime P (i + 1 + m) = stepTime P i + stepTime P m := by
  unfold stepTime; push_cast; ring

/-- Translation of a discrete side by the redirection. -/
lemma redirect_side (d : SideLengths) (a e : Side) {h : ℕ} (H : h < d.get a) :
    ((redirectStart d a h).get e : ℝ) = d.get e + moved a e ((h : ℝ) + 1) := by
  unfold moved
  by_cases he : e = a
  · subst he
    rw [redirect_get, ite_eq_left rfl, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  · obtain rfl := eq_other he
    rw [redirect_get_other, ite_eq_right he]; push_cast; ring

lemma moved_div (a e : Side) (x y : ℝ) : moved a e x / y = moved a e (x / y) := by
  unfold moved; split_ifs <;> ring
lemma moved_sub (a e : Side) (x y : ℝ) : |moved a e x - moved a e y| = |x - y| := by
  unfold moved
  split_ifs
  · rw [neg_sub_neg, abs_sub_comm]
  · rfl

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
  {a : Side} {h : ℕ → ℕ} {u : ℝ} {τ : ℝ≥0}

/-- The start of the limit is the limit of the starts. -/
lemma start_of_marked (hP : ∀ n, 1 < P n) (H : PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v)
    (hv : 0 < v.1) {z : ℝ × ℝ} (h1 : Tendsto (fun n => ((b n).left : ℝ) / P n) atTop (𝓝 z.1))
    (h2 : Tendsto (fun n => ((b n).right : ℝ) / P n) atTop (𝓝 z.2)) : v.2.val 0 = z := by
  have h3 : Tendsto (fun n => vectorEval (sequencePath (P n) (b n) (w n)) 0) atTop
      (𝓝 (v.2.val 0)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [H 0 (by exact_mod_cast hv) ε hε] with n ⟨l, _, l2⟩
    have hl : l 0 = 0 := l.map_bot
    have := l2 0 le_rfl
    rwa [hl] at this
  have h4 : Tendsto (fun n => vectorEval (sequencePath (P n) (b n) (w n)) 0) atTop (𝓝 z) := by
    refine (h1.prodMk_nhds h2).congr fun n => ?_
    have hc : count (P n) 0 = 0 := by simp [count]
    have e : ∀ e : Side, S07.coordinate (continuumSide e) (vectorEval (sequencePath (P n) (b n) (w n)) 0) =
        ((b n).get e : ℝ) / P n := fun e => by
      rw [path_eval (hP n), hc]; simp [disp]
    exact (Prod.ext (e .left) (e .right)).symm
  exact tendsto_nhds_unique h3 h4

theorem Swallows.concat_path (S : Swallows P b w v a h u τ) {child : ℕ → PeelingSequence}
    {vc : S07.CornerPath} {i : ℕ → ℕ} {d : ℕ → SideLengths} {j : ℕ → ℕ}
    {c : ℕ → SideLengths} (hF : ∀ᶠ n in atTop, ForkAt (b n) (w n) a (h n) (i n) (d n) (j n) (c n) ∧
      forkData (b n) (w n) a (h n) =
        some (i n, c n, .bridge a.other ((d n).perimeter - j n - 2)))
    (hcut : ∀ H : ℝ≥0, τ < H → (H : ℝ≥0∞) < v.1 →
      ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ H, |(l t : ℝ) - t| < ε) →
      (∀ t ≤ H, dist (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) (v.2.val t) < ε) →
      l τ = (i n + 1 : ℕ) * P164.mesh (P n))
    (hm : PreterminalJ1 (fun n => sequencePath (P n) (c n) (child n)) vc) :
    PreterminalJ1 (fun n => sequencePath (P n) (redirectStart (b n) a (h n))
      (redirectSequence (b n) (w n) (child n) a (h n))) (redirectCorner v vc a u) := by
  intro T hT ε hε
  have hτ := S.time
  have hT' : (T : ℝ≥0∞) < (τ : ℝ≥0∞) + vc.1 := by
    have : (redirectCorner v vc a u).1 = (τ : ℝ≥0∞) + vc.1 := by rw [← hτ]; rfl
    rwa [this] at hT
  have hchild : ∀ᶠ n in atTop, ∃ k : ℝ≥0 ≃o ℝ≥0, τ ≤ T →
      (∀ t ≤ T - τ, |(k t : ℝ) - t| < ε / 2) ∧ ∀ t ≤ T - τ,
        dist (vectorEval (sequencePath (P n) (c n) (child n)) (k t)) (vc.2.val t) < ε / 2 := by
    by_cases h1 : τ ≤ T
    · have hr : ((T - τ : ℝ≥0) : ℝ≥0∞) < vc.1 := by
        rw [ENNReal.coe_sub]
        exact (ENNReal.sub_lt_iff_lt_left ENNReal.coe_ne_top (by exact_mod_cast h1)).2 hT'
      filter_upwards [hm _ hr (ε / 2) (half_pos hε)] with n ⟨k, k1, k2⟩
      exact ⟨k, fun _ => ⟨k1, k2⟩⟩
    · exact .of_forall fun n => ⟨OrderIso.refl _, fun h => absurd h h1⟩
  obtain ⟨H, hH1, hH2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 S.time_lt
  have hH1' : τ < H := by exact_mod_cast hH1
  obtain ⟨ε₁, hε₁, hc⟩ := hcut H hH1' hH2
  have hmin : 0 < min ε₁ (ε / 2) := lt_min hε₁ (half_pos hε)
  have hshift : Tendsto (fun n => ((h n : ℝ) + 1) / P n) atTop (𝓝 u) := by
    simpa [add_div] using S.lim.add (P164.tendsto_const_div S.top 1)
  filter_upwards [hF, S.inside, hc, S.marked.1 H hH2 _ hmin, hchild,
    Metric.tendsto_nhds.1 hshift _ (half_pos hε)] with n ⟨F, hf⟩ hb hcn ⟨l, l1, l2⟩ ⟨k, hk⟩ hsn
  have hP := S.one n
  have hPn : 0 < P n := by linarith
  have hlτ := hcn l (fun t ht => (l1 t ht).trans_le (min_le_left _ _))
    (fun t ht => (l2 t ht).trans_le (min_le_left _ _))
  refine ⟨glue l k τ, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t τ with h1 | h1
    · rw [glue_lt l k h1]
      have := (l1 t (h1.le.trans hH1'.le)).trans_le (min_le_right _ _)
      linarith
    · rw [glue_ge l k h1]
      have e1 := (l1 τ hH1'.le).trans_le (min_le_right _ _)
      have e2 := (hk (h1.trans ht)).1 (t - τ) (tsub_le_tsub_right ht τ)
      have e3 : ((t - τ : ℝ≥0) : ℝ) = t - τ := NNReal.coe_sub h1
      rw [e3] at e2
      rw [NNReal.coe_add]
      have := abs_add_le ((l τ : ℝ) - τ) ((k (t - τ) : ℝ) - (t - τ))
      rw [show (l τ : ℝ) - τ + ((k (t - τ) : ℝ) - (t - τ)) = l τ + k (t - τ) - t by ring] at this
      linarith
  · rcases lt_or_ge t τ with h1 | h1
    · rw [glue_lt l k h1, redirect_before hτ h1]
      have hct : count (P n) (l t) ≤ i n := count_lt hP (by rw [← hlτ]; exact l.strictMono h1)
      have hd := (l2 t (h1.le.trans hH1'.le)).trans_le (min_le_right _ _)
      have key : ∀ e : Side, |S07.coordinate (continuumSide e) (vectorEval (sequencePath (P n)
          (redirectStart (b n) a (h n)) (redirectSequence (b n) (w n) (child n) a (h n))) (l t)) -
          S07.coordinate (continuumSide e) (redirectSplit (v.2.val t) a u)| ≤
          dist (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) (v.2.val t) +
            |((h n : ℝ) + 1) / P n - u| := by
        intro e
        have h2 := side_le_dist (continuumSide e)
          (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) (v.2.val t)
        rw [path_eval hP] at h2 ⊢
        rw [disp_congr (fun m hm => F.redirect_lt (hm.trans_le hct)), split_side,
          redirect_side _ a e hb, ← moved_sub a e (((h n : ℝ) + 1) / P n) u, ← moved_div]
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h2 le_rfl))
        congr 1; ring
      refine (dist_le_sides a (key a) (key a.other)).trans_lt ?_
      rw [Real.dist_eq] at hsn
      linarith
    · rw [glue_ge l k h1, redirect_later hτ h1, hlτ]
      have e2 := (hk (h1.trans ht)).2 (t - τ) (tsub_le_tsub_right ht τ)
      have : vectorEval (sequencePath (P n) (redirectStart (b n) a (h n))
          (redirectSequence (b n) (w n) (child n) a (h n)))
          ((i n + 1 : ℕ) * P164.mesh (P n) + k (t - τ)) =
          vectorEval (sequencePath (P n) (c n) (child n)) (k (t - τ)) := by
        have hs : ∀ e : Side, S07.coordinate (continuumSide e) (vectorEval (sequencePath (P n)
            (redirectStart (b n) a (h n)) (redirectSequence (b n) (w n) (child n) a (h n)))
            ((i n + 1 : ℕ) * P164.mesh (P n) + k (t - τ))) =
            S07.coordinate (continuumSide e) (vectorEval (sequencePath (P n) (c n) (child n))
              (k (t - τ))) := by
          intro e
          rw [path_eval hP, path_eval hP, count_add hP]
          have := F.disp_after hf hb e (count (P n) (k (t - τ))) (child := child n)
          congr 1; exact_mod_cast this
        exact Prod.ext (hs .left) (hs .right)
      rw [this]; linarith

/-- **Concatenation of matched routes at a strict fork.** -/
theorem Swallows.concat (S : Swallows P b w v a h u τ) {child : ℕ → PeelingSequence}
    {vc : S07.CornerPath}
    (hm : MarkedPreterminal P (fun n => childDiscreteStart (b n) (w n) (some ⟨a, h n⟩)) child vc) :
    MarkedPreterminal P (fun n => redirectStart (b n) a (h n))
      (fun n => redirectSequence (b n) (w n) (child n) a (h n)) (redirectCorner v vc a u) := by
  obtain ⟨i, d, j, c, hF, ht, hc1, hc2, hd, hj⟩ := S.exists_fork
  have hF' := hF.mono fun n hn => hn.1
  have hτ := S.time
  replace hm : MarkedPreterminal P c child vc := by
    refine marked_congr ?_ (.of_forall fun _ => rfl) hm
    filter_upwards [hF] with n hn
    simp [childDiscreteStart, hn.2]
  have hshift : Tendsto (fun n => ((h n : ℝ) + 1) / P n) atTop (𝓝 u) := by
    simpa [add_div] using S.lim.add (P164.tendsto_const_div S.top 1)
  have hmoved : ∀ e : Side, Tendsto (fun n => moved a e (((h n : ℝ) + 1) / P n)) atTop
      (𝓝 (moved a e u)) := fun e => by
    unfold moved; split_ifs
    · exact hshift.neg
    · exact hshift
  refine ⟨S.concat_path hF (fun H h1 h2 => S.cut_time hF' ht hd hj h1 h2) hm.1, fun t e hJ => ?_⟩
  obtain ⟨ht0, htl, hjump⟩ := hJ
  simp only at ht0 htl hjump
  rcases lt_trichotomy t τ with h1 | h1 | h1
  · -- a jump before the fork
    have hsj : S07.sideJump (redirectCorner v vc a u) (continuumSide e) t =
        S07.sideJump v (continuumSide e) t := by
      unfold S07.sideJump
      rw [side_before hτ e h1, left_before hτ e ht0 h1.le]; ring
    rw [hsj] at hjump
    obtain ⟨i', s, d', g1, g2, g3, g4, g5, g6⟩ := S.marked.2 t e
      ⟨ht0, (ENNReal.coe_lt_coe.2 h1).trans S.time_lt, hjump⟩
    have hlt : ∀ᶠ n in atTop, i' n < i n := by
      have h2 : (t : ℝ) < τ := NNReal.coe_lt_coe.2 h1
      filter_upwards [g2.eventually_lt ht h2] with n hn
      have hp := P165.time_pos (S.one n)
      unfold stepTime at hn
      rw [div_lt_div_iff_of_pos_right hp] at hn
      have : (i' n : ℝ) < i n := by linarith
      exact_mod_cast this
    have hdh : ∀ᶠ n in atTop, h n < (d' n).get a := by
      filter_upwards [hF', g1, hlt, S.inside] with n F g hl hb
      have := F.high_le hb (i' n) hl.le
      have := before_get _ _ a _ _ g.2.1
      omega
    refine ⟨i', s, fun n => redirectStart (d' n) a (h n), ?_, g2, by rw [hsj]; exact g3,
      by rw [hsj]; exact g4, ?_, g6⟩
    · filter_upwards [hF', g1, hlt, S.inside] with n F g hl hb
      rw [hsj]
      exact ⟨(F.redirect_lt hl).trans g.1, F.before_at hb hl.le g.2.1, g.2.2⟩
    · rw [left_before hτ e ht0 h1.le]
      refine (g5.add (hmoved e)).congr' ?_
      filter_upwards [hdh] with n hn
      rw [redirect_side _ a e hn, ← moved_div]; ring
  · -- the jump at the fork
    subst h1
    have hvc : 0 < vc.1 := by
      have : (redirectCorner v vc a u).1 = (t : ℝ≥0∞) + vc.1 := by rw [← hτ]; rfl
      rw [this] at htl
      by_contra h0
      rw [nonpos_iff_eq_zero.1 (not_lt.1 h0), add_zero] at htl
      exact lt_irrefl _ htl
    have h0 := start_of_marked S.one hm.1 hvc hc1 hc2
    have hval : ∀ e : Side, S07.sidePath (redirectCorner v vc a u) (continuumSide e) t =
        S07.coordinate (continuumSide e) (forkSplit v a u) := fun e => by
      rw [side_later hτ _ le_rfl, tsub_self]; unfold S07.sidePath; rw [h0]
    have he : e = a.other := by
      refine eq_other fun he => hjump ?_
      subst he
      unfold S07.sideJump
      rw [hval, fork_here hτ, left_before hτ e ht0 le_rfl]
      simp only [moved, ite_true]; ring
    subst he
    have hO := S.other_limit hF' ht hd hj
    set O := S07.sideLeft v (continuumSide a.other) t with hOdef
    set R := S07.sidePath v (continuumSide a) t with hRdef
    set L := S07.sideLeft v (continuumSide a) t with hLdef
    have hO0 : 0 ≤ O := ge_of_tendsto' hO fun n => by
      have := S.one n; positivity
    have hR0 : 0 < R := S.pos
    have hmo : moved a a.other u = u := by simp [moved, other_ne]
    have hsj : S07.sideJump (redirectCorner v vc a u) (continuumSide a.other) t = -(R + O) := by
      unfold S07.sideJump
      rw [hval, fork_other hτ, left_before hτ _ ht0 le_rfl, hmo]; ring
    have hq : ∀ᶠ n in atTop, (((d n).perimeter - j n - 2 : ℕ) : ℝ) =
        (d n).get a + (d n).get a.other - j n := by
      filter_upwards [hF'] with n F
      have h1 := F.size
      have hp : (d n).perimeter = (d n).get a + (d n).get a.other + 2 := by
        cases a <;> simp [SideLengths.perimeter, SideLengths.get, Side.other]; omega
      have : (d n).perimeter - j n - 2 + j n = (d n).get a + (d n).get a.other := by omega
      have : (((d n).perimeter - j n - 2 : ℕ) : ℝ) + j n = (d n).get a + (d n).get a.other := by
        exact_mod_cast this
      linarith
    have hqlim : Tendsto (fun n => (((d n).perimeter - j n - 2 : ℕ) : ℝ) / P n) atTop (𝓝 (R + O)) := by
      have := (hd.add hO).sub hj
      rw [show L + O - (L - R) = R + O by ring] at this
      refine this.congr' ?_
      filter_upwards [hq] with n hn
      rw [hn]; ring
    refine ⟨i, fun n => .bridge a.other ((d n).perimeter - j n - 2),
      fun n => redirectStart (d n) a (h n), ?_, ht, ?_, ?_, ?_, fun ε hε => .of_forall fun n => trivial⟩
    · filter_upwards [hF, S.inside] with n ⟨F, hf⟩ hb
      refine ⟨F.redirect_at hf, F.before_at hb le_rfl F.before, rfl, ?_⟩
      rw [hsj, sign_neg (by linarith : -(R + O) < 0), sign_eq_neg_one_iff]
      simp only [Step.increment]
      push_cast
      have : (0 : ℝ) ≤ (((d n).perimeter - j n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [hsj]
      have := hqlim.neg.sub (P164.tendsto_const_div S.top 2)
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      simp only [Step.increment]
      push_cast; ring
    · rw [hsj, abs_neg, abs_of_pos (by linarith : 0 < R + O)]
      exact hqlim
    · rw [left_before hτ _ ht0 le_rfl]
      refine (hO.add (hmoved a.other)).congr' ?_
      filter_upwards [hF'] with n F
      rw [redirect_side _ a a.other F.high, ← moved_div]; ring
  · -- a jump of the child
    obtain ⟨r, rfl⟩ : ∃ r, t = τ + r := ⟨t - τ, (add_tsub_cancel_of_le h1.le).symm⟩
    have hr : 0 < r := by simpa using h1
    have hsj : S07.sideJump (redirectCorner v vc a u) (continuumSide e) (τ + r) =
        S07.sideJump vc (continuumSide e) r := by
      unfold S07.sideJump
      rw [side_later hτ _ h1.le, left_later hτ _ hr, add_tsub_cancel_left]
    have hrl : (r : ℝ≥0∞) < vc.1 := by
      have : (redirectCorner v vc a u).1 = (τ : ℝ≥0∞) + vc.1 := by rw [← hτ]; rfl
      rw [this, ENNReal.coe_add] at htl
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 htl
    rw [hsj] at hjump
    obtain ⟨i', s, d', g1, g2, g3, g4, g5, g6⟩ := hm.2 r e ⟨hr, hrl, hjump⟩
    refine ⟨fun n => i n + 1 + i' n, s, d', ?_, ?_, by rw [hsj]; exact g3, by rw [hsj]; exact g4,
      by rw [left_later hτ _ hr]; exact g5, g6⟩
    · filter_upwards [hF, S.inside, g1] with n ⟨F, hf⟩ hb g
      rw [hsj]
      exact ⟨(F.redirect_after hf _).trans g.1, (F.before_after hf hb _).trans g.2.1, g.2.2⟩
    · simp only [stepTime_add]
      rw [NNReal.coe_add]
      exact ht.add g2

end CriticalFK.P166
