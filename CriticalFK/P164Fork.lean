import CriticalFK.P164ForkPath
import CriticalFK.P164Ladder

/-! Clause 3 of P5.11a, repaired: the discrete fork is the matched bridge. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P164
open S08 F14

/-- Before the matched index all discrete lengths stay above the label. -/
lemma before_fork_high {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} (hP : ∀ n, 1 < P n)
    (hX : PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v)
    {a : Side} {h : ℕ → ℕ} {u L ε₀ : ℝ} {τ : ℝ≥0}
    (hh : Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u))
    (hτT : (τ : ℝ≥0∞) < v.1) (hε₀ : 0 < ε₀) (huL : u < L)
    (hpre : ∀ t < τ, u + ε₀ ≤ S07.sidePath v (continuumSide a) t)
    (hat : S07.sidePath v (continuumSide a) τ < u)
    {i : ℕ → ℕ} {c : ℕ → SideLengths}
    (hc : ∀ᶠ n in atTop, beforeLengths (b n) (w n) (i n) = some (c n))
    (ht : Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (τ : ℝ)))
    (hcL : Tendsto (fun n => ((c n).get a : ℝ) / P n) atTop (𝓝 L)) :
    ∀ᶠ n in atTop, ∀ m < i n, ∀ d, beforeLengths (b n) (w n) (m + 1) = some d →
      h n < d.get a := by
  have hcad : IsCadlag (S07.sidePath v (continuumSide a)) := coord_cadlag _ v.2
  obtain ⟨H, hτH, hHT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hτT
  have hτH' : τ < H := ENNReal.coe_lt_coe.mp hτH
  have hr : Tendsto (S07.sidePath v (continuumSide a)) (𝓝[>] τ)
      (𝓝 (S07.sidePath v (continuumSide a) τ)) := hcad.isRightContinuous τ
  obtain ⟨e, he, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hτH').mp
    ((hr.eventually_lt_const hat).and (Ioo_mem_nhdsGT hτH'))
  obtain ⟨r, hr1, hr2⟩ := exists_between (show τ < e from he)
  have hlow : ∀ t, τ ≤ t → t ≤ r → S07.sidePath v (continuumSide a) t < u := by
    intro t h1 h2
    rcases h1.eq_or_lt with h | h
    · rw [← h]; exact hat
    · exact (hsub ⟨h, h2.trans_lt hr2⟩).1
  have hrH : r ≤ H := (hsub ⟨hr1, hr2⟩).2.2.le
  have hδ : (0 : ℝ) < r - τ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hr1)
  let ε : ℝ := min ((r - τ) / 2) (min (ε₀ / 2) ((L - u) / 2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hεa : ε ≤ (r - τ) / 2 := min_le_left _ _
  have hεb : ε ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ (L - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hX H hHT ε hε, hc,
    ht.eventually_lt_const (show (τ : ℝ) < τ + (r - τ) / 2 by linarith),
    hcL.eventually_const_lt (show u + (L - u) / 2 < L by linarith),
    hh.eventually_lt_const (show u < u + ε₀ / 2 by linarith)] with n hl hcn htn hLn hhn
  obtain ⟨l, hl1, hl2⟩ := hl
  have hPn : 0 < P n := by linarith [hP n]
  have hcoord : ∀ t ≤ H, |S07.coordinate (continuumSide a)
      (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) -
        S07.sidePath v (continuumSide a) t| < ε :=
    fun t ht => (coordinate_dist _ _ _).trans_lt (hl2 t ht)
  let s : ℝ≥0 := l.symm (i n * mesh (P n))
  have hls : l s = i n * mesh (P n) := l.apply_symm_apply _
  have hsr : s < r := by
    by_contra hge
    push Not at hge
    have h1 : l r ≤ l s := l.monotone hge
    have h2 := (abs_lt.mp (hl1 r hrH)).1
    have h3 : (l r : ℝ) ≤ l s := NNReal.coe_le_coe.mpr h1
    have h4 := mesh_le_stepTime (hP n) (i n)
    rw [hls] at h3
    linarith
  have hsτ : s < τ := by
    by_contra hge
    push Not at hge
    have h1 := hlow s hge hsr.le
    have h2 := (abs_lt.mp (hcoord s (hsr.le.trans hrH))).2
    rw [hls, before_path (hP n) hcn] at h2
    linarith
  intro m hm d hd
  let q : ℝ≥0 := l.symm ((m + 1 : ℕ) * mesh (P n))
  have hlq : l q = (m + 1 : ℕ) * mesh (P n) := l.apply_symm_apply _
  have hqs : q ≤ s := l.symm.monotone
    (mul_le_mul_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hm)) _)
  have hqτ := hqs.trans_lt hsτ
  have h1 := hpre q hqτ
  have h2 := (abs_lt.mp (hcoord q (hqτ.le.trans hτH'.le))).1
  rw [hlq, before_path (hP n) hd] at h2
  have h3 : (h n : ℝ) / P n < (d.get a : ℝ) / P n := by linarith
  exact_mod_cast (div_lt_div_iff_of_pos_right hPn).mp h3

lemma tendsto_const_div {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (k : ℝ) :
    Tendsto (fun n => k / P n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP

/-- A macroscopic downward step is a bridge. -/
lemma eventually_bridge {P : ℕ → ℝ} (hP1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop)
    {st : ℕ → Step} {a : Side} {J : ℝ} (hJ : J < 0)
    (hside : ∀ᶠ n in atTop, (st n).side = a)
    (hinc : Tendsto (fun n => ((st n).increment : ℝ) / P n) atTop (𝓝 J)) :
    ∀ᶠ n in atTop, st n = .bridge a (st n).child := by
  filter_upwards [hside, hinc.eventually_lt_const (show J < J / 2 by linarith),
    (tendsto_const_div hP (-2)).eventually_const_lt (show J / 2 < 0 by linarith)] with n h1 h2 h3
  have hPn : 0 < P n := by linarith [hP1 n]
  cases hs : st n with
  | bridge s j => rw [hs] at h1; simp only [Step.side] at h1; rw [h1]; rfl
  | face s runs =>
    exfalso
    rw [hs] at h2
    have h4 := (div_lt_div_iff_of_pos_right hPn).mp (h2.trans h3)
    simp only [Step.increment] at h4
    push_cast at h4
    have : (0 : ℝ) ≤ runs.length := Nat.cast_nonneg _
    linarith

/-- Strict fork transmission when the value after the swallowing jump is positive. -/
theorem fork_transmission {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} (hP1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop)
    (hM : MarkedPreterminal P b w v) {a : Side} {h : ℕ → ℕ} {u : ℝ}
    (hh : Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u))
    (hS : StrictSwallow v (continuumSide a) u)
    (hR0 : 0 < S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal) :
    ∃ i : ℕ → ℕ, ∃ c : ℕ → SideLengths, ∃ step : ℕ → F14.Step,
      (∀ᶠ n in atTop, forkData (b n) (w n) a (h n) = some (i n, c n, step n)) ∧
      Tendsto (fun n => stepTime (P n) (i n)) atTop
        (𝓝 ((swallowingTime v (continuumSide a) u).toNNReal : ℝ)) ∧
      Tendsto (fun n => ((c n).left : ℝ) / P n) atTop (𝓝 (forkSplit v a u).1) ∧
      Tendsto (fun n => ((c n).right : ℝ) / P n) atTop (𝓝 (forkSplit v a u).2) := by
  obtain ⟨hτT, hτ0, huL, hRu, hcomp⟩ := hS
  have hτtop : swallowingTime v (continuumSide a) u ≠ ⊤ := (hτT.trans_le le_top).ne
  have hsplit : (forkSplit v a u) = match a with
    | .left => (S07.sideLeft v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal - u,
        u - S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal)
    | .right => (u - S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal,
        S07.sideLeft v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal - u) := by
    cases a <;> rfl
  have hτc := ENNReal.coe_toNNReal hτtop
  have hτ0' := ENNReal.toNNReal_pos hτ0.ne' hτtop
  rw [hsplit]
  clear hsplit
  rw [← hτc] at hcomp hτT
  set τ := (swallowingTime v (continuumSide a) u).toNNReal
  set L := S07.sideLeft v (continuumSide a) τ with hL
  set R := S07.sidePath v (continuumSide a) τ with hR
  have hcad : IsCadlag (S07.sidePath v (continuumSide a)) := coord_cadlag _ v.2
  have hjump : S07.sideJump v (continuumSide a) τ = R - L := rfl
  -- uniform gap before the swallowing time
  obtain ⟨ε₀, hε₀, hpre⟩ : ∃ ε₀ > (0 : ℝ), ∀ t < τ,
      u + ε₀ ≤ S07.sidePath v (continuumSide a) t := by
    have hl : Tendsto (S07.sidePath v (continuumSide a)) (𝓝[<] τ) (𝓝 L) :=
      hcad.tendsto_nhdsLT_leftLim τ
    obtain ⟨g, hg, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτ0').mp
      (hl.eventually_const_lt (show (u + L) / 2 < L by linarith))
    obtain ⟨r, hr1, hr2⟩ := exists_between (show g < τ from hg)
    obtain ⟨ε, hε, hr⟩ := hcomp r (ENNReal.coe_lt_coe.mpr hr2)
    refine ⟨min ε ((L - u) / 2), lt_min hε (by linarith), fun t ht => ?_⟩
    rcases le_or_gt t r with h1 | h1
    · linarith [(hr t h1).1, min_le_left ε ((L - u) / 2)]
    · have : (u + L) / 2 < S07.sidePath v (continuumSide a) t := hsub ⟨hr1.trans h1, ht⟩
      linarith [min_le_right ε ((L - u) / 2)]
  obtain ⟨i, st, bef, hev, htime, hinc, hchild, hbef, -⟩ := hM.2 τ a
    ⟨hτ0', hτT, by change S07.sideJump v (continuumSide a) τ ≠ 0; rw [hjump]; linarith⟩
  rw [hjump] at hinc hchild
  rw [abs_of_neg (by linarith : R - L < 0), neg_sub] at hchild
  have hbridge := eventually_bridge hP1 hP (a := a) (by linarith : R - L < 0)
    (hev.mono fun n h => h.2.2.1) hinc
  have hfirst := before_fork_high hP1 hM.1 hh hτT hε₀ huL hpre hRu
    (hev.mono fun n h => h.2.1) htime hbef
  have h2P := tendsto_const_div hP 2
  -- the three strict inequalities
  have hineq : ∀ᶠ n in atTop, (st n).child + 2 ≤ (bef n).get a ∧
      (bef n).get a - (st n).child < h n ∧ h n < (bef n).get a := by
    have e1 : Tendsto (fun n => ((st n).child : ℝ) / P n + 2 / P n) atTop (𝓝 (L - R + 0)) :=
      hchild.add h2P
    have e2 : Tendsto (fun n => ((bef n).get a : ℝ) / P n - ((st n).child : ℝ) / P n) atTop
      (𝓝 (L - (L - R))) := hbef.sub hchild
    filter_upwards [e1.eventually_lt hbef (by linarith), e2.eventually_lt hh (by linarith),
      hh.eventually_lt hbef huL] with n h1 h2 h3
    have hPn : 0 < P n := by linarith [hP1 n]
    rw [← add_div, div_lt_div_iff_of_pos_right hPn] at h1
    rw [← sub_div, div_lt_div_iff_of_pos_right hPn] at h2
    rw [div_lt_div_iff_of_pos_right hPn] at h3
    have h1' : (st n).child + 2 < (bef n).get a := by exact_mod_cast h1
    have h2' : (bef n).get a < h n + (st n).child := by
      have : ((bef n).get a : ℝ) < h n + (st n).child := by linarith
      exact_mod_cast this
    have h3' : h n < (bef n).get a := by exact_mod_cast h3
    omega
  let c : ℕ → SideLengths := fun n => ((bef n).set a ((bef n).get a - h n - 1)).set a.other
    (h n - ((bef n).get a - (st n).child) - 1)
  have hx : Tendsto (fun n => (((bef n).get a - h n - 1 : ℕ) : ℝ) / P n) atTop (𝓝 (L - u)) := by
    have := (hbef.sub hh).sub (tendsto_const_div hP 1)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hineq] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hy : Tendsto (fun n => ((h n - ((bef n).get a - (st n).child) - 1 : ℕ) : ℝ) / P n) atTop
      (𝓝 (u - R)) := by
    have := (hh.sub (hbef.sub hchild)).sub (tendsto_const_div hP 1)
    rw [show u - (L - (L - R)) - 0 = u - R by ring] at this
    refine this.congr' ?_
    filter_upwards [hineq] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  refine ⟨i, c, fun n => .bridge a.other ((bef n).perimeter - (st n).child - 2), ?_, htime, ?_, ?_⟩
  · filter_upwards [hev, hbridge, hfirst, hineq] with n h1 h2 h3 h4
    exact fork_eq h1.2.1 (h1.1.trans (congrArg some h2)) h4.1 h4.2.1 h4.2.2 h3
  · cases a
    · exact hx
    · exact hy
  · cases a
    · exact hy
    · exact hx

/-- Clause 3 of P5.11a (with the positivity hypothesis). -/
theorem strictForkTransmission : S08.StrictForkTransmission := by
  intro P b w v hP1 hP hM hpos a h u hh _ _ hS
  refine fork_transmission hP1 hP hM hh hS ?_
  have hτ : ((swallowingTime v (continuumSide a) u).toNNReal : ℝ≥0∞) < v.1 := by
    rw [ENNReal.coe_toNNReal (hS.1.trans_le le_top).ne]; exact hS.1
  have := hpos _ hτ
  cases a
  · exact this.1
  · exact this.2

#print axioms strictForkTransmission

end CriticalFK.P164
