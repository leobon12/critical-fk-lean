import CriticalFK.P908Good
import CriticalFK.P1067
import CriticalFK.P164Ladder

/-! P1230: two facts about the corner path. A jump never lands at the old minimum (`land_ne`, from `Polarity`), and a height which is
separated from the path is passed by a jump (`swallow_of_sep`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S07 P660 P908

variable {v : CornerPath} {a : Side}

/-- Above a bound of the path before `t` the contour stays above it up to the end of the jump at `t`. -/
theorem contour_ge (hR : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {c : ℝ} (h : ∀ s < t, c ≤ sidePath v a s)
    (h' : c ≤ sidePath v a t) (h0 : 0 < t) {r : ℝ} (hr : r ∈ Icc 1 (contourAfter v a t)) :
    c ≤ contourHeight v a r ∧ (contourHeight v a r = c → ∃ s ≤ t, (s : ℝ≥0∞) < v.1 ∧
      contourBefore v a s ≤ r ∧ r ≤ contourAfter v a s ∧ (sideLeft v a s = c ∨ sidePath v a s = c)) := by
  have hl : ∀ s ≤ t, c ≤ sideLeft v a s := fun s hs => by
    rcases eq_or_ne s 0 with rfl | h2
    · rw [P142.sideLeft_zero]; exact h 0 h0
    · exact P143.le_leftLim_of (P142.cadlag_side v a) (pos_iff_ne_zero.2 h2) fun y hy => h y (hy.2.trans_le hs)
  have hv : ∀ s ≤ t, c ≤ sidePath v a s := fun s hs => by
    rcases hs.lt_or_eq with h1 | rfl
    · exact h s h1
    · exact h'
  have hE : r ≤ contourEnd v a := hr.2.trans (P183.after_lt_end hR.2.1 a ht).le
  rw [P142.contourEnd_eq hR.2.1] at hE
  obtain ⟨s, -, hB, hA, x, hx, -, he⟩ :=
    (P142.completed_canon hR a).param P142.Wc_nonneg P142.Wc_summable ⟨hr.1, hE⟩
  rw [← P142.contourBefore_eq] at hB
  rw [← P142.contourAfter_eq] at hA
  have hst : s ≤ t := by
    by_contra hst
    have := P228.after_lt_before (v := v) a (not_le.1 hst)
    linarith [hr.2]
  have e1 := hv s hst
  have e2 := hl s hst
  change _ = (1 - x) * sideLeft v a s + x * sidePath v a s at he
  change contourHeight v a r = _ at he
  rw [he]
  have p1 := mul_nonneg hx.1 (sub_nonneg.2 e1)
  have p2 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 e2)
  refine ⟨by nlinarith, fun h3 => ⟨s, hst, (ENNReal.coe_le_coe.2 hst).trans_lt ht, hB, hA, ?_⟩⟩
  rcases hx.1.eq_or_lt with h4 | h4
  · left; rw [← h4] at h3; linarith
  · right
    have : x * (sidePath v a s - c) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h5 | h5
    · exact absurd h5 h4.ne'
    · linarith

/-- **A jump does not land exactly at the lowest height before it.** -/
theorem land_ne (hR : CornerRegular v) (hP : Polarity v) {t : ℝ≥0} (hj : IsJump v (t, a)) :
    sidePath v a t ≠ lowest v a t := by
  intro he
  obtain ⟨h0, ht, hne⟩ := hj
  dsimp only at h0 ht hne
  set c := sidePath v a t with hc
  have hb : BddBelow (sidePath v a '' {s : ℝ≥0 | s < t}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (P142.sidePath_pos hR ((ENNReal.coe_lt_coe.2 hs).trans ht)).le
  have hge : ∀ s < t, c ≤ sidePath v a s := fun s hs => by rw [he]; exact csInf_le hb ⟨s, hs, rfl⟩
  have hB1 : 1 ≤ contourBefore v a t := by have := P183.before_ge v a t; have := t.coe_nonneg; linarith
  have hBA := P183.before_le_after v a t
  have hAE := (P183.after_lt_end hR.2.1 a ht).le
  -- a lowest place before the jump
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hB1)
    ((P142.height_continuousOn (a := a) hR).mono (Icc_subset_Icc zero_le_one (hBA.trans hAE)))
  have hmin' : ∀ x ∈ Icc 1 (contourBefore v a t), contourHeight v a r ≤ contourHeight v a x := fun x hx => hmin hx
  obtain ⟨g1, g2⟩ := contour_ge (a := a) hR ht hge le_rfl h0 (r := r) ⟨hr.1, hr.2.trans hBA⟩
  have hle : contourHeight v a r ≤ c := by
    rw [he]
    refine le_csInf ⟨_, 0, h0, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (s : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hs).trans ht
    rw [← (P142.height_tips (a := a) hR hs').2]
    refine hmin' _ ⟨?_, (P228.after_lt_before a hs).le⟩
    have := P183.before_ge v a s; have := P183.before_le_after v a s; have := s.coe_nonneg; linarith
  obtain ⟨s, hst, hs, hB, hA, hcase⟩ := g2 (le_antisymm hle g1)
  have hsl : sideLeft v a t ≠ c := fun h => hne (by rw [sideJump, h, ← hc, sub_self])
  have hslt : s < t := by
    refine lt_of_le_of_ne hst fun e => ?_
    subst e
    rw [le_antisymm hr.2 hB, (P142.height_tips (a := a) hR hs).1] at hle g1
    exact hsl (le_antisymm hle g1)
  -- the copy of the tip at `s` with this height is linked with the end of the jump
  obtain ⟨q, hq, hq1, hqA, hqc⟩ : ∃ q, (q = contourBefore v a s ∨ q = contourAfter v a s) ∧ 1 ≤ q ∧ q ≤ contourAfter v a s ∧
      contourHeight v a q = c := by
    have h1 : 1 ≤ contourBefore v a s := by have := P183.before_ge v a s; have := s.coe_nonneg; linarith
    have h2 := P183.before_le_after v a s
    rcases hcase with h | h
    · exact ⟨_, .inl rfl, h1, h2, by rw [(P142.height_tips (a := a) hR hs).1, h]⟩
    · exact ⟨_, .inr rfl, h1.trans h2, le_rfl, by rw [(P142.height_tips (a := a) hR hs).2, h]⟩
  have hqt : q < contourAfter v a t := by have := P228.after_lt_before (v := v) a hslt; linarith
  have := hP.1 a s t ⟨⟨(a, q), by dsimp only; linarith, hqt.le.trans hAE⟩, ⟨(a, contourAfter v a t), by dsimp only; linarith, hAE⟩, rfl, rfl,
    ⟨hs, hq⟩, ⟨ht, .inr rfl⟩, rfl, ?_, ?_⟩
  · exact hslt.ne this
  · change contourHeight v a q = contourHeight v a (contourAfter v a t)
    rw [hqc, (P142.height_tips (a := a) hR ht).2]
  · change ∀ x ∈ Icc (min q _) (max q _), contourHeight v a q ≤ contourHeight v a x
    rw [min_eq_left hqt.le, max_eq_right hqt.le, hqc]
    exact fun x hx => (contour_ge (a := a) hR ht hge le_rfl h0 ⟨hq1.trans hx.1, hx.2⟩).1

/-- The height `h` is kept away from the path up to each time before the end. -/
def Sep (v : CornerPath) (a : Side) (h : ℝ) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < v.1 → ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ H, ε ≤ |sidePath v a t - h|

/-- The height `h` is passed by a jump, strictly on both sides. -/
def Swallow (v : CornerPath) (a : Side) (h : ℝ) : Prop :=
  ∃ n, (jumpEnumeration v n).isSome ∧ (jumpAt v n).2 = a ∧ sidePath v a (jumpAt v n).1 < h ∧ h < lowM v a (jumpAt v n).1

theorem swallow_of_sep (hR : CornerRegular v) {h : ℝ} (h0 : 0 < h) (h1 : h < sidePath v a 0) (hs : Sep v a h) : Swallow v a h := by
  have hnn : ∀ b t, 0 ≤ sidePath v b t := (pathGood_of hR).1
  let S : Set ℝ≥0 := {t | sidePath v a t < h}
  have hv : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hR.2.1.ne
  -- the path passes the height before its end
  obtain ⟨s0, hs0, hs0'⟩ : ∃ t ∈ S, (t : ℝ≥0∞) < v.1 := by
    have h2 : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hR.1.ne' hR.2.1.ne
    have : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h2⟩
    have h3 : ∀ᶠ t : ℝ≥0 in 𝓝[<] v.1.toNNReal, (v.2.val t).1 + (v.2.val t).2 < h := hR.2.2.1.eventually (gt_mem_nhds h0)
    obtain ⟨t, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    refine ⟨t, ?_, by rw [← hv]; exact ENNReal.coe_lt_coe.2 h5⟩
    have h6 := hnn .left t
    have h7 := hnn .right t
    change sidePath v a t < h
    cases a
    · change (v.2.val t).1 < h; change 0 ≤ (v.2.val t).2 at h7; linarith
    · change (v.2.val t).2 < h; change 0 ≤ (v.2.val t).1 at h6; linarith
  set τ := sInf S with hτ
  have hτs : τ ≤ s0 := csInf_le (OrderBot.bddBelow _) hs0
  have hτv : (τ : ℝ≥0∞) < v.1 := (ENNReal.coe_le_coe.2 hτs).trans_lt hs0'
  obtain ⟨ε, hε, hsep⟩ := hs s0 hs0'
  have hbelow : ∀ t < τ, h + ε ≤ sidePath v a t := fun t ht => by
    have h2 : ¬ sidePath v a t < h := fun h2 => absurd (csInf_le (OrderBot.bddBelow S) (show t ∈ S from h2)) (not_le.2 ht)
    have h3 := hsep t (ht.le.trans hτs)
    rw [abs_of_nonneg (by linarith [not_lt.1 h2])] at h3
    linarith
  have hright : ContinuousWithinAt (sidePath v a) (Ioi τ) τ := (P142.cadlag_side v a).isRightContinuous τ
  have hτh : sidePath v a τ < h := by
    by_contra h2
    have h3 := hsep τ hτs
    rw [abs_of_nonneg (by linarith [not_lt.1 h2])] at h3
    have h4 : ∀ᶠ r in 𝓝[>] τ, h < sidePath v a r := hright.tendsto.eventually_const_lt (by linarith)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
    obtain ⟨s, hsS, hsu⟩ := exists_lt_of_csInf_lt ⟨s0, hs0⟩ (show sInf S < u from hu)
    rcases (csInf_le (OrderBot.bddBelow _) hsS : τ ≤ s).eq_or_lt with h5 | h5
    · subst h5; exact h2 hsS
    · exact lt_asymm (hsub ⟨h5, hsu⟩) (show sidePath v a s < h from hsS)
  have h0τ : 0 < τ := by
    rcases eq_or_ne τ 0 with h2 | h2
    · rw [h2] at hτh; exact absurd hτh (not_lt.2 h1.le)
    · exact pos_iff_ne_zero.2 h2
  have hleft : h + ε ≤ sideLeft v a τ := P143.le_leftLim_of (P142.cadlag_side v a) h0τ fun y hy => hbelow y hy.2
  have hJ : IsJump v (τ, a) := ⟨h0τ, hτv, by change sidePath v a τ - sideLeft v a τ ≠ 0; intro h2; linarith⟩
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 hJ
  have ej : jumpAt v n = (τ, a) := by simp [jumpAt, hn]
  refine ⟨n, by rw [hn]; rfl, by rw [ej], by rw [ej]; exact hτh, ?_⟩
  rw [ej, ← lowest_eq hnn a h0τ]
  refine (lt_add_of_pos_right h hε).trans_le (le_csInf ⟨_, 0, h0τ, rfl⟩ ?_)
  rintro _ ⟨s, hs', rfl⟩
  exact hbelow s hs'

end CriticalFK.P1230
