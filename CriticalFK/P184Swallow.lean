import CriticalFK.P184Labels
import CriticalFK.P164Swallow

/-! P184, part 2. A height which stays away from the side path is reached, after a given
state, strictly inside a negative aperture; the prefix label is the point of the child. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S07 CriticalFK.S09

/-- The side path and its left limits stay `ε` away from `h` up to time `H`. -/
def Sep (v : CornerPath) (a : Side) (h ε : ℝ) (H : ℝ≥0) : Prop :=
  (∀ s < H, ε ≤ |sidePath v a s - h|) ∧ ∀ s ≤ H, 0 < s → ε ≤ |sideLeft v a s - h|

theorem Sep.mono {v : CornerPath} {a : Side} {h ε ε' : ℝ} {H : ℝ≥0} (hs : Sep v a h ε H)
    (h' : ε' ≤ ε) : Sep v a h ε' H :=
  ⟨fun s hsH => h'.trans (hs.1 s hsH), fun s hsH h0 => h'.trans (hs.2 s hsH h0)⟩

/-- First hit of a level by a continuous function on an interval. -/
theorem exists_first_hit {f : ℝ → ℝ} {u w h : ℝ} (huw : u ≤ w)
    (hf : ContinuousOn f (Icc u w)) (h1 : h ≤ f u) (h2 : f w ≤ h) :
    ∃ r ∈ Icc u w, f r = h ∧ ∀ s ∈ Icc u r, h ≤ f s := by
  have hg : ContinuousOn (fun s => f (-s)) (Icc (-w) (-u)) :=
    hf.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨r, hr, h3, h4⟩ := P183.exists_last_hit (neg_le_neg huw) hg (by simpa using h2)
    (by simpa using h1)
  refine ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, h3, fun s hs => ?_⟩
  have := h4 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using this

theorem isJump_of_duration {v : CornerPath} {a : Side} {t : ℝ≥0}
    (h : contourBefore v a t < contourAfter v a t) : IsJump v (t, a) := by
  by_contra hj
  have : ∀ n, durationAt v a t n = 0 := fun n => by
    unfold durationAt
    exact ite_eq_right fun he => hj (P183.isJump_of_enum he)
  simp [contourAfter, this] at h

/-- Both sides tend to zero at the lifetime. -/
theorem exists_low {v : CornerPath} (hv : CornerRegular v) (a : Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < v.1) {c : ℝ} (hc : 0 < c) :
    ∃ u : ℝ≥0, t < u ∧ (u : ℝ≥0∞) < v.1 ∧ sidePath v a u < c := by
  have hT : ((v.1.toNNReal : ℝ≥0) : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hv.2.1.ne
  have ht' : t < v.1.toNNReal := by rw [← ENNReal.coe_lt_coe, hT]; exact ht
  have : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, ht'⟩
  obtain ⟨u, h1, h2⟩ := ((hv.2.2.1.eventually (gt_mem_nhds hc)).and (Ioo_mem_nhdsLT ht')).exists
  have hu : (u : ℝ≥0∞) < v.1 := by rw [← hT]; exact ENNReal.coe_lt_coe.2 h2.2
  have hp := hv.2.2.2.1 u hu
  refine ⟨u, h2.1, hu, lt_of_le_of_lt ?_ h1⟩
  cases a
  · exact le_add_of_nonneg_right hp.2.le
  · exact le_add_of_nonneg_left hp.1.le

variable {D : Type} {b : S07.Branch D}

/-- The state at which the height `h` is swallowed after the post state `t`. -/
structure Swallowed (b : S07.Branch D) (a : Side) (t : ℝ≥0) (h₀ ε : ℝ) (s : ℝ≥0) : Prop where
  lt : t < s
  alive : (s : ℝ≥0∞) < (branchPath b).1
  jump : IsJump (branchPath b) (s, a)
  above : ∀ u, t ≤ u → u < s → h₀ + ε ≤ sidePath (branchPath b) a u
  pre : h₀ + ε ≤ sideLeft (branchPath b) a s
  post : sidePath (branchPath b) a s ≤ h₀ - ε

theorem Swallowed.unique {a : Side} {t : ℝ≥0} {h₀ ε : ℝ} {s s' : ℝ≥0} (hε : 0 < ε)
    (h : Swallowed b a t h₀ ε s) (h' : Swallowed b a t h₀ ε s') : s = s' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · linarith [h'.above s h.lt.le h1, h.post]
  · exact h1
  · linarith [h.above s' h'.lt.le h1, h'.post]

theorem swallow_point (hb : LabelInput b) (a : Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (branchPath b).1) {h₀ : ℝ} (h0 : 0 < h₀)
    (hlt : h₀ < sidePath (branchPath b) a t)
    (hsep : ∀ H : ℝ≥0, (H : ℝ≥0∞) < (branchPath b).1 → ∃ ε > 0, Sep (branchPath b) a h₀ ε H) :
    ∃ ε > 0, ε < h₀ ∧ ∃ s, Swallowed b a t h₀ ε s ∧ ∀ h, |h - h₀| < ε → ∃ w,
      contourBefore (branchPath b) a s < w ∧ w < contourAfter (branchPath b) a s ∧
      contourHeight (branchPath b) a w = h ∧
      S09.Bstate b a t true h = branchPoint b a w := by
  set v := branchPath b with hv
  have hreg := hb.1
  have hfc := (hb.2.2.2 a).1
  -- a time after `t` at which the side is below `h₀ / 2`
  obtain ⟨u₀, htu, huT, hu₀⟩ : ∃ u₀ : ℝ≥0, t < u₀ ∧ (u₀ : ℝ≥0∞) < v.1 ∧ sidePath v a u₀ < h₀ / 2 := by
    obtain ⟨u, h1, h2, h3⟩ := exists_low hreg a ht (half_pos h0)
    exact ⟨u, h1, h2, h3⟩
  obtain ⟨H, huH, hHT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 huT
  have huH' : u₀ < H := ENNReal.coe_lt_coe.1 huH
  obtain ⟨ε₁, hε₁, hs₁⟩ := hsep H hHT
  set ε := min ε₁ (h₀ / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos h0)
  have hs := hs₁.mono (min_le_left ε₁ (h₀ / 2))
  have hεh : ε ≤ h₀ / 2 := min_le_right _ _
  have hAt := P183.height_after hreg a ht
  have hAu := P183.height_after hreg a huT
  have hEt := P183.after_lt_end hreg.2.1 a huT
  have h1t : 1 ≤ contourAfter v a t := by
    linarith [P183.before_ge v a t, P183.before_le_after v a t, t.coe_nonneg]
  have htu' : contourAfter v a t ≤ contourAfter v a u₀ :=
    (P183.after_lt_before v a htu).le.trans (P183.before_le_after v a u₀)
  have hXt : h₀ + ε ≤ sidePath v a t := by
    have := hs.1 t (htu.trans huH')
    rw [abs_of_pos (by linarith)] at this; linarith
  have key : ∀ h, |h - h₀| < ε → ∃ s, Swallowed b a t h₀ ε s ∧ ∃ w,
      contourBefore v a s < w ∧ w < contourAfter v a s ∧ contourHeight v a w = h ∧
      S09.Bstate b a t true h = branchPoint b a w := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := abs_lt.1 hh
    obtain ⟨w, hw, hwh, hwl⟩ := exists_first_hit (f := contourHeight v a) htu'
      (hfc.mono (Icc_subset_Icc (by linarith) hEt.le)) (h := h) (by rw [hAt]; linarith)
      (by rw [hAu]; linarith)
    have hwE : w < contourEnd v a := hw.2.trans_lt hEt
    have hwt : contourAfter v a t < w := by
      rcases hw.1.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, hAt] at hwh; linarith
    set s := contourTime v a w with hsdef
    have hsu : s ≤ u₀ := by
      rw [hsdef, contourTime]
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top
        (iInf_le (fun r : {r : ℝ≥0 // w ≤ contourAfter v a r} => (r.val : ℝ≥0∞)) ⟨u₀, hw.2⟩)).trans_eq
        (ENNReal.toNNReal_coe _)
    have hsH : s < H := hsu.trans_lt huH'
    have hsT : (s : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hsH).trans hHT
    have hval : ∀ x, ε ≤ |x - h₀| → h ≠ x := fun x h1 h2 => by rw [← h2] at h1; linarith
    have hform : contourHeight v a w = if contourBefore v a s ≤ w ∧ w ≤ contourAfter v a s ∧
        contourBefore v a s < contourAfter v a s then jumpInterpolation v a s w
        else sidePath v a s := by
      simp only [contourHeight, not_le.2 (h1t.trans_lt hwt), not_le.2 hwE, ite_false, ← hsdef]
    have hin : contourBefore v a s ≤ w ∧ w ≤ contourAfter v a s ∧
        contourBefore v a s < contourAfter v a s := by
      by_contra hno
      rw [ite_eq_right hno, hwh] at hform
      exact hval _ (hs.1 s hsH) hform
    have hj := isJump_of_duration hin.2.2
    have hw1 : contourBefore v a s < w := by
      rcases hin.1.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, P183.height_before hreg a hfc hj.1 hsT] at hwh
        exact absurd hwh.symm (hval _ (hs.2 s hsH.le hj.1))
    have hw2 : w < contourAfter v a s := by
      rcases hin.2.1.lt_or_eq with h1 | h1
      · exact h1
      · rw [h1, P183.height_after hreg a hsT] at hwh
        exact absurd hwh.symm (hval _ (hs.1 s hsH))
    have hts : t < s := by
      by_contra h1
      rcases (not_lt.1 h1).lt_or_eq with h2 | h2
      · linarith [P183.after_lt_before v a h2, P183.before_le_after v a t]
      · rw [h2] at hw2; linarith
    have habove : ∀ u, t ≤ u → u < s → h₀ + ε ≤ sidePath v a u := by
      intro u htu hus
      have h1 := hwl (contourAfter v a u) ⟨?_, ((P183.after_lt_before v a hus).trans hw1).le⟩
      · rw [P183.height_after hreg a ((ENNReal.coe_lt_coe.2 hus).trans hsT)] at h1
        have h2 := hs.1 u (hus.trans hsH)
        rcases le_abs.1 h2 with h3 | h3 <;> linarith
      · rcases htu.lt_or_eq with h1 | h1
        · exact (P183.after_lt_before v a h1).le.trans (P183.before_le_after v a u)
        · rw [h1]
    have hpre : h₀ + ε ≤ sideLeft v a s := by
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hts⟩
      refine ge_of_tendsto (P183.tendsto_sideLeft v a s) ?_
      filter_upwards [Ioo_mem_nhdsLT hts] with u hu using habove u hu.1.le hu.2
    have hpost : sidePath v a s ≤ h₀ - ε := by
      rcases le_abs.1 (hs.1 s hsH) with h3 | h3
      swap; · linarith
      exfalso
      rw [ite_eq_left hin, hwh, jumpInterpolation, sideJump] at hform
      set lam := (w - contourBefore v a s) / (contourAfter v a s - contourBefore v a s)
      have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hl1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      nlinarith
    refine ⟨s, ⟨hts, hsT, hj, habove, hpre, hpost⟩, w, hw1, hw2, hwh, ?_⟩
    have hBt : S09.Bstate b a t true h = S09.B b a (contourAfter v a t) h := by simp [Bstate, stateCoordinate, hv]
    rw [hBt, U5_B_transmission_of D b hb a (contourAfter v a t) w h (by linarith) hwt.le hwE.le
      (by linarith) hwl]
    exact (P183.point_eq_B hb a ⟨by linarith, le_rfl, hwE.le, hwh, fun x hx => by
      rw [le_antisymm hx.2 hx.1]; exact hwh.ge⟩).symm
  obtain ⟨s, hs0, -⟩ := key h₀ (by simpa using hε)
  refine ⟨ε, hε, by linarith, s, hs0, fun h hh => ?_⟩
  obtain ⟨s', hs', w, hw⟩ := key h hh
  rw [hs0.unique hε hs']
  exact ⟨w, hw⟩

end CriticalFK.P184
