import CriticalFK.P183Labels
import CriticalFK.P142Canonical

/-! Transmission of a height on the completed contour, from bounds at the two copies
of every real time in between. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open CriticalFK.S07 CriticalFK.S09 CriticalFK.P183

variable {D : Type} {b : S07.Branch D}

/-- A choice at the earlier coordinate is a choice at the later one. -/
theorem transmit (hb : LabelInput b) (a : Side) {u v h : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ contourEnd (branchPath b) a) (hh : 0 ≤ h)
    (H : ∀ r ∈ Icc u v, h ≤ contourHeight (branchPath b) a r) :
    S09.B b a u h = S09.B b a v h := by
  obtain ⟨r, hr⟩ := choices_nonempty hb a h0 (huv.trans hv) hh (H u ⟨le_rfl, huv⟩)
  rw [← point_eq_B hb a hr]
  refine point_eq_B hb a ⟨hr.1, hr.2.1.trans huv, hv, hr.2.2.2.1, fun s hs => ?_⟩
  rcases le_total s u with h1 | h1
  · exact hr.2.2.2.2 s ⟨hs.1, h1⟩
  · exact H s ⟨h1, hs.2⟩

/-- Order of the copies of two real times. -/
def Before (t : ℝ≥0) (p : Bool) (w : ℝ≥0) (q : Bool) : Prop :=
  t < w ∨ (t = w ∧ (p = true → q = true))

theorem coordinate_le (v : CornerPath) (a : Side) {t w : ℝ≥0} {p q : Bool}
    (h : Before t p w q) : stateCoordinate v a t p ≤ stateCoordinate v a w q := by
  have h1 := before_le_after v a t
  have h2 := before_le_after v a w
  rcases h with h | ⟨rfl, h⟩
  · have := after_lt_before v a h
    cases p <;> cases q <;> simp only [stateCoordinate, Bool.false_eq_true, ite_true, ite_false] <;>
      linarith
  · cases p <;> cases q <;> simp_all [stateCoordinate]

/-- The contour stays above `h` between two copies if all copies in between do. -/
theorem height_ge (hb : LabelInput b) (a : Side) {t w : ℝ≥0} {p q : Bool} {h : ℝ}
    (hw : (w : ℝ≥0∞) < (branchPath b).1) (htw : Before t p w q)
    (h0 : p = false → 0 < t)
    (HL : ∀ s, t ≤ s → s ≤ w → (t < s ∨ p = false) → h ≤ sideLeft (branchPath b) a s)
    (HR : ∀ s, t ≤ s → s ≤ w → (s < w ∨ q = true) → h ≤ sidePath (branchPath b) a s) :
    ∀ r ∈ Icc (stateCoordinate (branchPath b) a t p) (stateCoordinate (branchPath b) a w q),
      h ≤ contourHeight (branchPath b) a r := by
  intro r hr
  set v := branchPath b
  have htle : t ≤ w := by rcases htw with h | h; exacts [h.le, h.1.le]
  have hbt : contourBefore v a t ≤ r := by
    refine le_trans ?_ hr.1
    cases p <;> simp [stateCoordinate, before_le_after]
  have hrw : r ≤ contourAfter v a w := by
    refine hr.2.trans ?_
    cases q <;> simp [stateCoordinate, before_le_after]
  have hE := after_lt_end hb.1.2.1 a hw
  rcases le_or_gt r 1 with h1 | h1
  · -- only possible at time zero
    have ht0 : t = 0 := by
      have := before_ge v a t
      have h3 := t.coe_nonneg
      exact_mod_cast (by linarith : (t : ℝ) = 0)
    subst ht0
    have hr1 : r = 1 := le_antisymm h1 (by rw [← (no_duration_zero v a).1]; exact hbt)
    have hp : p = true := by
      by_contra hp; exact absurd (h0 (by simpa using hp)) (lt_irrefl _)
    subst hr1
    rw [height_le_one v a le_rfl, one_mul]
    rcases htw with h | ⟨h, h'⟩
    · exact HR 0 le_rfl zero_le (Or.inl h)
    · exact HR 0 le_rfl zero_le (Or.inr (h' hp))
  set τ := contourTime v a r with hτ
  have hτset : ∀ s, r ≤ contourAfter v a s → τ ≤ s := by
    intro s hs
    have h2 : (⨅ t : {t : ℝ≥0 // r ≤ contourAfter v a t}, (t.val : ℝ≥0∞)) ≤ s :=
      iInf_le (fun t : {t : ℝ≥0 // r ≤ contourAfter v a t} => (t.val : ℝ≥0∞)) ⟨s, hs⟩
    simpa [hτ, contourTime] using ENNReal.toNNReal_mono ENNReal.coe_ne_top h2
  have hτw : τ ≤ w := hτset w hrw
  have htτ : t ≤ τ := by
    have h2 : (t : ℝ≥0∞) ≤ ⨅ t : {t : ℝ≥0 // r ≤ contourAfter v a t}, (t.val : ℝ≥0∞) := by
      refine le_iInf fun s => ?_
      by_contra hs
      have hs' : s.val < t := by simpa using hs
      exact absurd (s.2.trans_lt ((after_lt_before v a hs').trans_le hbt)) (lt_irrefl _)
    have h3 : (⨅ t : {t : ℝ≥0 // r ≤ contourAfter v a t}, (t.val : ℝ≥0∞)) ≠ ⊤ :=
      ((iInf_le (fun t : {t : ℝ≥0 // r ≤ contourAfter v a t} => (t.val : ℝ≥0∞))
        ⟨w, hrw⟩).trans_lt ENNReal.coe_lt_top).ne
    have := ENNReal.toNNReal_mono h3 h2
    simpa [hτ, contourTime] using this
  have hτT : (τ : ℝ≥0∞) < v.1 := lt_of_le_of_lt (by exact_mod_cast hτw) hw
  have hba := before_le_after v a τ
  -- bounds at the copies which matter
  have hR : contourBefore v a τ < r ∨ ¬ (contourBefore v a τ ≤ r) ∨
      contourBefore v a τ = contourAfter v a τ → h ≤ sidePath v a τ := by
    intro hcase
    rcases lt_or_eq_of_le hτw with h2 | h2
    · exact HR τ htτ hτw (Or.inl h2)
    cases hq : q with
    | true => exact HR τ htτ hτw (Or.inr hq)
    | false =>
      have hrb : r ≤ contourBefore v a τ := by
        have := hr.2; rw [hq] at this; simpa [stateCoordinate, h2] using this
      have hτ0 : 0 < τ := by
        by_contra h4
        have h5 : τ = 0 := le_antisymm (not_lt.1 h4) zero_le
        rw [h5, (no_duration_zero v a).1] at hrb; linarith
      have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
      rcases lt_or_eq_of_le hrb with h3 | h3
      · obtain ⟨s, hs1, hs2⟩ := (((tendsto_after v a τ).eventually (lt_mem_nhds h3)).and
          self_mem_nhdsWithin).exists
        exact absurd (hτset s hs1.le) (not_le.2 hs2)
      · rcases hcase with h4 | h4 | h4
        · linarith
        · exact absurd h3.ge h4
        · have h5 := height_before hb.1 a (hb.2.2.2 a).1 hτ0 hτT
          rw [h4, height_after hb.1 a hτT] at h5
          rw [h5]
          refine HL τ htτ hτw ?_
          rcases htw with h6 | ⟨h6, h7⟩
          · exact Or.inl (h2 ▸ h6)
          · right; by_contra h8
            have := h7 (by simpa using h8); simp [hq] at this
  have hL : r < contourAfter v a τ → contourBefore v a τ ≤ r → h ≤ sideLeft v a τ := by
    intro h2 h3
    refine HL τ htτ hτw ?_
    rcases lt_or_eq_of_le htτ with h4 | h4
    · exact Or.inl h4
    · right
      by_contra hp
      have hp : p = true := by simpa using hp
      have := hr.1
      rw [hp] at this
      simp only [stateCoordinate, ite_true] at this
      rw [h4] at this; linarith
  have hrE : ¬ contourEnd v a ≤ r := by linarith
  have hform : contourHeight v a r = if contourBefore v a τ ≤ r ∧ r ≤ contourAfter v a τ ∧
      contourBefore v a τ < contourAfter v a τ then jumpInterpolation v a τ r
      else sidePath v a τ := by
    rw [contourHeight, ite_eq_right (not_le.2 h1), ite_eq_right hrE]
  rw [hform]
  split_ifs with hc
  · obtain ⟨c1, c2, c3⟩ := hc
    have hd := sub_pos.2 c3
    unfold jumpInterpolation
    set x := (r - contourBefore v a τ) / (contourAfter v a τ - contourBefore v a τ) with hx
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hd.le
    have hx1 : x ≤ 1 := (div_le_one hd).2 (by linarith)
    have hval : sideLeft v a τ + x * sideJump v a τ =
        (1 - x) * sideLeft v a τ + x * sidePath v a τ := by unfold sideJump; ring
    rw [hval]
    rcases lt_or_eq_of_le c1 with c1' | c1'
    · have e1 := hR (Or.inl c1')
      rcases lt_or_eq_of_le c2 with c2' | c2'
      · have e2 := hL c2' c1
        nlinarith
      · have : x = 1 := by rw [hx, c2']; exact div_self hd.ne'
        rw [this]; linarith
    · have : x = 0 := by rw [hx, c1']; simp
      rw [this]
      have := hL (c1' ▸ c3) c1
      linarith
  · refine hR ?_
    by_cases h2 : contourBefore v a τ ≤ r
    · right; right
      by_contra h3
      have h4 : contourBefore v a τ < contourAfter v a τ := lt_of_le_of_ne hba h3
      refine hc ⟨h2, ?_, h4⟩
      -- the infimum in the definition of the contour time is attained in the limit
      by_contra h5
      have h5 : contourAfter v a τ < r := not_le.1 h5
      have h6 : τ < w := lt_of_le_of_ne hτw fun h7 => by rw [h7] at h5; linarith
      exact absurd h5 (not_lt.2 ((P142.contourTime_le r τ).1 le_rfl))
    · exact Or.inr (Or.inl h2)

end CriticalFK.P187
