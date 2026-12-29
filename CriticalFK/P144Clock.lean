import CriticalFK.P142Canonical

/-! Continuity of the inverse clock and the closed set of real-time labels.
These statements include the terminal label. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P144
open S07

variable {v : CornerPath} {a : Side}

theorem before_le_after (t : ℝ≥0) : contourBefore v a t ≤ contourAfter v a t := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq]
  exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable t

theorem clock_bounds {u : ℝ} (hu : 1 ≤ u) :
    contourBefore v a (contourTime v a u) ≤ u ∧
      u ≤ contourAfter v a (contourTime v a u) := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq, P142.contourTime_eq]
  exact ⟨P142.B_sInf_le P142.Wc_nonneg P142.Wc_summable hu,
    P142.sInf_mem_times P142.Wc_nonneg P142.Wc_summable u⟩

theorem clock_unique {u : ℝ} {t : ℝ≥0}
    (hl : contourBefore v a t ≤ u) (hr : u ≤ contourAfter v a t) :
    contourTime v a u = t := by
  have hu : 1 ≤ u := by
    have h := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
    rw [← P142.contourBefore_eq] at h
    linarith [t.coe_nonneg]
  have hc := clock_bounds (v := v) (a := a) hu
  simp only [P142.contourBefore_eq, P142.contourAfter_eq] at hl hr hc
  exact P142.time_unique P142.Wc_nonneg P142.Wc_summable hc.1 hc.2 hl hr

theorem clock_monotone : Monotone (contourTime v a) := by
  intro u w huw
  apply (P142.contourTime_le u _).2
  exact huw.trans ((P142.contourTime_le w _).1 le_rfl)

theorem clock_lipschitz : LipschitzWith 1
    (fun u : Ici (1 : ℝ) => contourTime v a u) := by
  apply LipschitzWith.of_dist_le_mul
  intro u w
  wlog huw : u.val ≤ w.val generalizing u w
  · simpa only [dist_comm] using this w u (le_of_not_ge huw)
  have ht := clock_monotone (v := v) (a := a) huw
  have hb := clock_bounds (v := v) (a := a) u.2
  have hc := clock_bounds (v := v) (a := a) w.2
  have hdiff : (contourTime v a w : ℝ) - contourTime v a u ≤ w.val - u.val := by
    rcases ht.eq_or_lt with he | he
    · rw [he]
      linarith
    · have h := P142.A_add_le_B (s := P142.ST v)
        (P142.Wc_nonneg (v := v) (a := a)) P142.Wc_summable he
      rw [← P142.contourAfter_eq, ← P142.contourBefore_eq] at h
      linarith [hb.2, hc.1]
  have ht' : (contourTime v a u : ℝ) ≤ contourTime v a w := ht
  simpa only [NNReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht'),
    Subtype.dist_eq, abs_of_nonpos (sub_nonpos.mpr huw), NNReal.coe_one, one_mul,
    neg_sub] using hdiff

theorem clock_continuousOn : ContinuousOn (contourTime v a) (Ici 1) :=
  continuousOn_iff_continuous_domRestrict.mpr clock_lipschitz.continuous

theorem after_end (hv : CornerRegular v) :
    contourAfter v a v.1.toNNReal = contourEnd v a := by
  rw [P142.contourAfter_eq, P142.contourEnd_eq hv.2.1,
    P142.A_end, P142.B_end]
  all_goals exact fun n => (P142.W_time (d := jumpDuration) (a := a) hv.2.1 n).imp_right And.right

theorem clock_le_life (hv : CornerRegular v) {u : ℝ} (hu : u ≤ contourEnd v a) :
    contourTime v a u ≤ v.1.toNNReal :=
  (P142.contourTime_le u _).mpr (by rwa [after_end hv])

theorem clock_eq_life_iff (hv : CornerRegular v) {u : ℝ}
    (hu : u ∈ Icc 1 (contourEnd v a)) :
    contourTime v a u = v.1.toNNReal ↔ u = contourEnd v a := by
  constructor
  · intro he
    have hb := (clock_bounds (v := v) (a := a) hu.1).1
    rw [he, P142.contourBefore_eq, ← P142.contourEnd_eq hv.2.1] at hb
    exact le_antisymm hu.2 hb
  · intro he
    subst u
    apply clock_unique
    · rw [P142.contourBefore_eq, ← P142.contourEnd_eq hv.2.1]
    · rw [after_end hv]

/-- Remove all open jump apertures, retaining their two endpoint copies. -/
def TipLabels (v : CornerPath) (a : Side) : Set ℝ :=
  Ici 1 \ ⋃ t : ℝ≥0, Ioo (contourBefore v a t) (contourAfter v a t)

theorem tipLabels_closed : IsClosed (TipLabels v a) :=
  isClosed_Ici.sdiff (isOpen_iUnion fun _ => isOpen_Ioo)

theorem tipLabels_iff {u : ℝ} : u ∈ TipLabels v a ↔
    1 ≤ u ∧ (u = contourBefore v a (contourTime v a u) ∨
      u = contourAfter v a (contourTime v a u)) := by
  constructor
  · rintro ⟨hu, h⟩
    have hb := clock_bounds (v := v) (a := a) hu
    refine ⟨hu, ?_⟩
    by_contra hn
    have he := not_or.mp hn
    exact h (mem_iUnion.mpr ⟨contourTime v a u,
      lt_of_le_of_ne hb.1 (Ne.symm he.1), lt_of_le_of_ne hb.2 he.2⟩)
  · rintro ⟨hu, he⟩
    refine ⟨hu, ?_⟩
    intro h
    obtain ⟨t, ht⟩ := mem_iUnion.mp h
    have heq := clock_unique ht.1.le ht.2.le
    rcases he with he | he
    · rw [heq] at he
      exact (ne_of_lt ht.1) he.symm
    · rw [heq] at he
      exact (ne_of_lt ht.2) he

theorem tipLabel_of_tip {t : ℝ≥0} {u : Occurrence v} (hu : IsTipCopy v t u) :
    u.val.2 ∈ TipLabels v u.val.1 ∧ contourTime v u.val.1 u.val.2 = t := by
  have hB : 1 ≤ contourBefore v u.val.1 t := by
    rw [P142.contourBefore_eq]
    have h := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := u.val.1)) t
    linarith [t.coe_nonneg]
  have hBA := before_le_after (v := v) (a := u.val.1) t
  rcases hu.2 with he | he
  · have ht := clock_unique (le_of_eq he.symm) (he ▸ hBA)
    exact ⟨tipLabels_iff.mpr ⟨he ▸ hB, Or.inl (by rwa [ht])⟩, ht⟩
  · have ht := clock_unique (he ▸ hBA) (le_of_eq he)
    exact ⟨tipLabels_iff.mpr ⟨he ▸ hB.trans hBA, Or.inr (by rwa [ht])⟩, ht⟩

end CriticalFK.P144
