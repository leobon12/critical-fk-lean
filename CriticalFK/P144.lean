import CriticalFK.P144MooreClasses

/-! L5.5b, pp. 57–59: the auxiliary model, without hypotheses. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

theorem primeSide (hp : Polarity v) : PrimeSideModel v (model hv h) := by
  refine ⟨access hv h, side_continuous hv h, fun u => rfl, setoid_contact hv h hp, ?_⟩
  intro a z hz
  obtain ⟨y, hy, hzy⟩ := cover (excursion hv a) (by simpa using hz : ‖z‖ ≤ 1)
  exact ⟨⟨(a, y), hy⟩, rfl, by rw [hull_eq]; exact hzy⟩

/-- Contact of two labels: same position, a direct link, or one is a tip and the other one
is linked to a copy of that tip. -/
theorem contact_cases (hp : Polarity v) {u w : Occurrence v} (hc : Contact v u w) :
    plc hv h u = plc hv h w ∨ DirectLink v u w ∨
      (∃ t q, IsTipCopy v t u ∧ IsTipCopy v t q ∧ DirectLink v q w ∧ ¬ IsTipCopy v t w) ∨
      ∃ t p, IsTipCopy v t w ∧ IsTipCopy v t p ∧ DirectLink v p u ∧ ¬ IsTipCopy v t u := by
  rcases contact_short hv hp.1 hc with hd | ⟨p, q, h1, h2, h3⟩
  · exact .inr (.inl hd)
  rcases h2 with ⟨t, hpt, hqt⟩ | ⟨hpt, hqt⟩
  · have hpos1 := tip_height_pos hv hpt
    have hpos2 := tip_height_pos hv hqt
    by_cases hu : IsTipCopy v t u <;> by_cases hw : IsTipCopy v t w
    · left; rw [tip_place hv h hu, tip_place hv h hw]
    · exact .inr (.inr (.inl ⟨t, q, hu, hqt, h3, hw⟩))
    · exact .inr (.inr (.inr ⟨t, p, hw, hpt, direct_symm h1, hu⟩))
    · have hu' : ¬ IsTargetCopy v u := fun e => by linarith [target_height hv e, h1.2.1]
      have hw' : ¬ IsTargetCopy v w := fun e => by linarith [target_height hv e, h3.2.1]
      right; left
      by_cases hab : p.val.1 = q.val.1
      · have := hp.2.2 t p u q w hpt hqt (direct_symm h1) h3 hu hu' hw hw'
        exact direct_trans h1 (direct_trans this h3)
      · exfalso
        have n1 : NontrivialIncident v p.val.1 t := ⟨p, u, rfl, hpt, direct_symm h1, hu, hu'⟩
        have n2 : NontrivialIncident v q.val.1 t := ⟨q, w, rfl, hqt, h3, hw, hw'⟩
        apply hp.2.1 t
        cases ha : p.val.1 <;> cases hb : q.val.1 <;> simp_all
  · left
    have hu : IsTargetCopy v u := height_zero_target hv (h1.2.1.trans (target_height hv hpt))
    have hw : IsTargetCopy v w := height_zero_target hv (h3.2.1.symm.trans (target_height hv hqt))
    rw [target_place hv h hu, target_place hv h hw]

theorem projection_contact (hp : Polarity v) {u w : Occurrence v}
    (he : auxiliaryProjection v (model hv h) (OnePoint.some (plc hv h u)) =
      auxiliaryProjection v (model hv h) (OnePoint.some (plc hv h w))) : Contact v u w :=
  (setoid_contact hv h hp u w).mp (Quotient.exact he)

/-- The outer circle embeds. -/
theorem inj_outer (hp : Polarity v) : InjOn (auxiliaryProjection v (model hv h) ∘ OnePoint.some)
    (sphere (0 : ℂ) 1) := by
  intro x hx y hy he
  obtain ⟨u, hu1, rfl⟩ := cover_arc hv h (by simpa using hx : ‖x‖ = 1)
  obtain ⟨w, hw1, rfl⟩ := cover_arc hv h (by simpa using hy : ‖y‖ = 1)
  have direct_eq : ∀ {u w : Occurrence v}, u.val.2 ≤ 1 → w.val.2 ≤ 1 → DirectLink v u w →
      u = w := by
    intro u w hu hw hd
    have h1 := hd.2.1
    simp only [occurrenceHeight] at h1
    rw [← hd.1] at h1
    simp only [contourHeight, hu, hw, ite_true] at h1
    have h0 := P142.sidePath_pos (a := u.val.1) (t := 0) hv (by simpa using hv.1)
    exact Subtype.ext (Prod.ext hd.1 (mul_right_cancel₀ h0.ne' h1))
  -- a tip on the outer arc is the source, whose copies all have label 1
  have tip_one : ∀ {t : ℝ≥0} {u q : Occurrence v}, u.val.2 ≤ 1 → IsTipCopy v t u →
      IsTipCopy v t q → q.val.2 ≤ 1 := by
    intro t u q hu ht hq
    have h1 : 1 ≤ u.val.2 := (tipLabels_iff.mp (tipLabel_of_tip ht).1).1
    have h2 : contourTime v u.val.1 u.val.2 = 0 := by
      rw [le_antisymm hu h1]
      exact clock_unique (before_zero _).le ((before_zero _).ge.trans (before_le_after 0))
    have h3 : t = 0 := (tipLabel_of_tip ht).2.symm.trans h2
    subst h3
    have h4 : contourAfter v q.val.1 0 = 1 := by
      rw [after_none (fun n hn => lt_irrefl _ (jump_time hv hn).1), before_zero]
    rcases hq.2 with e | e
    · rw [e, before_zero]
    · rw [e, h4]
  rcases contact_cases hv h hp (projection_contact hv h hp he) with
    e | e | ⟨t, q, h1, h2, h3, h4⟩ | ⟨t, p, h1, h2, h3, h4⟩
  · exact e
  · rw [direct_eq hu1 hw1 e]
  · exact absurd (direct_eq (tip_one hu1 h1 h2) hw1 h3 ▸ h2) h4
  · exact absurd (direct_eq (tip_one hw1 h1 h2) hu1 h3 ▸ h2) h4

/-- The real-time diameter embeds. -/
theorem inj_diameter (hp : Polarity v) :
    InjOn (auxiliaryProjection v (model hv h) ∘ OnePoint.some ∘ diameterPoint v)
      (Icc 0 v.1.toNNReal) := by
  intro s hs t ht he
  obtain ⟨u, hu, hup⟩ := cover_diam hv h hs.2 .left
  obtain ⟨w, hw, hwp⟩ := cover_diam hv h ht.2 .left
  have hself : ∀ {t : ℝ≥0} {u : Occurrence v},
      (IsTipCopy v t u ∨ (t = v.1.toNNReal ∧ IsTargetCopy v u)) → Fold v u u := by
    rintro t u (h1 | ⟨_, h1⟩)
    · exact .inl ⟨t, h1, h1⟩
    · exact .inr ⟨h1, h1⟩
  simp only [Function.comp_apply, ← hup, ← hwp] at he
  have hf : Fold v u w := by
    rcases contact_short hv hp.1 (projection_contact hv h hp he) with hd | ⟨p, q, h1, h2, h3⟩
    · exact fold_direct_fold hv hp.1 (hself hu) hd (hself hw)
    · exact fold_direct_fold hv hp.1 (fold_direct_fold hv hp.1 (hself hu) h1 h2) h3 (hself hw)
  have := OnePoint.coe_injective (fold_occ hv h hf)
  change plc hv h u = plc hv h w at this
  rw [hup, hwp] at this
  exact diameter_injective hv this

include hv in
/-- Heights are injective on a jump aperture. -/
theorem aperture_inj {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a))
    {x y : ℝ} (hx : x ∈ Icc (contourBefore v a t) (contourAfter v a t))
    (hy : y ∈ Icc (contourBefore v a t) (contourAfter v a t))
    (he : contourHeight v a x = contourHeight v a y) : x = y := by
  have hj := (P142.isJumpEnumeration.2 v).1 (t, a) |>.mpr ⟨n, hn⟩
  have hb : 1 < contourBefore v a t := by
    rw [P142.contourBefore_eq]
    have := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
    have h0 : (0 : ℝ) < t := hj.1
    linarith
  have hE := after_lt_end hv (a := a) hj.2.1
  have hlt : contourBefore v a t < contourAfter v a t := by
    rw [after_some hn]; linarith [duration_pos n]
  have hval : ∀ z ∈ Icc (contourBefore v a t) (contourAfter v a t),
      contourHeight v a z = jumpInterpolation v a t z := by
    intro z hz
    have ht : contourTime v a z = t := clock_unique hz.1 hz.2
    simp only [contourHeight, ht, not_le.mpr (hb.trans_le hz.1), not_le.mpr (hz.2.trans_lt hE),
      ite_false, hz.1, hz.2, hlt, and_self, ite_true]
  rw [hval x hx, hval y hy] at he
  unfold jumpInterpolation at he
  have h1 := mul_right_cancel₀ hj.2.2 (add_left_cancel he)
  have h2 : contourAfter v a t - contourBefore v a t ≠ 0 := by linarith
  have h3 := (div_left_inj' h2).mp h1
  linarith

/-- Every tangent circle embeds. -/
theorem inj_rim (hp : Polarity v) (n : ℕ) :
    InjOn (auxiliaryProjection v (model hv h) ∘ OnePoint.some)
      (frontier (tangentDisk v (model hv h) n)) := by
  cases hj : jumpEnumeration v n with
  | none => simp [tangentDisk, hj]
  | some j =>
    intro x hx y hy he
    obtain ⟨u, hu1, rfl, hu⟩ := cover_rim hv h hj hx
    obtain ⟨w, hw1, rfl, hw⟩ := cover_rim hv h hj hy
    obtain ⟨t, a⟩ := j
    dsimp only at hu1 hw1 hu hw
    have hd := duration_pos n
    have haf := after_some hj
    have tip_mem : ∀ {q : Occurrence v}, q.val.1 = a → IsTipCopy v t q →
        q.val.2 ∈ Icc (contourBefore v a t) (contourAfter v a t) := by
      intro q hq hqt
      have := hqt.2
      rw [hq] at this
      rcases this with e | e <;> rw [e, haf] <;> constructor <;> linarith
    have mem : ∀ {q : Occurrence v}, q.val.1 = a → (IsTipCopy v t q ∨ ∃ κ ∈ Ioo (-1 : ℝ) 1,
        q.val.2 = contourBefore v a t + jumpDuration n * ((1 + κ) / 2)) →
        q.val.2 ∈ Icc (contourBefore v a t) (contourAfter v a t) := by
      rintro q hq (hqt | ⟨κ, hκ, hqx⟩)
      · exact tip_mem hq hqt
      · have := rim_inside hj hκ hqx
        exact ⟨this.1.le, this.2.1.le⟩
    have direct_eq : ∀ {q r : Occurrence v}, q.val.1 = a → r.val.1 = a →
        q.val.2 ∈ Icc (contourBefore v a t) (contourAfter v a t) →
        r.val.2 ∈ Icc (contourBefore v a t) (contourAfter v a t) → DirectLink v q r → q = r := by
      intro q r hq hr hqm hrm hdl
      have h1 := hdl.2.1
      simp only [occurrenceHeight] at h1
      rw [hq, hr] at h1
      exact Subtype.ext (Prod.ext (hq.trans hr.symm) (aperture_inj hv hj hqm hrm h1))
    have time : ∀ {s : ℝ≥0} {q : Occurrence v}, q.val.1 = a →
        q.val.2 ∈ Icc (contourBefore v a t) (contourAfter v a t) → IsTipCopy v s q → s = t := by
      intro s q hq hqm hqs
      have h1 := (tipLabel_of_tip hqs).2
      rw [hq, clock_unique hqm.1 hqm.2] at h1
      exact h1.symm
    have mu := mem hu1 hu
    have mw := mem hw1 hw
    rcases contact_cases hv h hp (projection_contact hv h hp he) with
      e | e | ⟨s, q, h1, h2, h3, h4⟩ | ⟨s, p, h1, h2, h3, h4⟩
    · exact e
    · rw [direct_eq hu1 hw1 mu mw e]
    · have hs := time hu1 mu h1
      subst hs
      have hq : q.val.1 = a := h3.1.trans hw1
      exact absurd (direct_eq hq hw1 (tip_mem hq h2) mw h3 ▸ h2) h4
    · have hs := time hw1 mw h1
      subst hs
      have hq : p.val.1 = a := h3.1.trans hu1
      exact absurd (direct_eq hq hu1 (tip_mem hq h2) mu h3 ▸ h2) h4

/-- **L5.5b**, pp. 57–59. -/
theorem L5_5b_of : CriticalFK.S07.L5_5b := by
  intro v hv hp
  obtain ⟨R, h⟩ := exists_radii hv
  exact ⟨model hv h, model_tangent hv h, primeSide hv h hp, moore hv h hp,
    quotient_sphere_of_moore (moore hv h hp), inj_outer hv h hp, inj_diameter hv h hp,
    inj_rim hv h hp⟩

end CriticalFK.P144
