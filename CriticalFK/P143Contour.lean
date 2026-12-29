import CriticalFK.P143Joint
import CriticalFK.P142Canonical
import CriticalFK.P183Contour

/-! # P143, part 21. Links of the completed contour in terms of the path -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open S07

variable {v : CornerPath} {a : Side} {t : ℝ≥0}

lemma tendsto_after_right (v : CornerPath) (a : Side) (t : ℝ≥0) :
    Tendsto (contourAfter v a) (𝓝[>] t) (𝓝 (contourAfter v a t)) := by
  have h := P142.tendsto_A_right (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) P142.Wc_summable t
  have e : contourAfter v a = P142.A (P142.Wc v a) (P142.ST v) := funext P142.contourAfter_eq
  rwa [e]

lemma jump_of_lt (h : contourBefore v a t < contourAfter v a t) : IsJump v (t, a) := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq] at h
  exact (P142.jump_iff P142.dur_pos P142.dur_summable t).1 h

lemma jump_ne (h : IsJump v (t, a)) : Function.leftLim (sidePath v a) t ≠ sidePath v a t :=
  fun e => h.2.2 (sub_eq_zero.2 e.symm)

lemma tips (hv : CornerRegular v) (ht : (t : ℝ≥0∞) < v.1) :
    contourHeight v a (contourBefore v a t) = Function.leftLim (sidePath v a) t ∧
      contourHeight v a (contourAfter v a t) = sidePath v a t := P142.height_tips hv ht

lemma aperture (hv : CornerRegular v) (ht : (t : ℝ≥0∞) < v.1) {x : ℝ}
    (h1 : contourBefore v a t < x) (h2 : x < contourAfter v a t) :
    contourHeight v a x ≠ contourHeight v a (contourBefore v a t) ∧
      contourHeight v a x ≠ contourHeight v a (contourAfter v a t) := by
  have hj := jump_ne (jump_of_lt (h1.trans h2))
  have hd : 0 < contourAfter v a t - contourBefore v a t := by linarith
  set r := (x - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) with hr
  have hr0 : 0 < r := div_pos (by linarith) hd
  have hr1 : r < 1 := (div_lt_one hd).2 (by linarith)
  have hrd : r * (contourAfter v a t - contourBefore v a t) = x - contourBefore v a t :=
    div_mul_cancel₀ _ hd.ne'
  have h := P142.completed_canon hv a t ((P142.lt_life hv).1 ht).le r ⟨hr0.le, hr1.le⟩
  rw [← P142.contourBefore_eq, ← P142.contourAfter_eq,
    show (1 - r) * contourBefore v a t + r * contourAfter v a t = x by linarith] at h
  rw [(tips hv ht).1, (tips hv ht).2, h]
  constructor
  · intro e
    have : r * (sidePath v a t - Function.leftLim (sidePath v a) t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hr0.ne' h
    · exact hj (by linarith)
  · intro e
    have : (1 - r) * (sidePath v a t - Function.leftLim (sidePath v a) t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hj (by linarith)

lemma back_of (hv : CornerRegular v) (ht : (t : ℝ≥0∞) < v.1) (h0 : 0 < t) {x h : ℝ}
    (hx : x < contourBefore v a t)
    (hr : ∀ r ∈ Icc x (contourBefore v a t), h ≤ contourHeight v a r) : BackAt (sidePath v a) t h := by
  obtain ⟨s, hs, hI⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1
    ((P183.tendsto_after v a t).eventually_const_lt hx)
  refine ⟨s, hs, fun r hr' => ?_⟩
  have h1 : (r : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hr'.2).trans ht
  rw [← (tips hv h1).2]
  exact hr _ ⟨(show x < contourAfter v a r from hI hr').le, (P183.after_lt_before v a hr'.2).le⟩

lemma fwd_of (hv : CornerRegular v) (ht : (t : ℝ≥0∞) < v.1) {x h : ℝ}
    (hx : contourAfter v a t < x)
    (hr : ∀ r ∈ Icc (contourAfter v a t) x, h ≤ contourHeight v a r) : FwdAt (sidePath v a) t h := by
  obtain ⟨s, hs, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((tendsto_after_right v a t).eventually_lt_const hx).and
      (Ioo_mem_nhdsGT ((P142.lt_life hv).1 ht)))
  refine ⟨s, hs, fun r hr' => ?_⟩
  have h1 : (r : ℝ≥0∞) < v.1 := (P142.lt_life hv).2 (hI hr').2.2
  rw [← (tips hv h1).2]
  exact hr _ ⟨((P183.after_lt_before v a hr'.1).trans_le (P183.before_le_after v a r)).le,
    (show contourAfter v a r < x from (hI hr').1).le⟩

lemma tip_val (hv : CornerRegular v) {u : Occurrence v} (hu : IsTipCopy v t u) :
    Val (sidePath v u.val.1) t (occurrenceHeight u) := by
  rcases hu.2 with h | h
  · right; rw [occurrenceHeight, h, (tips hv hu.1).1]
  · left; rw [occurrenceHeight, h, (tips hv hu.1).2]

lemma tip_mem {u : Occurrence v} (hu : IsTipCopy v t u) :
    contourBefore v u.val.1 t ≤ u.val.2 ∧ u.val.2 ≤ contourAfter v u.val.1 t := by
  have := P183.before_le_after v u.val.1 t
  rcases hu.2 with h | h <;> rw [h] <;> constructor <;> linarith

/-- A link of a tip with another label is a local record of the path. -/
theorem incident (hv : CornerRegular v) {u w : Occurrence v} (hu : IsTipCopy v t u)
    (hl : DirectLink v u w) (hw : ¬ IsTipCopy v t w) :
    (w.val.2 < contourBefore v u.val.1 t ∧ BackAt (sidePath v u.val.1) t (occurrenceHeight u)) ∨
    (contourAfter v u.val.1 t < w.val.2 ∧ FwdAt (sidePath v u.val.1) t (occurrenceHeight u)) := by
  obtain ⟨m1, m2⟩ := tip_mem hu
  obtain ⟨hs, he, hr⟩ := hl
  rcases lt_or_ge w.val.2 (contourBefore v u.val.1 t) with h | h
  · left
    refine ⟨h, ?_⟩
    rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
    · exfalso
      subst h0
      obtain ⟨z1, z2⟩ := P183.no_duration_zero v u.val.1
      rw [z1] at h m1; rw [z2] at m2
      have e1 : u.val.2 = 1 := le_antisymm m2 m1
      have hp := P183.sidePath_pos hv u.val.1 hu.1
      rw [occurrenceHeight, occurrenceHeight, e1, ← hs, P183.height_le_one v _ le_rfl,
        P183.height_le_one v _ h.le] at he
      nlinarith
    · exact back_of hv hu.1 h0 h fun r hr' => hr r
        ⟨(min_le_right _ _).trans hr'.1, hr'.2.trans (m1.trans (le_max_left _ _))⟩
  · rcases lt_or_ge (contourAfter v u.val.1 t) w.val.2 with h' | h'
    · right
      exact ⟨h', fwd_of hv hu.1 h' fun r hr' => hr r
        ⟨(min_le_left _ _).trans (m2.trans hr'.1), hr'.2.trans (le_max_right _ _)⟩⟩
    · exfalso
      have n1 : w.val.2 ≠ contourBefore v u.val.1 t := fun e => hw ⟨hu.1, Or.inl (by rw [← hs]; exact e)⟩
      have n2 : w.val.2 ≠ contourAfter v u.val.1 t := fun e => hw ⟨hu.1, Or.inr (by rw [← hs]; exact e)⟩
      have h1 := aperture hv hu.1 (lt_of_le_of_ne h n1.symm) (lt_of_le_of_ne h' n2)
      rw [occurrenceHeight, occurrenceHeight, ← hs] at he
      rcases hu.2 with e | e
      · exact h1.1 (by rw [← he, e])
      · exact h1.2 (by rw [← he, e])

lemma incident_loc (hv : CornerRegular v) (h : NontrivialIncident v a t) : Loc (sidePath v a) t := by
  obtain ⟨u, w, rfl, hu, hl, hw, _⟩ := h
  exact ⟨_, tip_val hv hu, (incident hv hu hl hw).imp And.right And.right⟩

lemma link_symm {u w : Occurrence v} (h : DirectLink v u w) : DirectLink v w u :=
  ⟨h.1.symm, h.2.1.symm, fun r hr => by
    rw [← h.2.1, ← h.1]; exact h.2.2 r (by rwa [min_comm, max_comm])⟩

lemma link_refl (u : Occurrence v) : DirectLink v u u :=
  ⟨rfl, rfl, fun r hr => by
    rw [min_self, max_self, Icc_self] at hr
    rw [mem_singleton_iff.1 hr]; exact le_rfl⟩

lemma record_link (hv : CornerRegular v) {s : ℝ≥0} (hst : s < t) {u w : Occurrence v}
    (hu : IsTipCopy v s u) (hw : IsTipCopy v t w) (hl : DirectLink v u w) :
    LinkAt (sidePath v u.val.1) s t := by
  obtain ⟨hs, he, hr⟩ := hl
  have m := (tip_mem hu).2
  have m' := (tip_mem hw).1
  have hv2 := tip_val hv hw
  rw [← hs] at m' hv2
  refine ⟨hst, _, tip_val hv hu, by rw [he]; exact hv2, fun r hr' => ?_⟩
  have h1 : (r : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hr'.2).trans hw.1
  rw [← (tips hv h1).2]
  have a1 := P183.after_lt_before v u.val.1 hr'.1
  have a2 := P183.before_le_after v u.val.1 r
  have a3 := P183.after_lt_before v u.val.1 hr'.2
  exact hr _ ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

/-- The facts on the path which are needed. -/
structure Regular (v : CornerPath) : Prop where
  link : ∀ (a : Side) (s t : ℝ≥0), (t : ℝ≥0∞) < v.1 → ¬ LinkAt (sidePath v a) s t
  common : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ¬ (Loc (sidePath v .left) t ∧ Loc (sidePath v .right) t)
  own : ∀ a t, IsJump v (t, a) → ¬ FwdAt (sidePath v a) t (sidePath v a t) ∧
    ¬ BackAt (sidePath v a) t (Function.leftLim (sidePath v a) t)
  other : ∀ a b t, b ≠ a → IsJump v (t, a) → ¬ Loc (sidePath v b) t

lemma polarity_same (hv : CornerRegular v) (hG : Regular v) {u w u' w' : Occurrence v}
    (hu : IsTipCopy v t u) (hu' : IsTipCopy v t u') (hs : u.val.1 = u'.val.1)
    (hl : DirectLink v u w) (hl' : DirectLink v u' w') (hw : ¬ IsTipCopy v t w)
    (hw' : ¬ IsTipCopy v t w') (h1 : u.val.2 = contourBefore v u.val.1 t)
    (h2 : u'.val.2 = contourAfter v u.val.1 t) : DirectLink v u u' := by
  have hba := P183.before_le_after v u.val.1 t
  rcases hba.eq_or_lt with e | hlt
  · have : u = u' := Subtype.ext (Prod.ext hs (by rw [h1, h2, e]))
    rw [← this]; exact link_refl u
  exfalso
  have hj := jump_of_lt hlt
  have i1 := incident hv hu hl hw
  have i2 := incident hv hu' hl' hw'
  have e1 : occurrenceHeight u = Function.leftLim (sidePath v u.val.1) t := by
    rw [occurrenceHeight, h1, (tips hv hu.1).1]
  have e2 : occurrenceHeight u' = sidePath v u.val.1 t := by
    rw [occurrenceHeight, h2, ← hs, (tips hv hu.1).2]
  rw [e1] at i1
  rw [e2, ← hs] at i2
  have i1' := i1.resolve_left fun h => (hG.own _ _ hj).2 h.2
  have i2' := i2.resolve_right fun h => (hG.own _ _ hj).1 h.2
  have g1 := hl.2.2 (contourAfter v u.val.1 t)
    ⟨(min_le_left _ _).trans (by rw [h1]; exact hba), i1'.1.le.trans (le_max_right _ _)⟩
  have g2 := hl'.2.2 (contourBefore v u.val.1 t)
    ⟨(min_le_right _ _).trans i2'.1.le, le_trans (by rw [h2]; exact hba) (le_max_left _ _)⟩
  rw [e1, (tips hv hu.1).2] at g1
  rw [e2, ← hs, (tips hv hu.1).1] at g2
  exact jump_ne hj (le_antisymm g1 g2)

theorem polarity (hv : CornerRegular v) (hG : Regular v) : Polarity v := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a s t ⟨u, w, rfl, hw, h1, h2, hl⟩
    rcases lt_trichotomy s t with h | h | h
    · exact absurd (record_link hv h h1 h2 hl) (hG.link _ _ _ h2.1)
    · exact h
    · exact absurd (record_link hv h h2 h1 (link_symm hl)) (hG.link _ _ _ h1.1)
  · rintro t ⟨h1, h2⟩
    have ht : (t : ℝ≥0∞) < v.1 := by obtain ⟨u, _, _, hu, _⟩ := h1; exact hu.1
    exact hG.common t ht ⟨incident_loc hv h1, incident_loc hv h2⟩
  · intro t u w u' w' hu hu' hl hl' hw _ hw' _
    have L : Loc (sidePath v u.val.1) t :=
      ⟨_, tip_val hv hu, (incident hv hu hl hw).imp And.right And.right⟩
    have L' : Loc (sidePath v u'.val.1) t :=
      ⟨_, tip_val hv hu', (incident hv hu' hl' hw').imp And.right And.right⟩
    by_cases hs : u.val.1 = u'.val.1
    · rcases hu.2 with h1 | h1 <;> rcases hu'.2 with h2 | h2 <;> rw [← hs] at h2
      · have : u = u' := Subtype.ext (Prod.ext hs (by rw [h1, h2]))
        rw [← this]; exact link_refl u
      · exact polarity_same hv hG hu hu' hs hl hl' hw hw' h1 h2
      · rw [hs] at h1 h2
        exact link_symm (polarity_same hv hG hu' hu hs.symm hl' hl hw' hw h2 h1)
      · have : u = u' := Subtype.ext (Prod.ext hs (by rw [h1, h2]))
        rw [← this]; exact link_refl u
    · exfalso
      rcases h1 : u.val.1 <;> rcases h2 : u'.val.1 <;> rw [h1] at L hs <;> rw [h2] at L' hs
      · exact hs rfl
      · exact hG.common t hu.1 ⟨L, L'⟩
      · exact hG.common t hu.1 ⟨L', L⟩
      · exact hs rfl

theorem jump_clauses (hv : CornerRegular v) (hG : Regular v) (j : ℝ≥0 × Side) (hj : IsJump v j) :
    (∀ u w : Occurrence v, u.val.1 = j.2 →
      u.val.2 = contourBefore v j.2 j.1 → w.val.2 < u.val.2 → ¬ DirectLink v u w) ∧
    (∀ u w : Occurrence v, u.val.1 = j.2 →
      u.val.2 = contourAfter v j.2 j.1 → u.val.2 < w.val.2 → ¬ DirectLink v u w) ∧
    (∀ a, a ≠ j.2 → ¬ NontrivialIncident v a j.1) := by
  obtain ⟨t, a⟩ := j
  have ht : (t : ℝ≥0∞) < v.1 := hj.2.1
  refine ⟨?_, ?_, fun b hb h => hG.other a b t hb hj (incident_loc hv h)⟩
  · rintro u w rfl h1 h2 hl
    dsimp only at h1 h2
    have hba := P183.before_le_after v u.val.1 t
    have hu : IsTipCopy v t u := ⟨ht, Or.inl h1⟩
    have hw : ¬ IsTipCopy v t w := fun h => by
      have := (tip_mem h).1
      rw [← hl.1] at this; linarith
    rcases incident hv hu hl hw with h | h
    · refine (hG.own _ _ hj).2 ?_
      have e1 : occurrenceHeight u = Function.leftLim (sidePath v u.val.1) t := by
        rw [occurrenceHeight, h1, (tips hv ht).1]
      rw [← e1]; exact h.2
    · linarith [h.1]
  · rintro u w rfl h1 h2 hl
    dsimp only at h1 h2
    have hba := P183.before_le_after v u.val.1 t
    have hu : IsTipCopy v t u := ⟨ht, Or.inr h1⟩
    have hw : ¬ IsTipCopy v t w := fun h => by
      have := (tip_mem h).2
      rw [← hl.1] at this; linarith
    rcases incident hv hu hl hw with h | h
    · linarith [h.1]
    · refine (hG.own _ _ hj).1 ?_
      have e1 : occurrenceHeight u = sidePath v u.val.1 t := by
        rw [occurrenceHeight, h1, (tips hv ht).2]
      rw [← e1]; exact h.2

end CriticalFK.P143
