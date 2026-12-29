import CriticalFK.P144Chains
import CriticalFK.P183Contour

/-! P2013: two parts of the completed contour which are separated by a dip on each side are not in contact. -/
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2013
open S07 P144

variable {v : CornerPath}

/-- A set of coordinates which contains with one copy of a time all copies of it. -/
def TipClosed (v : CornerPath) (A : Set (Side × ℝ)) : Prop :=
  ∀ (t : ℝ≥0) (p q : Occurrence v), IsTipCopy v t p → IsTipCopy v t q → p.val ∈ A → q.val ∈ A

/-- `A` has height at least `c a` on the side `a`; between `A` and `B` on one side the height falls below `c a`. -/
theorem no_contact (hv : CornerRegular v) (hp : Polarity v) {A B : Set (Side × ℝ)} (c : Side → ℝ) (hc : ∀ a, 0 < c a)
    (hA : ∀ u ∈ A, c u.1 ≤ contourHeight v u.1 u.2) (tA : TipClosed v A) (tB : TipClosed v B)
    (sep : ∀ a r r', (a, r) ∈ A → (a, r') ∈ B → ∃ m ∈ uIcc r r', contourHeight v a m < c a)
    {u w : Occurrence v} (hu : u.val ∈ A) (hw : w.val ∈ B) : ¬ Contact v u w := by
  have key : ∀ {u w : Occurrence v}, u.val ∈ A → w.val ∈ B → ¬ DirectLink v u w := by
    rintro ⟨⟨a, r⟩, hr⟩ ⟨⟨b, r'⟩, hr'⟩ hu hw ⟨h1, -, h3⟩
    obtain rfl : a = b := h1
    obtain ⟨m, hm, h4⟩ := sep a r r' hu hw
    have h5 := h3 m hm
    have h6 := hA _ hu
    simp only [occurrenceHeight] at h5
    exact absurd (h6.trans h5) (not_le.2 h4)
  intro h
  rcases contact_short hv hp.1 h with hd | ⟨p, q, h1, h2, h3⟩
  · exact key hu hw hd
  have hu0 : 0 < occurrenceHeight u := (hc _).trans_le (hA _ hu)
  rcases h2 with ⟨t, hpt, hqt⟩ | ⟨hpt, -⟩
  swap
  · have := target_height hv hpt
    linarith [h1.2.1]
  by_cases h4 : IsTipCopy v t u
  · exact key (tA t u q h4 hqt hu) hw h3
  by_cases h5 : IsTipCopy v t w
  · exact key hu (tB t w p h5 hpt hw) h1
  have hu' : ¬ IsTargetCopy v u := fun e => by linarith [target_height hv e]
  have hw' : ¬ IsTargetCopy v w := fun e => by linarith [target_height hv e, h3.2.1, tip_height_pos hv hqt]
  by_cases hab : p.val.1 = q.val.1
  · have := hp.2.2 t p u q w hpt hqt (direct_symm h1) h3 h4 hu' h5 hw'
    exact key hu hw (direct_trans h1 (direct_trans this h3))
  · have n1 : NontrivialIncident v p.val.1 t := ⟨p, u, rfl, hpt, direct_symm h1, h4, hu'⟩
    have n2 : NontrivialIncident v q.val.1 t := ⟨q, w, rfl, hqt, h3, h5, hw'⟩
    apply hp.2.1 t
    cases ha : p.val.1 <;> cases hb : q.val.1 <;> simp_all

/-- Coordinates between `lo a < 1` and the copy of a time without jump. -/
def early (v : CornerPath) (lo : Side → ℝ) (t : ℝ≥0) : Set (Side × ℝ) := {u | lo u.1 ≤ u.2 ∧ u.2 ≤ contourBefore v u.1 t}
/-- Coordinates from the copy of a time without jump to the target. -/
def later (v : CornerPath) (t : ℝ≥0) : Set (Side × ℝ) := {u | contourBefore v u.1 t ≤ u.2 ∧ u.2 ≤ contourEnd v u.1}
/-- The outer part of the original rim. -/
def outer (lo : Side → ℝ) : Set (Side × ℝ) := {u | 0 ≤ u.2 ∧ u.2 ≤ lo u.1}

theorem tip_range {t : ℝ≥0} {p : Occurrence v} (h : IsTipCopy v t p) :
    contourBefore v p.val.1 t ≤ p.val.2 ∧ p.val.2 ≤ contourAfter v p.val.1 t := by
  have := P183.before_le_after v p.val.1 t
  rcases h.2 with h | h <;> rw [h] <;> constructor <;> linarith

theorem early_tip {lo : Side → ℝ} (hlo : ∀ a, lo a ≤ 1) {t : ℝ≥0} (ht : ∀ a, contourAfter v a t = contourBefore v a t) :
    TipClosed v (early v lo t) := by
  intro s p q hp hq h
  have h1 := tip_range hp
  have h2 := tip_range hq
  have h3 := P183.before_ge v q.val.1 s
  have h4 : s ≤ t := by
    by_contra hcon
    have h5 := P183.after_lt_before v p.val.1 (not_le.1 hcon)
    have h6 := P183.before_le_after v p.val.1 t
    linarith [h.2]
  refine ⟨by linarith [hlo q.val.1, s.2], ?_⟩
  rcases h4.lt_or_eq with h5 | rfl
  · linarith [P183.after_lt_before v q.val.1 h5]
  · linarith [ht q.val.1]

theorem later_tip {t : ℝ≥0} : TipClosed v (later v t) := by
  intro s p q hp hq h
  have h1 := tip_range hp
  have h2 := tip_range hq
  have h4 : t ≤ s := by
    by_contra hcon
    have h5 := P183.after_lt_before v p.val.1 (not_le.1 hcon)
    linarith [h.1]
  refine ⟨?_, q.2.2⟩
  rcases h4.lt_or_eq with h5 | rfl
  · linarith [P183.after_lt_before v q.val.1 h5, P183.before_le_after v q.val.1 t]
  · exact h2.1

theorem outer_tip {lo : Side → ℝ} (hlo : ∀ a, lo a < 1) : TipClosed v (outer lo) := by
  intro s p q hp _ h
  have h1 := tip_range hp
  have h3 := P183.before_ge v p.val.1 s
  linarith [hlo p.val.1, h.2, s.2]

end CriticalFK.P2013
