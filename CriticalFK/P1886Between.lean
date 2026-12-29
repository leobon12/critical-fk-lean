import CriticalFK.P1886Value

/-! P1886: a slot between two slots with the same weights has these weights too, and it is not the active slot from the other side (`Ctx.between`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

namespace Ctx
variable (X : Ctx c s t a0 l Z A)
include X

theorem between_way (hx : c.Realized x P m) {y w u} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (hu : u ∈ Comm c s t x P m)
    (h1 : y.1.2 ≤ u.1.2) (h2 : u.1.2 ≤ w.1.2) : ∀ {L}, Way a0 L → ∀ a l, L = a :: l → Under a (adr c t) → (∀ b ∈ L, wt c t a0 Z A x y b = wt c t a0 Z A x w b) →
      (∀ b ∈ L, wt c t a0 Z A x u b = wt c t a0 Z A x y b) ∧
      (rimPos x a u.1.1 = rimPos x a y.1.1 ∨ base c t A x y a = base c t A x w a ∧ (rimPos x a y.1.1 ≤ rimPos x a u.1.1 ∧ rimPos x a u.1.1 ≤ rimPos x a w.1.1 ∨
        rimPos x a w.1.1 ≤ rimPos x a u.1.1 ∧ rimPos x a u.1.1 ≤ rimPos x a y.1.1) ∨ rimPos x a w.1.1 ≤ rimPos x a u.1.1 ∧ base c t A x y a = 1 ∧ base c t A x w a = 0) := by
  intro L h
  induction h with
  | one =>
    rintro a l e ha he
    cases e
    obtain ⟨K, hK⟩ := X.first.read x P m hx
    obtain ⟨θ, hθ⟩ := X.thr hx a0
    have q := fun v (hv : v ∈ Comm c s t x P m) => And.intro (hK v hv).2.2 (And.intro (pos_nonneg (x := x) (a := a0) v.1.1) (pos_lt (hK v hv).1))
    have e := he a0 (by simp)
    unfold wt at e
    simp only [true_and] at e
    suffices wt c t a0 Z A x u a0 = wt c t a0 Z A x y a0 ∧ _ from ⟨fun b hb => by rw [List.mem_singleton.1 hb]; exact this.1, this.2⟩
    unfold wt
    simp only [true_and]
    obtain ⟨q1, q2, q3⟩ := q y hy
    obtain ⟨r1, r2, r3⟩ := q w hw
    obtain ⟨u1, u2, u3⟩ := q u hu
    rw [hθ y hy, hθ w hw] at e
    rw [hθ y hy, hθ w hw, hθ u hu]
    by_cases hZ : Z
    · simp only [hZ, true_and] at *
      rcases sgn_cases s.2.2 with h3 | h3 <;> rw [h3] at q1 r1 u1 <;> split_ifs at * <;> omega
    · simp only [hZ, false_and, ite_false, sub_zero] at *
      rcases sgn_cases s.2.2 with h3 | h3 <;> rw [h3] at q1 r1 u1 <;> split_ifs at * <;> omega
  | @cons b l' s' h ih =>
    rintro a l e ha he
    cases e
    have ih := (ih _ _ rfl (.head ⟨s', rfl⟩ ha) fun b hb => he b (List.mem_cons_of_mem _ hb)).1
    have hc0 : child b s' ≠ a0 := fun h' => by
      have := h.le _ List.mem_cons_self; rw [← h', child_length] at this; omega
    obtain ⟨K, hK⟩ := way_place (Z := Z) (A := A) X.first X.ports hx (h.cons s') _ _ rfl ha
    obtain ⟨θ, hθ⟩ := X.thr hx (child b s')
    have ew : ∀ v, wt c t a0 Z A x v (child b s') = base c t A x v (child b s') := fun v => by unfold wt; simp [hc0]
    have q : ∀ v ∈ Comm c s t x P m, rimPos x (child b s') v.1.1 = K + sgn s.2.2 * v.1.2 + rsum x (b :: l') (wt c t a0 Z A x v) := fun v hv => by
      rw [(hK v hv).2]; simp only [rsum, List.map_cons, List.sum_cons, ew]; ring
    have e := he _ List.mem_cons_self
    have e1 := rsum_congr (x := x) ih
    have e2 := rsum_congr (x := x) (L := b :: l') fun b hb => he b (List.mem_cons_of_mem _ hb)
    have q1 := q y hy
    have r1 := q w hw
    have u1 := q u hu
    rw [e1] at u1
    rw [← e2] at r1
    rw [ew, ew] at e
    suffices wt c t a0 Z A x u (child b s') = wt c t a0 Z A x y (child b s') ∧ _ from ⟨fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact this.1
      · exact ih d hd, this.2⟩
    rw [ew, ew]
    rw [hθ y hy, hθ w hw] at e
    rw [hθ y hy, hθ w hw, hθ u hu]
    generalize rsum x (b :: l') (wt c t a0 Z A x y) = W at *
    rcases sgn_cases s.2.2 with h3 | h3 <;> rw [h3] at q1 r1 u1 <;> split_ifs at * <;> omega

/-- **A slot between.** -/
theorem between (hx : c.Realized x P m) {y w u} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (hu : u ∈ Comm c s t x P m)
    (h1 : y.1.2 ≤ u.1.2) (h2 : u.1.2 ≤ w.1.2) (he : ∀ b ∈ adr c t :: l, wt c t a0 Z A x y b = wt c t a0 Z A x w b) (cy : ¬ Cross c t A x y) (cw : ¬ Cross c t A x w) :
    pairValue (P1684.nat s.2.2 t.2.2) u = pairValue (P1684.nat s.2.2 t.2.2) y := by
  obtain ⟨h3, h4⟩ := X.between_way hx hy hw hu h1 h2 X.way _ _ rfl .refl he
  refine X.value_eq hx hu hy h3 (iff_of_false (fun cu => ?_) cy)
  have hA := cu.1
  obtain ⟨T, S, -, h5⟩ := (X.eat x P m hx).rt hA
  obtain ⟨y1, y2⟩ := h5 y hy
  obtain ⟨w1, w2⟩ := h5 w hw
  obtain ⟨u1, -⟩ := h5 u hu
  have h6 := cu.2
  have cy : ¬ (_ ↔ _) := fun h => cy ⟨hA, h⟩
  have cw : ¬ (_ ↔ _) := fun h => cw ⟨hA, h⟩
  rw [y1] at cy
  rw [w1] at cw
  rw [u1] at h6
  rw [y2, w2] at h4
  by_cases hk : t.2.2 = 0
  · simp only [hk, iff_true] at cy cw h6
    split_ifs at * <;> omega
  · simp only [hk, iff_false, not_not] at cy cw h6
    split_ifs at * <;> omega

end Ctx
end CriticalFK.P1886
