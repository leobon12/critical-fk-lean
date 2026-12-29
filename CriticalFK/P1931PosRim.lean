import CriticalFK.P1931Pos

/-! P1931: `Rim` for the kind `.positive`: the slots of the disk in use are the inner bases of the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ}

theorem corner_eq {l : List ℕ} {g : ℕ} (h : W.trace.seam W.step (W.label e) = (l, g)) (c : Bool) :
    W.corner e P c = if c then g + seamNear e P else g - seamFar e P := by unfold Stage.corner; rw [h]

section Second
variable {l : List ℕ} {g : ℕ} (D : RingData W' e P l g) {m : ℕ} (hm : m < l.length) {t : ℕ} (ht : t < l[m]) {b : Bool} {u : Flag n'}
  (hu : W'.Seam e (basePos l m + 1 + t) b u)
include D ht hu

theorem mid_gap (hb : Big e r P) (h1 : g < m + seamNear e P) (h2 : m < g + seamNear e P) : W'.Gap e r P u := by
  have room := D.room
  have bn := hb.near
  have p := basePos_mono l (show m + 1 ≤ g + seamNear e P from h2)
  rw [basePos_eq (show m + 1 ≤ l.length from hm), pre_succ hm] at p
  have p2 := basePos_eq hm.le
  refine .inr (.inr ⟨_, b, ?_, ?_, hu⟩)
  · rw [D.seam]; have h3 := basePos_mono l (show g - seamNear e P + 1 ≤ m by omega); exact h3.trans (by omega)
  · rw [D.seam]; dsimp only; omega

theorem far_out (hk' : W'.Ok e r P) (hb : Big e r P) (h1 : m + seamFar e P < g ∨ g + seamFar e P < m) : P1488.Out W W' e r P u := by
  have room := D.room
  have room' := D.room'
  have bn := hb.near
  have p2 := basePos_eq hm.le
  have p3 := basePos_eq (show m + 1 ≤ l.length from hm)
  rw [pre_succ hm] at p3
  refine out_ring hk' hb hu ?_ ?_
  · rintro ⟨c, k, h3, h4⟩
    rw [D.seam, corner_eq D.seam] at h3 h4
    dsimp only at h3 h4
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h3 h4 <;> rcases h1 with h1 | h1
    · have := basePos_mono l (show m + 1 ≤ g - seamFar e P by omega); omega
    · have := basePos_mono l (show g - seamFar e P + (seamFar e P - seamNear e P + 1) ≤ m by omega); omega
    · have := basePos_mono l (show m + 1 ≤ g + seamNear e P by omega); omega
    · have := basePos_mono l (show g + seamNear e P + (seamFar e P - seamNear e P + 1) ≤ m by omega); omega
  · rintro ⟨h3, h4⟩
    rw [D.seam] at h3 h4
    dsimp only at h3 h4
    rcases h1 with h1 | h1
    · have := basePos_mono l (show m + 1 ≤ g - seamNear e P + 1 by omega); omega
    · have := basePos_mono l (show g + seamNear e P ≤ m by omega); omega
end Second

/-- Triangles at the same place of a chunk have one name. -/
theorem chunk_rel {l l' : List ℕ} {g g' : ℕ} (hp : W.trace.seam W.step (W.label e) = (l, g)) (hp' : W'.trace.seam W'.step (W'.label e) = (l', g')) (c : Bool)
    {A A' : ℕ} (hA : A = if c then g + seamNear e P else g - seamFar e P) (hA' : A' = if c then g' + seamNear e P else g' - seamFar e P)
    (h : (l.drop A).take (seamFar e P - seamNear e P + 1) = (l'.drop A').take (seamFar e P - seamNear e P + 1)) {j : ℕ} (hj : j ≤ seamFar e P - seamNear e P)
    (hm : A + j < l.length) (hm' : A' + j < l'.length) {t : ℕ} (ht : t < l[A+j]) (ht' : t < l'[A'+j]) {b : Bool} {u : Flag n} {u' : Flag n'}
    (hu : W.Seam e (basePos l (A+j) + 1 + t) b u) (hu' : W'.Seam e (basePos l' (A'+j) + 1 + t) b u') : P1488.Rel W W' e r P u u' := by
  have q := P1927.chunk_place (j := j) h (by omega)
  have q2 := P1927.chunk_place (j := seamFar e P - seamNear e P + 1) h le_rfl
  have p1 := basePos_mono l (show A ≤ A + j by omega)
  have p1' := basePos_mono l' (show A' ≤ A' + j by omega)
  have p2 := basePos_mono l (show A + j + 1 ≤ A + (seamFar e P - seamNear e P + 1) by omega)
  have p2' := basePos_mono l' (show A' + j + 1 ≤ A' + (seamFar e P - seamNear e P + 1) by omega)
  have p3 := basePos_eq (show A + j + 1 ≤ l.length from hm)
  have p3' := basePos_eq (show A' + j + 1 ≤ l'.length from hm')
  rw [pre_succ hm] at p3
  rw [pre_succ hm'] at p3'
  have p4 := basePos_eq hm.le
  have p4' := basePos_eq hm'.le
  have e1 : W.corner e P c = A := (corner_eq hp c).trans hA.symm
  have e2 : W'.corner e P c = A' := (corner_eq hp' c).trans hA'.symm
  refine ⟨.chunk c (basePos l (A+j) - basePos l A + t) b, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [hp, e1] <;> dsimp only
    · omega
    · rwa [show basePos l A + 1 + (basePos l (A+j) - basePos l A + t) = basePos l (A+j) + 1 + t by omega]
  · refine ⟨?_, ?_⟩ <;> rw [hp', e2] <;> dsimp only
    · omega
    · rwa [show basePos l' A' + 1 + (basePos l (A+j) - basePos l A + t) = basePos l' (A'+j) + 1 + t by omega]

/-- The numbers of the two rings. -/
structure PosNums (l l' : List ℕ) (g g' a b : ℕ) (δ₀ δ₁ δ₀' δ₁' c : ℤ) : Prop where
  room : a + 1 ≤ b ∧ b + 3 ≤ g ∧ b + 3 ≤ g'
  room' : g + b + 3 ≤ l.length ∧ g' + b + 3 ≤ l'.length
  C : Chunks l g a b
  C' : Chunks l' g' a b
  up : (l.drop (g-b)).take (b-a+1) = (l'.drop (g'-b)).take (b-a+1)
  down : (l.drop (g+a)).take (b-a+1) = (l'.drop (g'+a)).take (b-a+1)
  e₀ : δ₀ = pre l g - pre l (g - a)
  e₁ : δ₁ = pre l (g + a) - pre l g
  e₀' : δ₀' = pre l' g' - pre l' (g' - a)
  e₁' : δ₁' = pre l' (g' + a) - pre l' g'
  pos : 0 < δ₀' ∧ 0 < δ₁' ∧ 0 < c
  big : 1000 ≤ a ∧ 20 * a ≤ b + 40
  small : 100 * |δ₀ - a| ≤ 31 * a ∧ 100 * |δ₁ - a| ≤ 31 * a ∧ 100 * |δ₀' - a| ≤ 31 * a ∧ 100 * |δ₁' - a| ≤ 31 * a
  hc : 3 * c ≤ 3 * b - a ∧ 3 * (b:ℤ) - a ≤ 3 * c + 2

namespace PosNums
variable {l l' : List ℕ} {g g' a b : ℕ} {δ₀ δ₁ δ₀' δ₁' c : ℤ} (N : PosNums l l' g g' a b δ₀ δ₁ δ₀' δ₁' c)
include N

/-- The chunks reach beyond `c`. -/
theorem reach' : c + δ₀' - δ₀ ≤ pre l' g' - pre l' (g'-b) + (δ₀' - δ₀) ∧ c < pre l' g' - pre l' (g'-b) ∧ c < pre l' (g'+b+1) - pre l' g' := by
  obtain ⟨r1, r2, r3⟩ := N.room
  obtain ⟨s1, s2, s3, s4⟩ := N.small
  have h1 := N.C'.up (b-a) (by omega)
  have h2 := N.C'.down (b-a+1) le_rfl
  have e0 := N.e₀'
  have e1 := N.e₁'
  have h1' := abs_le.1 (show |((pre l' (g'-b+(b-a)) : ℤ) - pre l' (g'-b)) - (b-a : ℕ)| ≤ a/1000 by omega)
  have h2' := abs_le.1 (show |((pre l' (g'+a+(b-a+1)) : ℤ) - pre l' (g'+a)) - (b-a+1 : ℕ)| ≤ a/1000 by omega)
  have s3' := abs_le.1 (show |δ₀' - a| ≤ 31*a/100 by omega)
  have s4' := abs_le.1 (show |δ₁' - a| ≤ 31*a/100 by omega)
  rw [show g'-b+(b-a) = g'-a by omega] at h1'
  rw [show g'+a+(b-a+1) = g'+b+1 by omega] at h2'
  have := N.hc
  have := N.big
  omega

/-- The same in the first ring, with the size of the chunks. -/
theorem reach : (pre l g : ℤ) - pre l (g-b) ≤ b + a ∧ (b:ℤ) - a + 2 ≤ pre l (g+b+1) - pre l g ∧ (b:ℤ) - a + 2 ≤ pre l g - pre l (g-b) ∧ (pre l (g+b+1) : ℤ) - pre l g ≤ b + a := by
  obtain ⟨r1, r2, r3⟩ := N.room
  obtain ⟨s1, s2, s3, s4⟩ := N.small
  have h1 := N.C.up (b-a) (by omega)
  have h2 := N.C.down (b-a+1) le_rfl
  have e0 := N.e₀
  have e1 := N.e₁
  have h1' := abs_le.1 (show |((pre l (g-b+(b-a)) : ℤ) - pre l (g-b)) - (b-a : ℕ)| ≤ a/1000 by omega)
  have h2' := abs_le.1 (show |((pre l (g+a+(b-a+1)) : ℤ) - pre l (g+a)) - (b-a+1 : ℕ)| ≤ a/1000 by omega)
  have s3' := abs_le.1 (show |δ₀ - a| ≤ 31*a/100 by omega)
  have s4' := abs_le.1 (show |δ₁ - a| ≤ 31*a/100 by omega)
  rw [show g-b+(b-a) = g-a by omega] at h1'
  rw [show g+a+(b-a+1) = g+b+1 by omega] at h2'
  have := N.big
  omega

/-- A place of the upper chunk of the second ring, in the first one. -/
theorem upper {m' : ℕ} (hm' : m' < l'.length) {t : ℕ} (ht : t < l'[m']) (h1 : g' ≤ m' + b) (h2 : m' + a ≤ g') :
    ∃ j ≤ b - a, m' = g' - b + j ∧ ∃ hm : g - b + j < l.length, t < l[g-b+j] ∧
      (pre l g : ℤ) - (pre l (g-b+j) + t : ℕ) = pre l' g' - (pre l' m' + t : ℕ) + δ₀ - δ₀' ∧ pre l (g-b) ≤ pre l (g-b+j) + t := by
  obtain ⟨r1, r2, r3⟩ := N.room
  obtain ⟨q1, q2⟩ := chunk_eq N.up
  have r4 := N.room'
  refine ⟨m' + b - g', by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have := q2 (m' + b - g') (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    have := Option.some.inj this
    simp only [show g' - b + (m' + b - g') = m' by omega] at this
    omega
  · have a1 := q1 (m' + b - g') (by omega)
    have a2 := q1 (b - a) (by omega)
    rw [show g' - b + (m' + b - g') = m' by omega] at a1
    rw [show g - b + (b - a) = g - a by omega, show g' - b + (b - a) = g' - a by omega] at a2
    have := N.e₀; have := N.e₀'
    push_cast; omega
  · have := pre_mono l (show g - b ≤ g - b + (m' + b - g') by omega); omega

theorem lower {m' : ℕ} (hm' : m' < l'.length) {t : ℕ} (ht : t < l'[m']) (h1 : g' + a ≤ m') (h2 : m' ≤ g' + b) :
    ∃ j ≤ b - a, m' = g' + a + j ∧ ∃ hm : g + a + j < l.length, t < l[g+a+j] ∧
      (pre l g : ℤ) - (pre l (g+a+j) + t : ℕ) = pre l' g' - (pre l' m' + t : ℕ) + δ₁' - δ₁ ∧ pre l (g+a+j) + t < pre l (g+b+1) := by
  obtain ⟨r1, r2, r3⟩ := N.room
  obtain ⟨q1, q2⟩ := chunk_eq N.down
  have r4 := N.room'
  have ht2 : t < l[g + a + (m' - (g'+a))]'(by omega) := by
    have := q2 (m' - (g'+a)) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    have := Option.some.inj this
    simp only [show g' + a + (m' - (g'+a)) = m' by omega] at this
    omega
  refine ⟨m' - (g'+a), by omega, by omega, by omega, ht2, ?_, ?_⟩
  · have a1 := q1 (m' - (g'+a)) (by omega)
    rw [show g' + a + (m' - (g'+a)) = m' by omega] at a1
    have := N.e₁; have := N.e₁'
    push_cast; omega
  · have := pre_mono l (show g + a + (m' - (g'+a)) + 1 ≤ g + b + 1 by omega)
    rw [pre_succ (by omega)] at this; omega
end PosNums

end CriticalFK.P1931
