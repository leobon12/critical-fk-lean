import CriticalFK.P432Lists

/-! P432, part 9 (geometry): the ordered chains of the two sides of `W` in terms of the ordered chains of `c`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open MoT.S05M5 (Occ ob eq_some)
open CriticalFK.S41 (afterBead beforeBead consBead)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {W c : Curve} {s : Side} {Φ : SphereMap} {t' : ℝ} {θ : ℝ → ℝ}

/-- A bead in front of a chain, for labels of any sign. -/
def cons' (h : HField) (r : RawChain HField) : RawChain HField
  | 0 => some (-1, h)
  | n + 1 => (r n).map fun p => (Real.exp p.1, p.2)

theorem cons_zero (h : HField) (r : RawChain HField) : cons' h r 0 = some (-1, h) := rfl
theorem cons_succ (h : HField) (r : RawChain HField) (n : ℕ) : cons' h r (n + 1) = (r n).map fun p => (Real.exp p.1, p.2) := rfl
theorem cons_some {h : HField} {r : RawChain HField} {n : ℕ} : (cons' h r (n + 1)).isSome ↔ (r n).isSome := by simp [cons_succ]
theorem lab_cons_zero (h : HField) (r : RawChain HField) : lab (cons' h r) 0 = -1 := rfl
theorem lab_cons_succ (h : HField) {r : RawChain HField} {n : ℕ} (hn : (r n).isSome) : lab (cons' h r) (n + 1) = Real.exp (lab r n) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
  simp [lab, cons_succ, hp]
theorem ob_cons_zero (h : HField) (r : RawChain HField) (h0 : (cons' h r 0).isSome) : ob (cons' h r) ⟨0, h0⟩ = h := rfl
theorem ob_cons_succ (h : HField) {r : RawChain HField} {n : ℕ} (hn : (r n).isSome) (h1 : (cons' h r (n + 1)).isSome) :
    ob (cons' h r) ⟨n + 1, h1⟩ = ob r ⟨n, hn⟩ := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
  simp [ob, cons_succ, hp]

namespace Nest
variable (N : Nest Φ W c t' θ) {k : HField} {dc dW : CutData}
include N

/-- **The right side.** The pieces of `W` are the pieces of `c` after the one which ends at `t'`. -/
theorem list_right (Lc : Lst k c .right dc) (LW : Lst (chg 2 hWin (localCoord Φ) k) W .right dW) {n : ℕ} (hn : (dc.out n).isSome)
    (hb : (dc.piece n).b .left = t') : plainBeads 2 dW.out = plainBeads 2 (afterBead dc.out n) := by
  have h1 : ∀ j : Occ dW.out, ∃ i, (dc.out i).isSome ∧ (dc.piece i).U = Φ '' (dW.piece j).U := fun j => by
    obtain ⟨p, hp, hU, -⟩ := N.piece (LW.pc j j.2)
    obtain ⟨i, hi, e⟩ := Lc.all p hp
    exact ⟨i, hi, e.trans hU⟩
  choose f hf hU using h1
  have ha : ∀ j : Occ dW.out, (dc.piece (f j)).a .left = θ ((dW.piece j).a .left) := fun j =>
    N.time_a (LW.pc j j.2) (Lc.pc _ (hf j)) (N.link (LW.pc j j.2) (Lc.pc _ (hf j)) (hU j)) (Or.inl rfl)
  have hla : ∀ j : Occ dW.out, lab dc.out n < lab dc.out (f j) := fun j => by
    refine (Lc.ord _ _ hn (hf j)).2 ?_
    show (dc.piece n).a .left < _
    have := (times (Lc.pc n hn) .left).2.1
    rw [hb] at this
    refine this.trans_le ?_
    show t' ≤ (dc.piece (f j)).a .left
    rw [ha j]; exact (N.mem (S13G.time_a (LW.pc j j.2) .left)).1
  refine same_plain (fun j => ⟨f j, after_some.2 ⟨hf j, hla j⟩⟩) (fun j j' h => ?_) (fun i => ?_) (fun j => ?_) fun j j' => ?_
  · have h : f j = f j' := congrArg Subtype.val h
    refine Subtype.ext (LW.inj j j' j.2 j'.2 (N.img_inj (N.q_sub (LW.pc j j.2)) (N.q_sub (LW.pc j' j'.2)) ?_))
    rw [← hU, ← hU, h]
  · obtain ⟨hi, hl⟩ := after_some.1 i.2
    have h2 : (dc.piece n).a .left < (dc.piece i).a .left := (Lc.ord _ _ hn hi).1 hl
    have h3 : t' ≤ (dc.piece i).a .left := by
      by_contra h
      obtain ⟨r, hr⟩ := exists_between (lt_min (not_le.1 h) (times (Lc.pc i hi) .left).2.1)
      have hUU := overlap N.gc (Lc.pc n hn) (Lc.pc i hi) .left ⟨h2.trans hr.1, by rw [hb]; exact hr.2.trans_le (min_le_left _ _)⟩
        ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
      have e0 : n = (i : ℕ) := Lc.inj n i hn hi hUU
      exact (h2.trans_le (le_of_eq (by rw [← e0]))).false
    obtain ⟨q, hq, hqU, -⟩ := N.back (Lc.pc i hi) (h3.trans_lt (times (Lc.pc i hi) .left).2.1)
    obtain ⟨j, hj, ej⟩ := LW.all q hq
    refine ⟨⟨j, hj⟩, Subtype.ext (Lc.inj _ _ (hf _) hi ?_)⟩
    rw [hU, hqU]; exact congrArg _ ej
  · have e : ob (afterBead dc.out n) ⟨f j, after_some.2 ⟨hf j, hla j⟩⟩ = ob dc.out ⟨f j, hf j⟩ := ob_eq (after_eq (hla j))
    rw [e, LW.ob, Lc.ob]
    exact N.bead_eq (LW.pc j j.2) (Lc.pc _ (hf j)) (hU j) (Or.inl rfl) k
  · show _ ↔ lab (afterBead dc.out n) (f j) < lab (afterBead dc.out n) (f j')
    rw [lab_eq (after_eq (hla j)), lab_eq (after_eq (hla j')), LW.ord _ _ j.2 j'.2, Lc.ord _ _ (hf j) (hf j')]
    show _ ↔ (dc.piece (f j)).a .left < (dc.piece (f j')).a .left
    rw [ha, ha]
    exact (N.mono.lt_iff_lt (S13G.time_a (LW.pc j j.2) .left) (S13G.time_a (LW.pc j' j'.2) .left)).symm

/-- **The left side.** First the piece which contains the time `t'`, with its opening moved to the point at that time; then the later pieces of `c`. -/
theorem list_left (Lc : Lst k c .left dc) (LW : Lst (chg 2 hWin (localCoord Φ) k) W .left dW) {j₀ m : ℕ} (hj₀ : (dW.out j₀).isSome)
    (h0 : (dW.piece j₀).a .right = 0) (hm : (dc.out m).isSome) (hUm : (dc.piece m).U = Φ '' (dW.piece j₀).U) :
    ∃ x : ℝ, 0 < x ∧ (dc.piece m).u .right x = t' ∧
      plainBeads 2 dW.out = plainBeads 2 (cons' (chg 2 hWin (fun z => z + (x : ℂ)) (fieldAt dc.out m)) (afterBead dc.out m)) := by
  obtain ⟨x, hx, ex, hbead⟩ := N.bead_first (LW.pc _ hj₀) (Lc.pc m hm) hUm h0 k
  refine ⟨x, hx, ex, ?_⟩
  have link0 := N.link (LW.pc _ hj₀) (Lc.pc m hm) hUm
  have fa : (dc.piece m).a .right < t' := N.first_a (LW.pc _ hj₀) (Lc.pc m hm) link0 h0
  have fb : t' < (dc.piece m).b .right := by
    have := N.time_b (LW.pc _ hj₀) (Lc.pc m hm) link0
    have this : (dc.piece m).b .right = θ ((dW.piece j₀).b .right) := this
    rw [this, ← N.zero, ← h0]
    exact N.mono (S13G.time_a (LW.pc _ hj₀) .right) (S13G.time_b (LW.pc _ hj₀) .right) (times (LW.pc _ hj₀) .right).2.1
  have h1 : ∀ j : Occ dW.out, ∃ i, (dc.out i).isSome ∧ (dc.piece i).U = Φ '' (dW.piece j).U := fun j => by
    obtain ⟨p, hp, hU, -⟩ := N.piece (LW.pc j j.2)
    obtain ⟨i, hi, e⟩ := Lc.all p hp
    exact ⟨i, hi, e.trans hU⟩
  choose f hf hU using h1
  have hpos : ∀ j : Occ dW.out, j.1 ≠ j₀ → 0 < (dW.piece j).a .right := fun j hne => by
    refine lt_of_le_of_ne (times (LW.pc j j.2) .right).1 fun h => hne ?_
    obtain ⟨r, hr⟩ := exists_between (lt_min (times (LW.pc j j.2) .right).2.1 (h ▸ h0 ▸ (times (LW.pc _ hj₀) .right).2.1))
    exact LW.inj j j₀ j.2 hj₀ (overlap N.gW (LW.pc j j.2) (LW.pc _ hj₀) .right ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
      ⟨by rw [h0, h]; exact hr.1, hr.2.trans_le (min_le_right _ _)⟩)
  have ha : ∀ j : Occ dW.out, j.1 ≠ j₀ → (dc.piece (f j)).a .right = θ ((dW.piece j).a .right) := fun j hne =>
    N.time_a (LW.pc j j.2) (Lc.pc _ (hf j)) (N.link (LW.pc j j.2) (Lc.pc _ (hf j)) (hU j)) (Or.inr (hpos j hne))
  have hla : ∀ j : Occ dW.out, j.1 ≠ j₀ → lab dc.out m < lab dc.out (f j) := fun j hne => by
    refine (Lc.ord _ _ hm (hf j)).2 ?_
    show (dc.piece m).a .right < (dc.piece (f j)).a .right
    rw [ha j hne]; exact fa.trans_le (N.mem (S13G.time_a (LW.pc j j.2) .right)).1
  set g := chg 2 hWin (fun z => z + (x : ℂ)) (fieldAt dc.out m) with hg
  set R := cons' g (afterBead dc.out m) with hR
  let F : Occ dW.out → ℕ := fun j => if j.1 = j₀ then 0 else f j + 1
  have F0 : ∀ j : Occ dW.out, j.1 = j₀ → F j = 0 := fun j h => ite_eq_left h
  have F1 : ∀ j : Occ dW.out, j.1 ≠ j₀ → F j = f j + 1 := fun j h => ite_eq_right h
  have hF : ∀ j, (R (F j)).isSome := fun j => by
    by_cases h : j.1 = j₀
    · rw [F0 j h]; rfl
    · rw [F1 j h]; exact cons_some.2 (after_some.2 ⟨hf j, hla j h⟩)
  have L0 : ∀ j : Occ dW.out, j.1 = j₀ → lab R (F j) = -1 := fun j h => by rw [F0 j h]; rfl
  have L1 : ∀ j : Occ dW.out, j.1 ≠ j₀ → lab R (F j) = Real.exp (lab dc.out (f j)) := fun j h => by
    rw [F1 j h, hR, lab_cons_succ _ (after_some.2 ⟨hf j, hla j h⟩), lab_eq (after_eq (hla j h))]
  refine same_plain (fun j => ⟨F j, hF j⟩) (fun j j' h => ?_) (fun i => ?_) (fun j => ?_) fun j j' => ?_
  · have h : F j = F j' := congrArg Subtype.val h
    by_cases h1 : j.1 = j₀ <;> by_cases h2 : j'.1 = j₀
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [F0 j h1, F1 j' h2] at h; exact absurd h (Nat.succ_ne_zero _).symm
    · rw [F1 j h1, F0 j' h2] at h; exact absurd h (Nat.succ_ne_zero _)
    · rw [F1 j h1, F1 j' h2] at h
      have h := Nat.succ_injective h
      refine Subtype.ext (LW.inj j j' j.2 j'.2 (N.img_inj (N.q_sub (LW.pc j j.2)) (N.q_sub (LW.pc j' j'.2)) ?_))
      rw [← hU, ← hU, h]
  · obtain ⟨i, hi'⟩ := i
    cases i with
    | zero => exact ⟨⟨j₀, hj₀⟩, Subtype.ext (F0 _ rfl)⟩
    | succ i =>
      obtain ⟨hi, hl⟩ := after_some.1 (cons_some.1 hi')
      have h2 : (dc.piece m).a .right < (dc.piece i).a .right := (Lc.ord _ _ hm hi).1 hl
      have h3 : t' < (dc.piece i).b .right := by
        have h4 : (dc.piece m).b .right ≤ (dc.piece i).a .right := by
          by_contra h
          obtain ⟨r, hr⟩ := exists_between (lt_min (not_le.1 h) (times (Lc.pc i hi) .right).2.1)
          have hUU := overlap N.gc (Lc.pc m hm) (Lc.pc i hi) .right ⟨h2.trans hr.1, hr.2.trans_le (min_le_left _ _)⟩
            ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
          rw [Lc.inj m i hm hi hUU] at hl; exact lt_irrefl _ hl
        exact (fb.trans_le h4).trans (times (Lc.pc i hi) .right).2.1
      obtain ⟨q, hq, hqU, -⟩ := N.back (Lc.pc i hi) h3
      obtain ⟨j, hj, ej⟩ := LW.all q hq
      have e1 : f ⟨j, hj⟩ = i := Lc.inj _ _ (hf _) hi (by rw [hU, hqU]; exact congrArg _ ej)
      have hne : j ≠ j₀ := by
        rintro rfl
        have : i = m := Lc.inj _ _ hi hm (by rw [hUm, hqU, ← ej])
        rw [this] at hl; exact lt_irrefl _ hl
      exact ⟨⟨j, hj⟩, Subtype.ext ((F1 ⟨j, hj⟩ hne).trans (by rw [e1]))⟩
  · by_cases h : j.1 = j₀
    · have e : ob R ⟨F j, hF j⟩ = g := by
        have : ob R ⟨F j, hF j⟩ = ob R ⟨0, rfl⟩ := ob_eq (by show R (F j) = R 0; rw [F0 j h])
        rw [this]; rfl
      rw [e, LW.ob, h, hbead, hg, Lc.fld m hm]
    · have hs : (afterBead dc.out m (f j)).isSome := after_some.2 ⟨hf j, hla j h⟩
      have e : ob R ⟨F j, hF j⟩ = ob dc.out ⟨f j, hf j⟩ := by
        have h3 : ob R ⟨F j, hF j⟩ = ob R ⟨f j + 1, cons_some.2 hs⟩ := ob_eq (by show R (F j) = R (f j + 1); rw [F1 j h])
        exact h3.trans ((ob_cons_succ g hs (cons_some.2 hs)).trans (ob_eq (after_eq (hla j h))))
      rw [e, LW.ob, Lc.ob]
      exact N.bead_eq (LW.pc j j.2) (Lc.pc _ (hf j)) (hU j) (Or.inr (hpos j h)) k
  · show _ ↔ lab R (F j) < lab R (F j')
    rw [LW.ord _ _ j.2 j'.2]
    show (dW.piece j).a .right < (dW.piece j').a .right ↔ _
    by_cases h1 : j.1 = j₀ <;> by_cases h2 : j'.1 = j₀
    · rw [L0 j h1, L0 j' h2, h1, h2]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · rw [L0 j h1, L1 j' h2, h1, h0]
      exact ⟨fun _ => by linarith [Real.exp_pos (lab dc.out (f j'))], fun _ => hpos j' h2⟩
    · rw [L1 j h1, L0 j' h2, h2, h0]
      exact ⟨fun h => absurd (hpos j h1) h.not_gt, fun h => by linarith [Real.exp_pos (lab dc.out (f j))]⟩
    · rw [L1 j h1, L1 j' h2, Real.exp_lt_exp, Lc.ord _ _ (hf j) (hf j')]
      show _ ↔ (dc.piece (f j)).a .right < (dc.piece (f j')).a .right
      rw [ha j h1, ha j' h2]
      exact (N.mono.lt_iff_lt (S13G.time_a (LW.pc j j.2) .right) (S13G.time_a (LW.pc j' j'.2) .right)).symm

end Nest
end CriticalFK.P432
