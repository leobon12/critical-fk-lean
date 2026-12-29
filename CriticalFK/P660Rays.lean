import CriticalFK.P660Draw
import CriticalFK.P660Good

/-! P660: every node of a fan has, up to null sets, the law of the tree. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The number of the first entry in the window (0 if there is none). -/
def firstIndex (R : Rim) (m : ℕ → ℝ) : ℕ := if h : ∃ j, m j ∈ Ioo R.lo R.hi then Nat.find h else 0

theorem first_spec {R : Rim} {m : ℕ → ℝ} (h : ∃ j, m j ∈ Ioo R.lo R.hi) : R.First m (m (firstIndex R m)) := by
  have he : firstIndex R m = Nat.find h := by unfold firstIndex; rw [dite_eq_left h]
  refine ⟨firstIndex R m, rfl, ?_, ?_⟩
  · rw [he]; exact Nat.find_spec h
  · intro i hi; rw [he] at hi; exact Nat.find_min h hi

theorem first_unique {R : Rim} {m : ℕ → ℝ} {u v : ℝ} (hu : R.First m u) (hv : R.First m v) : u = v := by
  obtain ⟨i, hi, hui, hni⟩ := hu
  obtain ⟨j, hj, hvj, hnj⟩ := hv
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hnj i h (hi ▸ hui)).elim
    · exact h
    · exact (hni j h (hj ▸ hvj)).elim
  exact hi.symm.trans (hij ▸ hj)

/-- The state of the ray at depth `j`: the rim is the one of the script, the target `u` is the entry `(b, k)`, and the earlier
entries of the same list are outside of the window. -/
structure State (Φ : FanSpace T Z) (a : List ℕ) (s : ℕ → Line) (z : Z) (j : ℕ) : Prop where
  rate : 0 < (Φ.rim z (a.take j)).rate
  frame : frame T s (fun i => Φ.node z (a.take i)) j = ((Φ.rim z (a.take j)).origin, (Φ.rim z (a.take j)).rate)
  birth : (Φ.rim z (a.take j)).birth.length ≤ j
  inside : ∀ u ∈ Ioo (Φ.rim z (a.take j)).lo (Φ.rim z (a.take j)).hi, (Φ.rim z (a.take j)).own u ∈ Ioo (0 : ℝ) 1
  old : ∀ i < j, (s i).2.2.1 = (Φ.rim z (a.take j)).birth →
    Φ.marks z (s i).2.2.1 ((s i).2.2.2 + 1) ∉ Ioo (Φ.rim z (a.take j)).lo (Φ.rim z (a.take j)).hi

/-- The script which the ray of `z` follows. -/
def scriptOf (Φ : FanSpace T Z) (a : List ℕ) (z : Z) (j : ℕ) : Line :=
  (bySize (Φ.path z (a.take (j - 1))) (a.getD (j - 1) 0), decide ((Φ.rim z (a.take j)).birth = a.take j),
    (Φ.rim z (a.take j)).birth, firstIndex (Φ.rim z (a.take j)) fun k => Φ.marks z (Φ.rim z (a.take j)).birth (k + 1))

theorem rimFrom_snoc (v : List ℕ → CornerPath) : ∀ (a b : List ℕ) (R : Rim) (i : ℕ),
    rimFrom v b R (a ++ [i]) = (rimFrom v b R a).child (v (b ++ a)) i (b ++ a ++ [i])
  | [], b, R, i => by simp [rimFrom]
  | k :: a, b, R, i => by
    simp only [List.cons_append, rimFrom]
    rw [rimFrom_snoc v a (b ++ [k]) _ i]
    simp

theorem rim_snoc (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (i : ℕ) :
    Φ.rim z (a ++ [i]) = (Φ.rim z a).child (Φ.path z a) i (a ++ [i]) := by
  have := rimFrom_snoc (Φ.path z) a [] (startRim Φ.start) i
  simpa [FanSpace.rim] using this

theorem take_step {a : List ℕ} {j : ℕ} (hj : j < a.length) : a.take (j + 1) = a.take j ++ [a.getD j 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp

/-- What is needed of one sample of the fan at the depths `< d` of the ray. -/
def RayGood (Φ : FanSpace T Z) (a : List ℕ) (z : Z) (d : ℕ) : Prop := ∀ j < d, GoodStep T (Φ.node z (a.take j))

/-- The clause of targets. -/
def Aims (Φ : FanSpace T Z) (z : Z) : Prop :=
  ∀ a, ∃ u, (Φ.rim z a).First (fun j => Φ.marks z (Φ.rim z a).birth (j + 1)) u ∧
    sidePath (Φ.path z a) .left 0 = (Φ.rim z a).own u

theorem aim {Φ : FanSpace T Z} {z : Z} (h : Aims Φ z) (a : List ℕ) (j : ℕ) :
    Φ.marks z (scriptOf Φ a z j).2.2.1 ((scriptOf Φ a z j).2.2.2 + 1) ∈ Ioo (Φ.rim z (a.take j)).lo (Φ.rim z (a.take j)).hi ∧
    sidePath (Φ.path z (a.take j)) .left 0 =
      (Φ.rim z (a.take j)).own (Φ.marks z (scriptOf Φ a z j).2.2.1 ((scriptOf Φ a z j).2.2.2 + 1)) := by
  obtain ⟨u, h1, h2⟩ := h (a.take j)
  have h3 := first_spec (R := Φ.rim z (a.take j)) (m := fun j' => Φ.marks z (Φ.rim z (a.take j)).birth (j' + 1))
    (by obtain ⟨i, h5, h6, -⟩ := h1; rw [← h5] at h6; exact ⟨i, h6⟩)
  have h4 := first_unique h1 h3
  have h5 : u ∈ Ioo (Φ.rim z (a.take j)).lo (Φ.rim z (a.take j)).hi := by obtain ⟨i, -, h5, -⟩ := h1; exact h5
  rw [h4] at h2 h5
  exact ⟨h5, h2⟩

theorem state {Φ : FanSpace T Z} (hw : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) {a : List ℕ} {z : Z} {d : ℕ}
    (hd : d ≤ a.length) (hg : RayGood Φ a z d) (ha : Aims Φ z) : ∀ j ≤ d, State Φ a (scriptOf Φ a z) z j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : Φ.rim z (a.take 0) = startRim Φ.start := rfl
    have h1 : (startRim Φ.start).rate = 1 ∧ (startRim Φ.start).origin = 0 ∧ (startRim Φ.start).birth = [] := by
      cases Φ.start <;> simp [startRim, Rim.whole]
    refine ⟨by rw [h0, h1.1]; exact one_pos, by rw [h0, h1.1, h1.2.1]; rfl, by rw [h0, h1.2.2]; simp, ?_, by simp⟩
    rw [h0]
    intro u hu
    have : (startRim Φ.start).own u = u := by simp [Rim.own, h1.1, h1.2.1]
    rw [this]
    cases hs : Φ.start with
    | none => rw [hs] at hu; exact hu
    | some w => rw [hs] at hu; have := hw w hs; exact ⟨this.1.trans_lt hu.1, hu.2.trans_le this.2.2⟩
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have hgj := hg j (by omega)
    have hjl : j < a.length := by omega
    obtain ⟨t1, t2⟩ := aim ha a j
    have hr : Φ.rim z (a.take (j + 1)) = (Φ.rim z (a.take j)).child (Φ.path z (a.take j)) (a.getD j 0) (a.take (j + 1)) := by
      rw [take_step hjl, rim_snoc]
    have hlen : (a.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
    have hbi : ∀ i ≤ j, (scriptOf Φ a z i).2.2.1.length ≤ i → (scriptOf Φ a z i).2.2.1 ≠ a.take (j + 1) := by
      intro i hi h h'; rw [h', hlen] at h; omega
    have hb : ∀ i ≤ j, (scriptOf Φ a z i).2.2.1.length ≤ i := by
      intro i hi
      exact (state_birth hw hd hg ha i (by omega))
    rcases child_step (v := Φ.path z (a.take j)) ih.rate hgj.2.1 (hgj.2.2 (a.getD j 0)) (b := a.take (j + 1)) t2 with h | ⟨q, hq, h1, h2, h3, h4, h5, h6, h7⟩
    · rw [← hr] at h
      refine ⟨by rw [h]; exact one_pos, ?_, by rw [h]; exact hlen.le, ?_, ?_⟩
      · have : (scriptOf Φ a z (j + 1)).2.1 = true := by simp [scriptOf, h, Rim.whole]
        unfold P660.frame; rw [this, h]; rfl
      · rw [h]; intro u hu; rw [whole_own]; exact hu
      · intro i hi he; rw [h] at he
        exact absurd he (hbi i (by omega) (hb i (by omega)))
    · rw [← hr] at h1 h2 h3 h4 h5 h6 h7
      have hbl : (Φ.rim z (a.take (j + 1))).birth.length ≤ j := by rw [h1]; exact ih.birth
      refine ⟨h4, ?_, by omega, h7, ?_⟩
      · have hf : (scriptOf Φ a z (j + 1)).2.1 = false := by
          simp only [scriptOf, decide_eq_false_iff_not]
          intro h; rw [h, hlen] at hbl; omega
        have hq' : jumpAt (T.path (Φ.node z (a.take j))) (scriptOf Φ a z (j + 1)).1 = q := by
          have : (scriptOf Φ a z (j + 1)).1 = bySize (Φ.path z (a.take j)) (a.getD j 0) := rfl
          rw [this, jumpAt]
          change (jumpEnumeration (Φ.path z (a.take j)) _).getD _ = q
          rw [hq]; rfl
        unfold P660.frame
        rw [hf]
        simp only [Bool.false_eq_true, ite_false]
        rw [hq', ih.frame, h2, h3]
        rfl
      · intro i hi he hu
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · exact ih.old i hi (he.trans h1) (h5 hu)
        · exact h6 hu
where
  state_birth {Φ : FanSpace T Z} (hw : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) {a : List ℕ} {z : Z} {d : ℕ}
      (hd : d ≤ a.length) (hg : RayGood Φ a z d) (ha : Aims Φ z) (i : ℕ) (hi : i ≤ d) : (scriptOf Φ a z i).2.2.1.length ≤ i := by
    change (Φ.rim z (a.take i)).birth.length ≤ i
    induction i with
    | zero =>
      change (startRim Φ.start).birth.length ≤ 0
      cases Φ.start <;> simp [startRim, Rim.whole]
    | succ i ih =>
      have ih := ih (by omega)
      rw [take_step (by omega), rim_snoc]
      have hl : (a.take i ++ [a.getD i 0]).length ≤ i + 1 := by rw [List.length_append, List.length_take]; simp
      unfold Rim.child
      split
      · exact hl
      · split_ifs
        · exact hl
        · unfold Rim.pass; dsimp only; split_ifs
          · exact ih.trans (Nat.le_succ i)
          · exact hl

end CriticalFK.P660
