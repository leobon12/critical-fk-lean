import CriticalFK.S48DefsFan
import CriticalFK.P142Measurable

/-! P660: the inherited window along one ray of the fan: it never contains an earlier target, and its new coordinate runs over `(0,1)`. -/
noncomputable section
open Set
open scoped Classical NNReal ENNReal
namespace CriticalFK.P660
open S48 S07

/-- What is needed of the length path at a node. -/
def PathGood (v : CornerPath) : Prop :=
  (∀ a t, 0 ≤ sidePath v a t) ∧ ∀ n j, jumpEnumeration v n = some j → ∀ a, lowest v a j.1 ≤ sideLeft v a j.1

/-- Position of the pinch of the jump `(t, a)`, counted from the source. -/
def pinch (v : CornerPath) (j : ℝ≥0 × Side) : ℝ :=
  match j.2 with
  | .left => sidePath v .left 0 - sideLeft v .left j.1
  | .right => sidePath v .left 0 + sidePath v .right j.1

theorem own_back {R : Rim} (h : R.rate ≠ 0) (q : ℝ) : R.own (R.back q) = q := by
  unfold Rim.own Rim.back; field_simp; ring
theorem own_mono {R : Rim} (h : 0 < R.rate) {p q : ℝ} : R.own p < R.own q ↔ p < q := by
  unfold Rim.own; rw [mul_lt_mul_iff_left₀ h]; simp

/-- One inherited step. `u` is the target in the old window, `u'` a point of the new one. -/
theorem pass_step {R : Rim} (h : 0 < R.rate) {v : CornerPath} (hv : PathGood v) {n : ℕ} {j : ℝ≥0 × Side}
    (hj : jumpEnumeration v n = some j) (hs : sideJump v j.2 j.1 < 0) {b : List ℕ} {u : ℝ}
    (hu : sidePath v .left 0 = R.own u) :
    R.pass v j.1 j.2 b = Rim.whole b ∨
    ((R.pass v j.1 j.2 b).birth = R.birth ∧ (R.pass v j.1 j.2 b).origin = R.back (pinch v j) ∧
      (R.pass v j.1 j.2 b).rate = R.rate / |sideJump v j.2 j.1| ∧
      Ioo (R.pass v j.1 j.2 b).lo (R.pass v j.1 j.2 b).hi ⊆ Ioo R.lo R.hi ∧
      u ∉ Ioo (R.pass v j.1 j.2 b).lo (R.pass v j.1 j.2 b).hi ∧
      ∀ u' ∈ Ioo (R.pass v j.1 j.2 b).lo (R.pass v j.1 j.2 b).hi, (R.pass v j.1 j.2 b).own u' ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨t, a⟩ := j
  have hJ : 0 < |sideJump v a t| := abs_pos.2 hs.ne
  have hJe : |sideJump v a t| = sideLeft v a t - sidePath v a t := by
    rw [abs_of_neg hs]; unfold sideJump; ring
  have hlow := hv.2 n _ hj
  have h0 := hv.1
  have ho : ∀ x y : ℝ, R.back x < y ↔ x < R.own y := fun x y => by rw [← own_mono h, own_back h.ne']
  have ho' : ∀ x y : ℝ, y < R.back x ↔ R.own y < x := fun x y => by rw [← own_mono h, own_back h.ne']
  have hown : ∀ (c u' : ℝ), (u' - R.back c) * (R.rate / |sideJump v a t|) = (R.own u' - c) / |sideJump v a t| := by
    intro c u'; unfold Rim.back Rim.own; have := h.ne'; field_simp; ring
  cases a
  all_goals
    unfold Rim.pass
    dsimp only
    split_ifs with hlt
    · right
      refine ⟨rfl, rfl, rfl, Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _), ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        have h3 := (ho _ _).1 ((le_max_right _ _).trans_lt h1)
        have h4 := (ho' _ _).1 (h2.trans_le (min_le_right _ _))
        rw [← hu] at h3 h4
        first
        | linarith [h0 .left t]
        | linarith [h0 .right t]
      · rintro u' ⟨h1, h2⟩
        have h3 := (ho _ _).1 ((le_max_right _ _).trans_lt h1)
        have h4 := (ho' _ _).1 (h2.trans_le (min_le_right _ _))
        change (u' - R.back _) * (R.rate / _) ∈ _
        rw [hown]
        constructor
        · refine div_pos ?_ hJ
          first
          | linarith [hlow .left]
          | linarith [hlow .right]
        · rw [div_lt_one hJ, hJe]
          first
          | linarith [hlow .left]
          | linarith [hlow .right]
    · left; rfl

theorem jumpSize_eq {v : CornerPath} {n : ℕ} {j} (h : jumpEnumeration v n = some j) : jumpSize v n = |sideJump v j.2 j.1| := by
  simp [jumpSize, h]

/-- One step along a ray, with the jump of number `n`. -/
theorem child_step {R : Rim} (h : 0 < R.rate) {v : CornerPath} (hv : PathGood v) {i : ℕ} (hi : (jumpEnumeration v (bySize v i)).isSome)
    {b : List ℕ} {u : ℝ} (hu : sidePath v .left 0 = R.own u) :
    R.child v i b = Rim.whole b ∨
    ∃ j, jumpEnumeration v (bySize v i) = some j ∧ ((R.child v i b).birth = R.birth ∧ (R.child v i b).origin = R.back (pinch v j) ∧
      (R.child v i b).rate = R.rate / |sideJump v j.2 j.1| ∧ 0 < (R.child v i b).rate ∧
      Ioo (R.child v i b).lo (R.child v i b).hi ⊆ Ioo R.lo R.hi ∧
      u ∉ Ioo (R.child v i b).lo (R.child v i b).hi ∧
      ∀ u' ∈ Ioo (R.child v i b).lo (R.child v i b).hi, (R.child v i b).own u' ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hi
  have hJ : sideJump v j.2 j.1 ≠ 0 := ((P142.isJumpEnumeration.2 v).1 j |>.2 ⟨_, hj⟩).2.2
  unfold Rim.child
  rw [hj]
  dsimp only
  split_ifs with hp
  · exact Or.inl rfl
  · have hs : sideJump v j.2 j.1 < 0 := lt_of_le_of_ne (not_lt.1 hp) hJ
    rcases pass_step h hv hj hs (b := b) hu with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j, rfl, h1, h2, h3, by rw [h3]; exact div_pos h (abs_pos.2 hJ), h4, h5, h6⟩

theorem whole_own (b : List ℕ) (u : ℝ) : (Rim.whole b).own u = u := by simp [Rim.whole, Rim.own]

end CriticalFK.P660
#print axioms CriticalFK.P660.child_step
