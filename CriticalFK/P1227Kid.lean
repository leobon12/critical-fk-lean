import CriticalFK.P909Data
import CriticalFK.P652Rim
import CriticalFK.P652Build
import CriticalFK.P910Regular

/-! P1227: the windows of the inherited children of a root: disjoint, inside of the start window, without the target. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 S07 P908 P909 P652

/-- Windows `c i` (those with `(c i).1 = []`) in the start window `(lo, hi)` with the target `u`. -/
structure Board (c : ℕ → Coord) (lo hi u : ℝ) : Prop where
  rate : ∀ i, (c i).1 = [] → 0 < (c i).2.2.2.2
  pos : ∀ i, (c i).1 = [] → 0 ≤ (c i).2.1
  lt : ∀ i, (c i).1 = [] → (c i).2.1 < (c i).2.2.1
  le : ∀ i, (c i).1 = [] → (c i).2.2.1 ≤ 1
  own0 : ∀ i, (c i).1 = [] → 0 ≤ ownC (c i) (c i).2.1
  own1 : ∀ i, (c i).1 = [] → ownC (c i) (c i).2.2.1 ≤ 1
  sub : ∀ i, (c i).1 = [] → lo ≤ (c i).2.1 ∧ (c i).2.2.1 ≤ hi
  free : ∀ i, (c i).1 = [] → u ∉ Ioo (c i).2.1 (c i).2.2.1
  disj : ∀ i j, (c i).1 = [] → (c j).1 = [] → i ≠ j → Disjoint (Ioo (c i).2.1 (c i).2.2.1) (Ioo (c j).2.1 (c j).2.2.1)
  whole : ∀ i, (c i).1 ≠ [] → c i = ([i], 0, 1, 0, 1)

/-- A path on which everything is read rightly. -/
def Fine (v : CornerPath) : Prop := P660.PathGood v ∧ v ∈ P660.RankSet ∧ v.1 < ⊤

theorem kid_eq {v : CornerPath} (hv : Fine v) (w : Option (ℝ × ℝ)) (i : ℕ) : kid w v i = toCoord ((startRim w).child v i [i]) :=
  (child_eq hv.1.1 hv.2.1 _ _ _).symm

theorem start_simple (w : Option (ℝ × ℝ)) : (startRim w).birth = [] ∧ (startRim w).origin = 0 ∧ (startRim w).rate = 1 := by
  cases w <;> exact ⟨rfl, rfl, rfl⟩

/-- Where the window of a jump sits. -/
def spot (v : CornerPath) (j : ℝ≥0 × Side) : Set ℝ :=
  match j.2 with
  | .left => Ioo (sidePath v .left 0 - lowest v .left j.1) (sidePath v .left 0 - sidePath v .left j.1)
  | .right => Ioo (sidePath v .left 0 + sidePath v .right j.1) (sidePath v .left 0 + lowest v .right j.1)

theorem spot_disj {v : CornerPath} (hv : ∀ a t, 0 ≤ sidePath v a t) {j j' : ℝ≥0 × Side} (h : j ≠ j') : Disjoint (spot v j) (spot v j') := by
  have hlow : ∀ (a : Side) {s t : ℝ≥0}, s < t → lowest v a t ≤ sidePath v a s := fun a s t h =>
    csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact hv a r⟩ ⟨s, h, rfl⟩
  have h0 := hv
  obtain ⟨t, a⟩ := j
  obtain ⟨t', a'⟩ := j'
  rw [Set.disjoint_left]
  cases a <;> cases a' <;> rintro x ⟨h1, h2⟩ ⟨h3, h4⟩ <;> dsimp only at h1 h2 h3 h4
  · have : t ≠ t' := fun e => h (by rw [e])
    rcases this.lt_or_gt with h5 | h5
    · linarith [hlow .left h5]
    · linarith [hlow .left h5]
  · linarith [h0 .left t, h0 .right t']
  · linarith [h0 .left t', h0 .right t]
  · have : t ≠ t' := fun e => h (by rw [e])
    rcases this.lt_or_gt with h5 | h5
    · linarith [hlow .right h5]
    · linarith [hlow .right h5]

/-- An inherited child sits at the spot of its jump. -/
theorem child_spot {v : CornerPath} {w : Option (ℝ × ℝ)} {i : ℕ} (h : ((startRim w).child v i [i]).birth = []) :
    ∃ j, jumpEnumeration v (bySize v i) = some j ∧ Ioo ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi ⊆ spot v j := by
  obtain ⟨-, h1, h2⟩ := start_simple w
  have hb : ∀ q, (startRim w).back q = q := fun q => by unfold Rim.back; rw [h1, h2]; ring
  unfold Rim.child at h ⊢
  cases hj : jumpEnumeration v (bySize v i) with
  | none => rw [hj] at h; exact absurd h (by simp [Rim.whole])
  | some j =>
    rw [hj] at h
    refine ⟨j, rfl, ?_⟩
    dsimp only at h ⊢
    by_cases hp : 0 < sideJump v j.2 j.1
    · rw [ite_eq_left hp] at h; exact absurd h (by simp [Rim.whole])
    · rw [ite_eq_right hp] at h ⊢
      obtain ⟨t, a⟩ := j
      cases a <;>
      · unfold Rim.pass at h ⊢
        dsimp only at h ⊢
        split_ifs at h ⊢
        · simp only [hb]
          exact Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
        · exact absurd h (by simp [Rim.whole])

theorem kid_board {v : CornerPath} (hv : Fine v) {w : Option (ℝ × ℝ)} (hw : ∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) :
    Board (kid w v) (startRim w).lo (startRim w).hi (sidePath v .left 0) := by
  have hc : kid w v = fun i => toCoord ((startRim w).child v i [i]) := funext (kid_eq hv w)
  obtain ⟨h0, h1, h2⟩ := start_simple w
  have hr := P910.bySize_spec hv.2.2 hv.2.1
  have hown : sidePath v .left 0 = (startRim w).own (sidePath v .left 0) := by unfold Rim.own; rw [h1, h2]; ring
  have hs := fun i => P660.child_step (R := startRim w) (by rw [h2]; exact one_pos) hv.1 (hr.2.1 i) (b := [i]) hown
  have hwin := fun i => window_child (window_start hw) v i [i]
  have hin : ∀ i, ((startRim w).child v i [i]).birth = [] → ∃ j, jumpEnumeration v (bySize v i) = some j ∧
      (((startRim w).child v i [i]).birth = (startRim w).birth ∧ ((startRim w).child v i [i]).origin = (startRim w).back (P660.pinch v j) ∧
      ((startRim w).child v i [i]).rate = (startRim w).rate / |sideJump v j.2 j.1| ∧ 0 < ((startRim w).child v i [i]).rate ∧
      Ioo ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi ⊆ Ioo (startRim w).lo (startRim w).hi ∧
      sidePath v .left 0 ∉ Ioo ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi ∧
      ∀ u' ∈ Ioo ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi, ((startRim w).child v i [i]).own u' ∈ Ioo (0 : ℝ) 1) := fun i h => by
    rcases hs i with h' | h'
    · rw [h'] at h; exact absurd h (by simp [Rim.whole])
    · exact h'
  have hcl : ∀ i, ((startRim w).child v i [i]).birth = [] → ∀ u' ∈ Icc ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi,
      ((startRim w).child v i [i]).own u' ∈ Icc (0 : ℝ) 1 := fun i h => by
    obtain ⟨j, -, -, -, -, -, -, -, h7⟩ := hin i h
    have hcont : Continuous ((startRim w).child v i [i]).own := by unfold Rim.own; fun_prop
    have h8 : closure (Ioo ((startRim w).child v i [i]).lo ((startRim w).child v i [i]).hi) ⊆ ((startRim w).child v i [i]).own ⁻¹' Icc 0 1 :=
      (isClosed_Icc.preimage hcont).closure_subset_iff.2 fun u hu => Ioo_subset_Icc_self (h7 u hu)
    rwa [closure_Ioo (hwin i).2.1.ne] at h8
  rw [hc]
  exact
  { rate := fun i h => by obtain ⟨j, -, -, -, -, h4, -⟩ := hin i h; exact h4
    pos := fun i _ => (hwin i).1
    lt := fun i _ => (hwin i).2.1
    le := fun i _ => (hwin i).2.2
    own0 := fun i h => (hcl i h _ (left_mem_Icc.2 (hwin i).2.1.le)).1
    own1 := fun i h => (hcl i h _ (right_mem_Icc.2 (hwin i).2.1.le)).2
    sub := fun i h => by obtain ⟨j, -, -, -, -, -, h5, -⟩ := hin i h; exact (Ioo_subset_Ioo_iff (hwin i).2.1).1 h5
    free := fun i h => by obtain ⟨j, -, -, -, -, -, -, h6, -⟩ := hin i h; exact h6
    disj := fun i k h h' hik => by
      obtain ⟨j, hj, hj'⟩ := child_spot h
      obtain ⟨l, hl, hl'⟩ := child_spot h'
      refine (spot_disj hv.1.1 fun e => ?_).mono hj' hl'
      subst e
      exact hik (hr.1 (((P142.isJumpEnumeration.2 v).2 _ _ _ hj hl)))
    whole := fun i h => by
      rcases hs i with h' | ⟨j, -, h1, -⟩
      · change toCoord _ = _; rw [h']; rfl
      · exact absurd (h1.trans h0) h }

theorem rank_inj {v : CornerPath} (hv : Fine v) : Function.Injective (rankM v) := fun i j h =>
  (P910.bySize_spec hv.2.2 hv.2.1).1 (by rw [bySize_eq hv.2.1, bySize_eq hv.2.1, h])

/-- **The windows of the children are windows.** -/
theorem kid_valid {c : ℕ → Coord} {lo hi u : ℝ} (h : Board c lo hi u) (i : ℕ) (hi' : (c i).1 = []) :
    0 ≤ ownC (c i) (c i).2.1 ∧ ownC (c i) (c i).2.1 < ownC (c i) (c i).2.2.1 ∧ ownC (c i) (c i).2.2.1 ≤ 1 :=
  ⟨h.own0 i hi', by unfold ownC; exact mul_lt_mul_of_pos_right (by linarith [h.lt i hi']) (h.rate i hi'), h.own1 i hi'⟩

end CriticalFK.P1227
#print axioms CriticalFK.P1227.kid_board
