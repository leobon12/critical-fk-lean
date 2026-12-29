import CriticalFK.P1854Move
import CriticalFK.P1854Ends

/-! P1854: births have the whole rim, a good disk and a root on the circle. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth)
open S04 (boundaryLabel boundaryCircle)
open S48 (Rim)

/-! ### Births -/

theorem child_whole (R : Rim) (v : S07.CornerPath) (i : ℕ) (b : List ℕ) (h : R.birth ≠ b) (hb : (R.child v i b).birth = b) : R.child v i b = Rim.whole b := by
  unfold S48.Rim.child at hb ⊢
  cases hj : S07.jumpEnumeration v (S48.bySize v i) with
  | none => rfl
  | some j =>
    rw [hj] at hb
    dsimp only at hb ⊢
    by_cases h1 : 0 < S07.sideJump v j.2 j.1
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1] at hb ⊢
      unfold S48.Rim.pass at hb ⊢
      dsimp only at hb ⊢
      split_ifs at hb ⊢ with h2
      · exact absurd hb h
      · rfl

theorem born_whole {z : Germ} {τ : Tape} {a : List ℕ} (h : Born z τ a) : (gift z τ a).rim = Rim.whole a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i _ =>
    unfold Born at h
    rw [gift_snoc] at h ⊢
    refine child_whole _ _ _ _ (fun e => ?_) h
    have h1 := birth_len z τ a
    rw [e, List.length_append] at h1
    exact absurd h1 (by simp)

variable {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ}

theorem start_disk (G : Gift) (m : P660.Marks) (a : List ℕ) : (G.start m a).1 = G.disk.1 := by
  unfold Gift.start; split_ifs <;> rfl

theorem born_left (hN : NodesAt S τ) (h : BornAt S τ A) (j : ℕ) : (giftAt S τ A).Left (τ A.1).1 j := by
  have h1 : (giftAt S τ A).rim = Rim.whole A.2 := born_whole h
  unfold Gift.Left
  rw [h1]
  exact hN.unit _ _ _

/-- The disk of a birth is good, its root lies on the circle. -/
theorem born_good (hN : NodesAt S τ) (h : BornAt S τ A) : P1863.GoodDisk (diskAt S τ A) ∧ (giftAt S τ A).disk.2 ∈ boundaryCircle := by
  have r := hN.ray A 0 (born_left hN h 0)
  refine ⟨?_, ?_⟩
  · have := r.disk
    unfold scaled at this
    rwa [start_disk] at this
  · have h2 : ‖((giftAt S τ A).start (τ A.1).1 A.2).2‖ = 1 := r.good.marks.1
    have h3 : (giftAt S τ A).start (τ A.1).1 A.2 = birthDisk (giftAt S τ A).disk ((τ A.1).1 A.2 0) := ite_eq_left h
    rw [h3] at h2
    have h4 : ‖S04.circleFrom (giftAt S τ A).disk.2 _‖ = 1 := h2
    unfold S04.circleFrom at h4
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h4

end CriticalFK.P1854
