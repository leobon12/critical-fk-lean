import CriticalFK.P2185Generic
import CriticalFK.P1649Loc

/-! P2233, part 1: the place on the rim of a slot of the first frame, from its height: S ± (g - length of the side), modulo the length of the rim, where S is the place of the source (`place_of`); the same formula in the limit (`land_sign`), and the step from
one to the other (`near_place`). The target is not used, so it does no harm that its place jumps when it is at the root. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2233
open I01 S08 P598 P1645 P2114 P965 P1649
open P1153 (path)

/-- **Places from heights**: i = S ± (g - l) + k·R with 0 ≤ i < R, all in the unit of the scale and near their limits, with r strictly inside. -/
theorem near_place {a b L H r : ℝ} {m : ℤ} {σ : ℝ} (hσ : |σ| = 1) (hr : r = a + σ * (H - b) + m * L) (h0 : 0 < r) (h1 : r < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (a' b' L' u i : ℝ) (k : ℤ), |a' - a| < η → |b' - b| < η → |L' - L| < η → |u - H| < η → i = a' + σ * (u - b') + k * L' → 0 ≤ i → i < L' → |i - r| < δ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 5 + |(m:ℝ)| := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hd : 0 < min δ (min r (L - r)) := lt_min hδ (lt_min h0 (by linarith))
  refine ⟨min δ (min r (L - r)) / M, by positivity, fun a' b' L' u i k q1 q2 q3 q4 hi i0 i1 => ?_⟩
  set η := min δ (min r (L - r)) / M with hη
  have η0 : 0 < η := by positivity
  have e : M * η = min δ (min r (L - r)) := by rw [hη]; field_simp
  have e1 : M * η ≤ δ := e.trans_le (min_le_left _ _)
  have e2 : M * η ≤ r := e.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : M * η ≤ L - r := e.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set E := (a' - a) + σ * ((u - H) - (b' - b)) + m * (L' - L) with hE
  have hE1 : |E| ≤ 3 * η + |(m:ℝ)| * η := by
    have t1 : |σ * ((u - H) - (b' - b))| ≤ 2 * η := by
      rw [abs_mul, hσ, one_mul]; exact (abs_sub _ _).trans (by linarith)
    have t2 : |(m:ℝ) * (L' - L)| ≤ |(m:ℝ)| * η := by rw [abs_mul]; gcongr
    have := abs_add_three (a' - a) (σ * ((u - H) - (b' - b))) (m * (L' - L))
    linarith
  have hE2 : |E| ≤ (M - 2) * η := by rw [hM]; linarith
  have hE3 := abs_le.1 hE2
  have key : i = r + ((k - m : ℤ) : ℝ) * L' + E := by rw [hi, hr, hE]; push_cast; ring
  have q3' := abs_lt.1 q3
  have L0 : 0 < L' := i0.trans_lt i1
  have hk : k - m = 0 := by
    rcases lt_trichotomy (k - m) 0 with h | h | h
    · have h' : ((k - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - m ≤ -1 by omega)
      nlinarith
    · exact h
    · have h' : (1 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast h
      nlinarith
  rw [key, hk, Int.cast_zero, zero_mul, add_zero, add_sub_cancel_left]
  nlinarith

/-- The sign of a side: to the right the places grow with the height. -/
def sg : F14.Side → ℤ
  | .left => -1
  | .right => 1

/-- **The place of a slot of the first frame**, counted from the source. -/
theorem place_of {x : PalmSample} {n : S12.Address} {R T S g v : ℕ} (F : Start x n R T S) {s : F14.Side} (h : On x n 0 s g v) :
    ∃ (i : ℕ) (k : ℤ), Rim x n i v ∧ i < R ∧ (i : ℤ) = S + sg s * ((g : ℤ) - sideLen x n 0 s) + k * R := by
  have h1 := F.hT; have h2 := F.hS; have h3 := F.len; have h4 := F.cyc
  have hR : 0 < R := by omega
  cases s with
  | left =>
    obtain ⟨h5, h6⟩ := (F.left g v).1 h
    refine ⟨_, ?_, h6, Nat.mod_lt _ hR, ?_⟩
    · exact (if S + sideLen x n 0 .left + 1 = T then 1 else 0) - ((T + R - 1 - g) / R : ℕ)
    · have h7 := Nat.div_add_mod (T + R - 1 - g) R
      have h8 : (((T + R - 1 - g : ℕ)) : ℤ) = T + R - 1 - g := by omega
      have h9 : ((T + R - 1 - g : ℕ) : ℤ) = R * ((T + R - 1 - g) / R : ℕ) + ((T + R - 1 - g) % R : ℕ) := by exact_mod_cast h7.symm
      rw [h8] at h9
      generalize (((T + R - 1 - g) / R : ℕ) : ℤ) = q at h9 ⊢
      generalize (((T + R - 1 - g) % R : ℕ) : ℤ) = i at h9 ⊢
      simp only [sg]
      split_ifs with h
      · have : (T : ℤ) = S + sideLen x n 0 .left + 1 := by exact_mod_cast h.symm
        linear_combination (-1 : ℤ) * h9 + this
      · have : (T : ℤ) + R = S + sideLen x n 0 .left + 1 := by exact_mod_cast (h4.resolve_left h).symm
        linear_combination (-1 : ℤ) * h9 + this
  | right =>
    obtain ⟨h5, h6⟩ := (F.right g v).1 h
    refine ⟨_, ?_, h6, Nat.mod_lt _ hR, ?_⟩
    · exact (if S + sideLen x n 0 .left + 1 = T then 1 else 0) - ((T + 1 + g) / R : ℕ)
    · have h7 := Nat.div_add_mod (T + 1 + g) R
      have h9 : (T : ℤ) + 1 + g = R * ((T + 1 + g) / R : ℕ) + ((T + 1 + g) % R : ℕ) := by exact_mod_cast h7.symm
      have h10 : (R : ℤ) = sideLen x n 0 .left + sideLen x n 0 .right + 2 := by exact_mod_cast h3
      generalize (((T + 1 + g) / R : ℕ) : ℤ) = q at h9 ⊢
      generalize (((T + 1 + g) % R : ℕ) : ℤ) = i at h9 ⊢
      simp only [sg]
      split_ifs with h
      · have : (T : ℤ) = S + sideLen x n 0 .left + 1 := by exact_mod_cast h.symm
        linear_combination (-1 : ℤ) * h9 + this - h10
      · have : (T : ℤ) + R = S + sideLen x n 0 .left + 1 := by exact_mod_cast (h4.resolve_left h).symm
        linear_combination (-1 : ℤ) * h9 + this - h10

/-- The formula for r in the limit (`P2185.land_way`), with the sign of the side. -/
theorem land_sign {p : S12.PrimaryNode} (hP : 0 < perimOf p) (s : F14.Side) (r : ℝ) :
    ∃ m : ℤ, r = sourceOf p * perimOf p + (sg s : ℝ) * (fall s (perimOf p) (aimOf p) r - sideVal (path p) s 0) + m * perimOf p := by
  obtain ⟨m, hm⟩ := P2185.aim_way hP
  have h0 : perimOf p = sideVal (path p) .left 0 + sideVal (path p) .right 0 := rfl
  cases s
  · simp only [fall, fallLeft, sg]
    split_ifs
    · exact ⟨m, by push_cast; linarith⟩
    · exact ⟨m + 1, by push_cast; linarith⟩
  · simp only [fall, fallRight, sg]
    split_ifs
    · exact ⟨m + 1, by push_cast; linarith⟩
    · exact ⟨m, by push_cast; linarith⟩

end CriticalFK.P2233
