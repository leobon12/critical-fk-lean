import CriticalFK.P656Frame
import CriticalFK.P656Boundary

/-! P1999: a frame does not depend on the slot from which the rim is counted. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open I01

theorem gap_mod {p i j k : ℕ} (hj : j < p) (hp : 0 < p) :
    ((i + k) % p + p - (i + j) % p) % p = (k + p - j) % p := by
  have hB := Nat.mod_lt (i + j) hp
  have h1 : ((i + k) % p + p - (i + j) % p) + (i + j) ≡ (k + p - j) + (i + j) [MOD p] := by
    have a1 : (i + j) ≡ (i + j) % p [MOD p] := (Nat.mod_modEq _ _).symm
    have a2 : (i + k) % p ≡ i + k [MOD p] := Nat.mod_modEq _ _
    calc _ ≡ ((i + k) % p + p - (i + j) % p) + (i + j) % p [MOD p] := a1.add_left _
      _ = (i + k) % p + p := by omega
      _ ≡ i + k + p [MOD p] := a2.add_right _
      _ = (k + p - j) + (i + j) := by omega
  exact Nat.ModEq.add_right_cancel' _ h1

theorem frameAt_rotate {B : List ℕ} {p : ℕ} (hB : B.length = p) (hp : 0 < p) (i : ℕ) {k j : ℕ} (hj : j < p) :
    frameAt (B.rotate i) k j = frameAt B ((i + k) % p) ((i + j) % p) := by
  have hl : (B.rotate i).length = p := by rw [List.length_rotate, hB]
  have h1 : (B.rotate i).rotate (j % p) = B.rotate ((i + j) % p % p) := by
    rw [List.rotate_rotate, Nat.mod_eq_of_lt hj, Nat.mod_mod]
    conv_rhs => rw [← hB, List.rotate_mod]
  have h2 : (k + p - j % p) % p = ((i + k) % p + p - (i + j) % p % p) % p := by
    rw [Nat.mod_eq_of_lt hj, Nat.mod_mod, gap_mod hj hp]
  unfold frameAt
  dsimp only
  rw [hl, hB, h1, h2]

theorem idx_rotate {B : List ℕ} {p : ℕ} (hB : B.length = p) (hn : B.Nodup) (i : ℕ) {t : ℕ} (ht : t ∈ B) :
    (i + (B.rotate i).idxOf t) % p = B.idxOf t := by
  have hp : 0 < p := by rw [← hB]; exact List.length_pos_of_mem ht
  have ht' : t ∈ B.rotate i := List.mem_rotate.2 ht
  have hi := List.idxOf_lt_length_iff.2 ht'
  have h1 := List.getElem?_idxOf ht'
  rw [List.getElem?_rotate (by rwa [List.length_rotate] at hi), hB] at h1
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
  have h4 := hn.idxOf_getElem _ h2
  rw [h3] at h4
  rw [h4, Nat.add_comm]

theorem get_rotate {B : List ℕ} {p : ℕ} (hB : B.length = p) (i : ℕ) {k : ℕ} (hk : k < p) : (B.rotate i)[k]? = B[(i + k) % p]? := by
  rw [List.getElem?_rotate (by rwa [hB]), hB, Nat.add_comm]

/-- The labels, read from the source. -/
theorem fract_turn {p i j k : ℕ} (hp : 0 < p) : Int.fract ((((i + j) % p : ℕ) : ℝ) / p - ((i + k) % p : ℕ) / p) = Int.fract ((j : ℝ) / p - (k : ℝ) / p) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : ∀ m : ℕ, ((m % p : ℕ) : ℝ) / p = (m : ℝ) / p - (m / p : ℕ) := fun m => by
    have : (m : ℝ) = p * (m / p : ℕ) + (m % p : ℕ) := by exact_mod_cast (Nat.div_add_mod m p).symm
    rw [eq_sub_iff_add_eq, div_add' _ _ _ hp', this]; ring
  rw [key, key, Int.fract_eq_fract]
  generalize (i + k) / p = a
  generalize (i + j) / p = b
  refine ⟨(a : ℤ) - b, ?_⟩
  push_cast
  field_simp
  ring
end CriticalFK.P1999
