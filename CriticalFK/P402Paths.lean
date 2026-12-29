import CriticalFK.S21StatementsErasure

/-! P402: deterministic part, paths read by natural times. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402
open CriticalFK.S21

variable {n : ℕ}

def val (w : Fin n → Fin 2 × ℤ) (c : Fin 2) (k : ℕ) : ℤ :=
  if h : k < n then (if (w ⟨k, h⟩).1 = c then (w ⟨k, h⟩).2 else 0) else 0
def sz (w : Fin n → Fin 2 × ℤ) (k : ℕ) : ℝ :=
  if h : k < n then |((w ⟨k, h⟩).2 : ℝ)| else 0

theorem path_step (w : Fin n → Fin 2 × ℤ) (c : Fin 2) (k : ℕ) :
    wordPath w ((k : ℤ) + 1) c - wordPath w k c = val w c k := by
  unfold wordPath F10.partialSum val
  rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, ← Finset.sum_sub_distrib]
  have h1 : ∀ i : Fin n, ((if i.val < k + 1 then (if (w i).1 = c then (w i).2 else 0) else 0) -
      if i.val < k then (if (w i).1 = c then (w i).2 else 0) else 0) =
      if i.val = k then (if (w i).1 = c then (w i).2 else 0) else 0 := by
    intro i
    by_cases h : i.val < k
    · simp [h, Nat.lt_succ_of_lt h, h.ne]
    · by_cases h' : i.val = k
      · simp [h']
      · simp [h, h', show ¬ i.val < k + 1 by omega]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  by_cases h : k < n <;> simp only [h, dite_true, dite_false]
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin n) (fun i _ hi => ite_eq_right
      fun h' => hi (Fin.ext h')) (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    omega

theorem moveSize_eq (w : Fin n → Fin 2 × ℤ) (k : ℕ) : moveSize (wordPath w) k = sz w k := by
  have h : ∀ c, (wordPath w ((k : ℤ) + 1) c : ℝ) - wordPath w k c = val w c k := fun c => by
    exact_mod_cast path_step w c k
  unfold moveSize
  rw [h, h]
  unfold val sz
  by_cases h : k < n
  · simp only [h, dite_true]
    generalize w ⟨k, h⟩ = x
    obtain ⟨c, x⟩ := x
    fin_cases c <;> simp
  · simp [h]

theorem erasedPosition_eq (w : Fin n → Fin 2 × ℤ) (a t : ℕ) (P : ℝ) (c : Fin 2) :
    erasedPosition (wordPath w) a t P c =
      ∑ k ∈ Finset.Ico a t, if sz w k ≤ P then val w c k else 0 := by
  unfold erasedPosition
  have hi : Finset.Ico (a : ℤ) t = (Finset.Ico a t).image (Nat.cast : ℕ → ℤ) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image]
    exact ⟨fun h => ⟨x.toNat, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩
  rw [hi, Finset.sum_image (by intro x _ y _ h; exact_mod_cast h)]
  exact Finset.sum_congr rfl fun k _ => by rw [moveSize_eq, path_step]

/-- A bound for all segments bounds the erased range. -/
theorem erasedRange_le (w : Fin n → Fin 2 × ℤ) (a b : ℕ) (P B : ℝ) (hB : 0 ≤ B)
    (h : ∀ (c : Fin 2) (u v : ℕ), a ≤ u → u ≤ v → v ≤ b →
      |∑ k ∈ Finset.Ico u v, if sz w k ≤ P then (val w c k : ℝ) else 0| ≤ B) :
    erasedRange (wordPath w) a b P ≤ B := by
  have key : ∀ (c : Fin 2) (u v : ℕ), a ≤ u → u ≤ v → v ≤ b →
      |((erasedPosition (wordPath w) a v P c - erasedPosition (wordPath w) a u P c : ℤ) : ℝ)|
        ≤ B := by
    intro c u v hu huv hv
    rw [erasedPosition_eq, erasedPosition_eq, ← Finset.sum_Ico_consecutive _ hu huv,
      add_sub_cancel_left]
    push_cast
    exact h c u v hu huv hv
  unfold erasedRange
  rw [← Nat.le_floor_iff hB]
  refine Finset.sup_le fun uv huv => Finset.sup_le fun c _ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 huv
  rw [Finset.mem_Icc] at h1 h2
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ uv.1 by omega)
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ uv.2 by omega)
  rw [Nat.le_floor_iff hB, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, hu, hv]
  rcases le_total u v with huv | huv
  · rw [← abs_neg, ← Int.cast_neg, neg_sub]
    exact key c u v (by omega) huv (by omega)
  · exact key c v u (by omega) huv (by omega)

end CriticalFK.P402
