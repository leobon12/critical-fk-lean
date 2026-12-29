import CriticalFK.P487Weight
import CriticalFK.P487Join

/-! One step of the peeling: the disk is determined by the step and the fillings of its two parts;
the weight is the product of the weights. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P487
open S03 Function I01 S08 S48 F14

variable {E E' E₀ E₀' : Filling} {i : ℕ}

theorem reroot_unique {r : DiskDart E.2 ≃ DiskDart E₀.2} {r' : DiskDart E.2 ≃ DiskDart E₀'.2}
    (h : IsReroot E E₀ i r) (h' : IsReroot E E₀' i r') : E₀ = E₀' := by
  obtain ⟨q, D⟩ := E₀
  obtain ⟨q', D'⟩ := E₀'
  obtain rfl : q = q' := h.1.symm.trans h'.1
  refine congrArg (Sigma.mk q) (rigid (r.symm.trans r') ?_ ?_ ?_ ?_)
  · intro a
    obtain ⟨x, rfl⟩ := r.surjective a
    rw [← h.2.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.2.1 x
  · intro a
    obtain ⟨x, rfl⟩ := r.surjective a
    rw [← h.2.2.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.2.2.1 x
  · intro a
    obtain ⟨x, rfl⟩ := r.surjective a
    rw [← h.2.2.2.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.2.2.2.1 x
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · cases D with
      | inl u =>
        cases D' with
        | inl v => rfl
        | inr T => exact absurd T.2.property.1 (by omega)
      | inr T => exact absurd T.2.property.1 (by omega)
    · have hE : E.1 = q := h.1
      let m := (q - i % q) % q
      have hm : m < q := Nat.mod_lt _ hq
      have h1 : (m + i) % q = 0 := by
        have h2 := Nat.mod_lt i hq
        have h3 := Nat.div_add_mod i q
        simp only [m]
        rw [Nat.mod_add_mod, show q - i % q + i = q * (i / q + 1) by rw [Nat.mul_add]; omega,
          Nat.mul_mod_right]
      have e1 := h.2.2.2.2 m (by omega)
      have e2 := h'.2.2.2.2 m (by omega)
      simp only [h1] at e1 e2
      rw [← e1, ← e2, Option.map_map]
      congr 1; funext x; simp

/-- The weight of a filling. -/
def wt (T : Filling) : ℝ≥0∞ := S03.diskWeight X T.2

theorem reroot_wt {r : DiskDart E.2 ≃ DiskDart E₀.2} (h : IsReroot E E₀ i r) :
    wt E = wt E₀ := by
  have h1 := Nat.card_congr r
  rw [card_dart, card_dart] at h1
  have h0 := h.1
  have h2 : ∀ k a, r ((diskNext E.2)^[k] a) = (diskNext E₀.2)^[k] (r a) := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', h.2.2.1, ih]
  have h3 : diskLoops E.2 = diskLoops E₀.2 := by
    rw [card_loops, card_loops]
    refine Nat.card_congr (Quot.congr (r.subtypeEquiv h.2.2.2.1) fun a b => ?_)
    change _ ↔ ((∃ k, (diskNext E₀.2)^[k] (r a.val) = r b.val) ∨ diskFlip E₀.2 (r a.val) = r b.val)
    simp only [← h2, ← h.2.1, r.injective.eq_iff]; rfl
  unfold wt S03.diskWeight
  rw [h3, show diskVolume E.2 = diskVolume E₀.2 by omega]

/-- The weight of the exposed triangles and of the exposed loop. -/
def stepWt : Step → ℝ≥0∞
  | .bridge _ _ => 1
  | .face _ runs => 2 * ENNReal.ofReal X ^ (runs.length + runs.sum)

variable {T T' : Filling} {a : Step}

theorem attach_wt {C E : Piece T} (h : Attach T a C E) :
    wt T ≤ stepWt a * (wt C.filling * wt E.filling) := by
  have key : ∀ (v l v₁ l₁ v₂ l₂ m n : ℕ), v = v₁ + v₂ + m → l ≤ l₁ + l₂ + n →
      (2 : ℝ≥0∞) ^ l * ENNReal.ofReal X ^ v ≤ (2 ^ n * ENNReal.ofReal X ^ m) *
        ((2 ^ l₁ * ENNReal.ofReal X ^ v₁) * (2 ^ l₂ * ENNReal.ofReal X ^ v₂)) := by
    rintro v l v₁ l₁ v₂ l₂ m n rfl hl
    calc _ ≤ (2 : ℝ≥0∞) ^ (l₁ + l₂ + n) * ENNReal.ofReal X ^ (v₁ + v₂ + m) := by
          gcongr; exact one_le_two
      _ = _ := by simp only [pow_add]; ring
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    obtain ⟨h1, h2⟩ := bridge_weight C.filling.2 E₀.2 T hper e hjn
    rw [reroot_wt hr]
    have := key _ _ _ _ _ _ 0 0 h1 h2
    simp only [pow_zero, one_mul] at this
    rw [stepWt, one_mul]; exact this
  · obtain ⟨-, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    obtain ⟨h1, h2⟩ := bridge_weight E₀.2 C.filling.2 T hper e hjn
    rw [reroot_wt hr]
    have := key _ _ _ _ _ _ 0 0 h1 h2
    simp only [pow_zero, one_mul] at this
    rw [stepWt, one_mul, mul_comm]; exact this
  · obtain ⟨hn, hC, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    have hl := run_length s runs
    have ht : ((runWord s runs).filter id).length = runs.length := by rw [← ct_total, run_ct]
    obtain ⟨h1, h2⟩ := face_weight C.filling.2 E₀.2 (runWord s runs) T (by rw [ht]; exact hper.symm)
      (by rw [hl, ht, hC]) (by omega) e hjn
    rw [reroot_wt hr]
    rw [hl] at h1
    have := key _ _ _ _ _ _ _ 1 h1 h2
    rw [pow_one] at this
    exact this

theorem attach_unique {C E : Piece T} {C' E' : Piece T'} (h : Attach T a C E)
    (h' : Attach T' a C' E') (hp : T.1 = T'.1) (h0 : 0 < T.1) (hC : C.filling = C'.filling)
    (hE : E.filling = E'.filling) : T = T' := by
  obtain ⟨C, dC⟩ := C
  obtain ⟨E, dE⟩ := E
  obtain ⟨C', dC'⟩ := C'
  obtain ⟨E', dE'⟩ := E'
  obtain rfl : C = C' := hC
  obtain rfl : E = E' := hE
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    obtain ⟨-, E₀', r', e', hr', hper', hjn', -, -⟩ := h'
    have hq : E₀.1 = E₀'.1 := hr.1.symm.trans hr'.1
    rw [← hq] at hr'
    obtain rfl := reroot_unique hr hr'
    exact join_unique hjn hjn' hp h0
  · obtain ⟨-, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    obtain ⟨-, E₀', r', e', hr', hper', hjn', -, -⟩ := h'
    have hq : E₀.1 = E₀'.1 := hr.1.symm.trans hr'.1
    rw [← hq] at hr'
    obtain rfl := reroot_unique hr hr'
    exact join_unique hjn hjn' hp h0
  · obtain ⟨-, -, E₀, r, e, hr, hper, hjn, -, -⟩ := h
    obtain ⟨-, -, E₀', r', e', hr', hper', hjn', -, -⟩ := h'
    have hq : E₀.1 = E₀'.1 := hr.1.symm.trans hr'.1
    rw [← hq] at hr'
    obtain rfl := reroot_unique hr hr'
    exact join_unique hjn hjn' hp h0

theorem attach_child {C E : Piece T} (h : Attach T a C E) : C.filling.1 = a.child := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  exacts [h.1, h.1, h.2.1]

theorem step_left {b c : SideLengths} {j : ℕ} (hc : lengthStep b (.bridge .left j) = some c) :
    j + 2 ≤ b.left ∧ c = ⟨b.left - j - 2, b.right⟩ := by
  by_cases h : j + 2 ≤ b.left
  · exact ⟨h, by simpa [lengthStep, SideLengths.get, SideLengths.set, h] using hc.symm⟩
  · simp [lengthStep, SideLengths.get, h] at hc

theorem step_right {b c : SideLengths} {j : ℕ} (hc : lengthStep b (.bridge .right j) = some c) :
    j + 2 ≤ b.right ∧ c = ⟨b.left, b.right - j - 2⟩ := by
  by_cases h : j + 2 ≤ b.right
  · exact ⟨h, by simpa [lengthStep, SideLengths.get, SideLengths.set, h] using hc.symm⟩
  · simp [lengthStep, SideLengths.get, h] at hc

theorem step_face {b c : SideLengths} {s : Side} {runs : List ℕ}
    (hc : lengthStep b (.face s runs) = some c) : (0 < runs.length ∧ 2 ≤ b.get s + runs.length) ∧
      c = b.set s (b.get s + runs.length - 2) := by
  by_cases h : 0 < runs.length ∧ 2 ≤ b.get s + runs.length
  · exact ⟨h, by simpa only [lengthStep, h, and_self, ite_true, Option.some.injEq] using hc.symm⟩
  · simp only [lengthStep, h, ite_false, reduceCtorEq] at hc

theorem attach_survivor {b c : SideLengths} {C E : Piece T} (h : Attach T a C E)
    (hT : T.1 = b.perimeter) (hc : lengthStep b a = some c) : E.filling.1 = c.perimeter := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, E₀, r, e, hr, hper, -⟩ := h
    have := hr.1
    obtain ⟨hL, rfl⟩ := step_left hc
    simp only [SideLengths.perimeter] at hT ⊢; omega
  · obtain ⟨hj, E₀, r, e, hr, hper, -⟩ := h
    have := hr.1
    obtain ⟨hL, rfl⟩ := step_right hc
    simp only [SideLengths.perimeter] at hT ⊢; omega
  · obtain ⟨hn, hj, E₀, r, e, hr, hper, -⟩ := h
    have := hr.1
    obtain ⟨hL, rfl⟩ := step_face hc
    cases s <;> simp only [SideLengths.perimeter, SideLengths.set, SideLengths.get] at hT hL ⊢ <;> omega

#print axioms attach_unique
end CriticalFK.P487
