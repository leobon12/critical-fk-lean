import CriticalFK.P1297Endpoints

/-! P1507. First exit: the mass of the words which visit a far set and end at z is at most the
largest mass of the words from the far set to z. Induction on the length, no stopping times. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1507
open I01 P1297

lemma tsum_list {α : Type*} (f : List α → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑' a, ∑' w, f (a :: w) := by
  let g : List α → ℝ≥0∞ := fun w => match w with | [] => f [] | _ :: _ => 0
  let k : List α → ℝ≥0∞ := fun w => match w with | [] => 0 | a :: u => f (a :: u)
  have h1 : ∀ w, f w = g w + k w := fun w => by cases w <;> simp [g, k]
  have h2 : ∑' w, g w = f [] := by
    refine tsum_eq_single [] fun w hw => ?_
    cases w with
    | nil => exact absurd rfl hw
    | cons a u => rfl
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    simpa using h
  have h3 : ∑' w, k w = ∑' p : α × List α, f (p.1 :: p.2) := by
    rw [← hinj.tsum_eq (f := k)]
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons a u => exact ⟨(a, u), rfl⟩
  rw [tsum_congr h1, ENNReal.tsum_add, h2, h3, ENNReal.tsum_prod (f := fun a u => f (a :: u))]

lemma endpoint_nil : wordEndpoint [] = 0 := rfl

lemma endpoint_cons (a : S08.RawMove) (w : List S08.RawMove) :
    wordEndpoint (a :: w) = wordEndpoint [a] + wordEndpoint w := by
  simp [wordEndpoint]

lemma weight_cons (a : S08.RawMove) (w : List S08.RawMove) : rawWordWeight (a :: w) =
    ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) * rawWordWeight w := by
  simp [rawWordWeight]

/-- Some prefix, started at s, is in the far set. -/
def Visits (F : Set (ℤ × ℤ)) (s : ℤ × ℤ) (w : List S08.RawMove) : Prop :=
  ∃ k, s + wordEndpoint (w.take k) ∈ F

lemma visits_cons {F : Set (ℤ × ℤ)} {s : ℤ × ℤ} (hs : s ∉ F) (a : S08.RawMove)
    (w : List S08.RawMove) : Visits F s (a :: w) → Visits F (s + wordEndpoint [a]) w := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact absurd (by simpa [endpoint_nil] using hk) hs
  | succ k =>
    refine ⟨k, ?_⟩
    rwa [List.take_succ_cons, endpoint_cons, ← add_assoc] at hk

theorem visits_le (h : S08.E5_1) (F : Set (ℤ × ℤ)) (z : ℤ × ℤ) (N : ℕ) (B : ℝ≥0∞)
    (hB : ∀ s ∈ F, (∑' w : List S08.RawMove,
      if w.length < N ∧ s + wordEndpoint w = z then rawWordWeight w else 0) ≤ B) :
    ∀ n ≤ N, ∀ s, (∑' w : List S08.RawMove,
      if w.length < n ∧ s + wordEndpoint w = z ∧ Visits F s w then rawWordWeight w else 0) ≤ B := by
  intro n
  induction n with
  | zero => intro _ s; simp
  | succ n ih =>
    intro hn s
    by_cases hs : s ∈ F
    · refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) (hB s hs)
      by_cases hw : w.length < n + 1 ∧ s + wordEndpoint w = z ∧ Visits F s w
      · rw [ite_eq_left hw, ite_eq_left ⟨by omega, hw.2.1⟩]
      · rw [ite_eq_right hw]; exact zero_le
    · rw [tsum_list, ite_eq_right, zero_add]
      · calc _ ≤ ∑' a : S08.RawMove,
              ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) * B := by
              refine ENNReal.tsum_le_tsum fun a => ?_
              refine le_trans ?_ (mul_le_mul_right (ih (by omega) (s + wordEndpoint [a])) _)
              rw [← ENNReal.tsum_mul_left]
              refine ENNReal.tsum_le_tsum fun w => ?_
              by_cases hw : (a :: w).length < n + 1 ∧ s + wordEndpoint (a :: w) = z ∧
                  Visits F s (a :: w)
              · rw [ite_eq_left hw, ite_eq_left, weight_cons]
                refine ⟨by simpa using hw.1, ?_, visits_cons hs a w hw.2.2⟩
                rw [add_assoc, ← endpoint_cons]; exact hw.2.1
              · rw [ite_eq_right hw]; exact zero_le
          _ = B := by rw [ENNReal.tsum_mul_right, h.2.2.1, one_mul]
      · rintro ⟨-, -, k, hk⟩
        exact hs (by simpa [endpoint_nil] using hk)

/-- Words of length below N with end point z, by length. -/
theorem below_sum (h : S08.E5_1) (N : ℕ) (z : ℤ × ℤ) :
    (∑' w : List S08.RawMove, if w.length < N ∧ wordEndpoint w = z then rawWordWeight w else 0) =
      ∑ n ∈ Finset.range N, S12.endpointLaw n {z} := by
  simp_rw [← rawWords_endpoint_sum h]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun w => ?_
  by_cases hz : wordEndpoint w = z
  · simp only [hz, and_true]
    rw [Finset.sum_ite_eq]; simp
  · simp [hz]

end CriticalFK.P1507
