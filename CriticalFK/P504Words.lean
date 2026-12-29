import CriticalFK.P504Ring
import CriticalFK.P487Join

/-! The word of a face step satisfies the ring assumptions, also at perimeter one. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P504
open S03 I01 P487

theorem count_split (w : List Bool) :
    (w.filter (fun b => b == true)).length + (w.filter (fun b => b == false)).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp at ih ⊢ <;> omega

theorem run_word (side : F14.Side) {runs : List ℕ} {l q p : ℕ} (h : 0 < runs.length)
    (hl : runs.sum = l) (hq : q + 2 = p + runs.length) (hp : 0 < p) :
    Word l q (runWord side runs) where
  pos := by rw [run_length]; omega
  first := by
    have h1 : 0 < (ord side runs).length := by rw [ord_length]; exact h
    have : ∀ l : List ℕ, 0 < l.length → (word l)[0]? = some true := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => simp [word]
    exact (List.getElem?_eq_some_iff.1 (this _ h1)).2
  inner := by
    have h1 := count_split (runWord side runs)
    have h2 := run_ct side runs
    have h3 := run_length side runs
    unfold ct at h2
    unfold cf
    rw [List.take_length] at h2 ⊢
    omega
  outer := by rw [run_ct]; omega

end CriticalFK.P504
