import CriticalFK.P1311Strand
import CriticalFK.P952Ring
import CriticalFK.P491RingPerimeters

/-! P1779: a closed strip of triangles carries exactly the flags of one loop; the two perimeters of this loop are the two letter
counts of the strip, up to the exchange of colors. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open S03 P84 P1311

variable {n : ℕ+} {M : ST1.Decorated n} {m : ℕ} {w : Fin m → Bool} {φ : Fin m → ST1.Flag n}

theorem next_surj (i : Fin m) : ∃ j, cyclicNext j = i := by
  refine ⟨cyclicPrev i, Fin.ext ?_⟩
  have := i.isLt
  simp only [cyclicNext, cyclicPrev]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < m by omega),
      Nat.sub_add_cancel h, Nat.mod_eq_of_lt i.isLt]

theorem strand_comp (h : Strand M m w φ) (i j : Fin m) : comp M (φ i) = comp M (φ j) := by
  have hs : ∀ i, comp M (φ (cyclicNext i)) = comp M (φ i) := fun i => by rw [h.step]; exact step_comp M (φ i)
  have key : ∀ k (hk : k < m), comp M (φ ⟨k, hk⟩) = comp M (φ ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← hs ⟨k, by omega⟩]
      congr 2; ext; simp only [cyclicNext]; rw [Nat.mod_eq_of_lt hk]
  exact (key i i.2).trans (key j j.2).symm

theorem strand_bit (h : Strand M m w φ) (i j : Fin m) : (φ i).2 = (φ j).2 := by
  have hs : ∀ i, (φ (cyclicNext i)).2 = (φ i).2 := fun i => by rw [h.step, turn_bit]
  have key : ∀ k (hk : k < m), (φ ⟨k, hk⟩).2 = (φ ⟨0, by omega⟩).2 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← hs ⟨k, by omega⟩]
      congr 2; ext; simp only [cyclicNext]; rw [Nat.mod_eq_of_lt hk]
  exact (key i i.2).trans (key j j.2).symm

theorem strand_all (h : Strand M m w φ) (i : Fin m) {t} (ht : comp M t = comp M (φ i)) :
    ∃ j, t = φ j ∨ t = seam M (φ j) := by
  refine P952.closed_loop M {t | ∃ j, t = φ j ∨ t = seam M (φ j)} ?_ ?_ (t := φ i) ⟨i, .inl rfl⟩
    ((P659.loopKey_iff M _ _).2 ht.symm)
  · have h1 : ∀ i, ST1.across M.1.val 1 (φ i) = seam M (φ (cyclicNext i)) := fun i => by
      rw [h.step, turn, P70.seam_involutive M]
    rintro t ⟨j, rfl | rfl⟩
    · exact ⟨_, .inr (h1 j)⟩
    · obtain ⟨k, rfl⟩ := next_surj j
      exact ⟨k, .inl (by rw [← h1, P70.across_involutive])⟩
  · rintro t ⟨j, rfl | rfl⟩
    · exact ⟨j, .inr rfl⟩
    · exact ⟨j, .inl (P70.seam_involutive M _)⟩

theorem strand_count {w : List Bool} {φ : Fin w.length → ST1.Flag n} (h : Strand M w.length (fun i => w[i]) φ) (k : Fin w.length)
    (Q : ST1.Flag n → Prop) (b : Bool) (hQ : ∀ i, Q (φ i) ↔ w[i] = b) (hs : ∀ t, Q (seam M t) ↔ Q t) :
    (Finset.univ.filter fun t => comp M t = comp M (φ k) ∧ Q t).card = w.count b * 2 := by
  rw [← P491.word_count_flags w b]
  symm
  refine Finset.card_bij (fun ib _ => if ib.2 then φ ib.1 else seam M (φ ib.1)) ?_ ?_ ?_
  · rintro ⟨i, c⟩ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases c
    · exact ⟨(P70.seam_component M _).trans (strand_comp h i k), (hs _).2 ((hQ i).2 hi)⟩
    · exact ⟨strand_comp h i k, (hQ i).2 hi⟩
  · rintro ⟨i, c⟩ - ⟨j, d⟩ - he
    have hb := strand_bit h i j
    have hc := congrArg Prod.snd he
    cases c <;> cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false, P70.seam_bit] at he hc
    · rw [h.inj ((P70.seam_involutive M).injective he)]
    · rw [hb] at hc; simp at hc
    · rw [hb] at hc; simp at hc
    · rw [h.inj he]
  · intro t ht
    obtain ⟨ht, hq⟩ := (Finset.mem_filter.1 ht).2
    obtain ⟨j, rfl | rfl⟩ := strand_all h k ht
    · exact ⟨(j, true), by simpa using (hQ j).1 hq, rfl⟩
    · exact ⟨(j, false), by simpa using (hQ j).1 ((hs _).1 hq), rfl⟩

/-- The perimeters of the loop of a strip. -/
theorem strand_perimeters {w : List Bool} {φ : Fin w.length → ST1.Flag n} (h : Strand M w.length (fun i => w[i]) φ)
    (k : Fin w.length) :
    (bluePerimeter M (comp M (φ k)) = w.count true ∧ redPerimeter M (comp M (φ k)) = w.count false) ∨
    (bluePerimeter M (comp M (φ k)) = w.count false ∧ redPerimeter M (comp M (φ k)) = w.count true) := by
  have hr : ∀ i, decide ((φ k).2 = decide ((φ i).1.1 ∉ M.2)) = w[i] := fun i => by
    rw [strand_bit h k i]; exact h.read i
  have hb : ∀ i, (φ i).1.1 ∈ M.2 ↔ w[i] = !(φ k).2 := fun i => by
    rw [← hr i]; cases (φ k).2 <;> by_cases h : (φ i).1.1 ∈ M.2 <;> simp [h]
  have h1 := strand_count h k (fun t => t.1.1 ∈ M.2) _ hb (fun t => by rw [P70.seam_edge])
  have h2 := strand_count h k (fun t => t.1.1 ∉ M.2) (φ k).2 (fun i => by
    rw [not_congr (hb i)]; cases (φ k).2 <;> cases w[i] <;> simp) (fun t => by rw [P70.seam_edge])
  have hb' : bluePerimeter M (comp M (φ k)) = w.count (!(φ k).2) := by
    have := congrArg (fun n : ℕ => n / 2) h1
    unfold bluePerimeter
    simpa [comp] using this
  have hr' : redPerimeter M (comp M (φ k)) = w.count (φ k).2 := by
    have := congrArg (fun n : ℕ => n / 2) h2
    unfold redPerimeter
    simpa [comp] using this
  rw [hb', hr']
  cases (φ k).2
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

end CriticalFK.P1779
