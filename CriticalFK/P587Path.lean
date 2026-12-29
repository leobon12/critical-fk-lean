import CriticalFK.I01DefsActual11Events
import CriticalFK.P413Representatives
import CriticalFK.P404Excess
import CriticalFK.P405Graph
import CriticalFK.P400Singleton

/-! Reading the label path of a sample from its first `H` raw moves, and the comparison of a
near link with the row of its representative (pp.199--200). -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

/-- The first moves of the main word. -/
def prefixWord (z : FiniteBalancedSample) (H : ℕ) : Fin H → S08.RawMove := fun k => z.increment k

theorem wordHeight_eq (z : FiniteBalancedSample) (H : ℕ) (t : ℤ) (ht : t ≤ H) (a : Fin 2) :
    S22.wordHeight (prefixWord z H) t a = (z.path t a : ℝ) := by
  have hn : t.toNat ≤ H := by omega
  have key : S08.wordVector (prefixWord z H) t.toNat =
      ∑ i ∈ Finset.range t.toNat, S08.rawVector (z.increment i) := by
    unfold S08.wordVector prefixWord
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < t.toNat then S08.rawVector (z.increment i) else 0) H,
      ← Finset.sum_filter]
    congr 1
    ext i; simp; omega
  have hside : ∀ s : F14.Side, s = .left ∨ s = .right := by intro s; cases s <;> simp
  unfold S22.wordHeight FiniteBalancedSample.path
  rw [key]
  push_cast
  fin_cases a
  · simp only [Fin.zero_eta, ite_true, Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold S08.rawVector
    rcases hside (z.increment i).1 with h | h <;> simp [h]
  · simp only [Fin.mk_one, one_ne_zero, ite_false, Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold S08.rawVector
    rcases hside (z.increment i).1 with h | h <;> simp [h]

theorem labelPath_eq (z : FiniteBalancedSample) (H : ℕ) (t : ℤ) (ht : t ≤ H) (a : Fin 2) :
    (labelPath z t a : ℝ) = S22.wordHeight (prefixWord z H) t a +
      if a = 1 then (z.1 : ℝ) - 1 else 0 := by
  rw [wordHeight_eq z H t ht]
  unfold labelPath
  split_ifs <;> push_cast <;> ring

theorem endHeight_eq (z : FiniteBalancedSample) (H : ℕ) (t : ℤ) (ht : t ≤ H) (a : Fin 2) :
    endHeight ((z.1 : ℝ) - 1) (prefixWord z H) t a = (endpointHeight (labelPath z) t a : ℝ) := by
  have h := labelPath_eq z H t ht a
  unfold endHeight S22.wordEndpoint endpointHeight
  fin_cases a
  · simp at h ⊢; linarith
  · simp at h ⊢; linarith

theorem path_succ (z : FiniteBalancedSample) (k : ℤ) (hk : 0 ≤ k) (a : Fin 2) :
    labelPath z (k+1) a - labelPath z k a =
      if (z.increment k.toNat).1 = (if a = 0 then .left else .right)
      then (z.increment k.toNat).2 else 0 := by
  rw [labelPath_difference]
  unfold FiniteBalancedSample.path
  rw [show (k+1).toNat = k.toNat + 1 by omega, Finset.sum_range_succ]
  ring

theorem moveSize_eq (z : FiniteBalancedSample) (k : ℤ) (hk : 0 ≤ k) :
    moveSize (labelPath z) k = |((z.increment k.toNat).2 : ℝ)| := by
  have h0 := path_succ z k hk 0
  have h1 := path_succ z k hk 1
  have h0' : (labelPath z (k+1) 0 : ℝ) - labelPath z k 0 =
      ((if (z.increment k.toNat).1 = .left then (z.increment k.toNat).2 else 0 : ℤ) : ℝ) := by
    rw [← Int.cast_sub, h0]; simp
  have h1' : (labelPath z (k+1) 1 : ℝ) - labelPath z k 1 =
      ((if (z.increment k.toNat).1 = .right then (z.increment k.toNat).2 else 0 : ℤ) : ℝ) := by
    rw [← Int.cast_sub, h1]; simp
  unfold moveSize
  rw [h0', h1']
  rcases h : (z.increment k.toNat).1 <;> simp

/-- Either the representative is the first state or it follows a large move. -/
theorem representative_cases (X : ℤ → Fin 2 → ℤ) {a q : ℤ} (P : ℝ) :
    representative X a q P = a ∨ ∃ k, a ≤ k ∧ k < q ∧ P < moveSize X k ∧
      representative X a q P = k+1 := by
  unfold representative
  dsimp only
  split_ifs with h
  · right
    have hm := Finset.max'_mem _ h
    obtain ⟨k,hk,hke⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    exact ⟨k,hk.1.1,hk.1.2,hk.2,hke.symm⟩
  · exact Or.inl rfl

/-- Between the representative and the exact time the path moves by the erased range only. -/
theorem after_representative (X : ℤ → Fin 2 → ℤ) {a q b t : ℤ} (P : ℝ) (haq : a ≤ q)
    (hqb : q ≤ b) (c : Fin 2) (h1 : representative X a q P ≤ t) (h2 : t ≤ q) :
    |(X q c : ℝ) - X t c| ≤ erasedRange X a b P := by
  obtain ⟨g1,g2,g3⟩ := P413.representative_spec X P haq
  have h := P413.le_erasedRange X (b := b) P c ⟨haq,hqb⟩ ⟨g1.trans h1, h2.trans hqb⟩
  rw [P413.erasedPosition_sub X P c (g1.trans h1) h2 fun k hk hk' => g3 k (h1.trans hk) hk'] at h
  simpa using h

/-- The row and the two walls of the representative of a near link. -/
theorem near_row (X : ℤ → Fin 2 → ℤ) {t q a b : ℤ} (P w sep : ℝ) (u v : Fin 2)
    (haq : a ≤ q) (hqb : q ≤ b) (hP : 0 < P) (hw : 0 ≤ w)
    (hn : NearLink X t q u v sep w)
    (hside : (t < q → t ≤ representative X a q P)) :
    let p := representative X a q P
    let W := 2*(w + erasedRange X a b P)
    |(endpointHeight X t u : ℝ) - endpointHeight X p v| ≤ W ∧
    ∀ x : ℤ, min t p ≤ x → x ≤ max t p → (X t u : ℝ) - W ≤ X x u ∧ (X p v : ℝ) - W ≤ X x v := by
  intro p W
  obtain ⟨-,hh,hwall⟩ := hn
  obtain ⟨g1,g2,g3⟩ := P413.representative_spec X P haq
  have hG : 0 ≤ erasedRange X a b P := (abs_nonneg _).trans (P413.displacement X P haq hqb 0)
  have hcmp := P413.endpointHeight_comparison X P haq hqb t u v w hh
  refine ⟨hcmp.trans (by simp only [W]; linarith), fun x hx1 hx2 => ?_⟩
  have hdq := fun c => abs_le.1 (P413.displacement X P haq hqb c)
  -- the walls at every time between base and representative, up to the erased range
  have key : (endpointHeight X t u : ℝ) - (w + erasedRange X a b P) ≤ X x 0 ∧
      -(endpointHeight X t u : ℝ) - (w + erasedRange X a b P) ≤ X x 1 := by
    by_cases hxq : min t q ≤ x ∧ x ≤ max t q
    · have := hwall x hxq.1 hxq.2
      constructor <;> linarith [this.1,this.2]
    · have hpx : p ≤ x ∧ x ≤ q := by
        rcases lt_or_ge t q with h | h
        · have := hside h
          rw [min_eq_left this] at hx1; rw [max_eq_right this] at hx2
          rw [min_eq_left h.le, max_eq_right h.le] at hxq
          exact absurd ⟨hx1, hx2.trans g2⟩ hxq
        · rw [min_eq_right (g2.trans h)] at hx1; rw [max_eq_left (g2.trans h)] at hx2
          rw [min_eq_right h, max_eq_left h] at hxq
          exact ⟨hx1, by by_contra hc; exact hxq ⟨by omega, hx2⟩⟩
      have h0 := abs_le.1 (after_representative X P haq hqb 0 hpx.1 hpx.2)
      have h1 := abs_le.1 (after_representative X P haq hqb 1 hpx.1 hpx.2)
      have hq := hwall q (min_le_right _ _) (le_max_right _ _)
      constructor <;> linarith [hq.1,hq.2,h0.1,h0.2,h1.1,h1.2]
  have hc := abs_le.1 hcmp
  change (X t u : ℝ) - W ≤ X x u ∧ (X p v : ℝ) - W ≤ X x v
  have hW : W = 2*(w + erasedRange X a b P) := rfl
  have eu : ∀ (s : ℤ) (c : Fin 2), (c = 0 ∧ (endpointHeight X s c : ℝ) = X s c) ∨
      (c = 1 ∧ (endpointHeight X s c : ℝ) = -X s c) := by
    intro s c; fin_cases c <;> simp [endpointHeight]
  constructor
  · rcases eu t u with ⟨h,e⟩ | ⟨h,e⟩ <;> rw [e] at key <;> subst h <;> linarith [key.1,key.2]
  · change -(w + erasedRange X a b P) ≤ (endpointHeight X t u : ℝ) - endpointHeight X p v ∧
      (endpointHeight X t u : ℝ) - endpointHeight X p v ≤ _ at hc
    rcases eu p v with ⟨h,e⟩ | ⟨h,e⟩ <;> rw [e] at hc <;> subst h <;>
      linarith [key.1,key.2,hc.1,hc.2]

end CriticalFK.P587
