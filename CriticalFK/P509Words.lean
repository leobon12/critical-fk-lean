import CriticalFK.P161PeelLaw
import CriticalFK.P73Proofs
import CriticalFK.S19DefsAnalysis

/-! P509: a stopped marked word, continued by independent raw moves, has at most the
mass of the raw word (p. 181). Purely about sums over words. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P509
open F14 S08 S19

/-- The atom of one raw move. -/
def mv (a : RawMove) : ℝ≥0∞ := ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a)

instance rawMove_prob : IsProbabilityMeasure (rawMoveLaw S03.cStar S03.f S03.gTilde) :=
  P161.rawMove_probability P73.E3_3_of

instance rawWord_prob (n : ℕ) :
    IsProbabilityMeasure (rawWordLaw S03.cStar S03.f S03.gTilde n) := by
  unfold rawWordLaw; infer_instance

/-- Summing the marks out of one step. -/
theorem marks_sum (a : RawMove) : (∑' s : Step, if forgetStep s = a then rawAtom s else 0) = mv a := by
  let b : SideLengths := ⟨a.2.natAbs + 10, a.2.natAbs + 10⟩
  let Φ : SideLengths → ℝ≥0∞ := fun c => (ENNReal.ofReal (S03.f c.perimeter / S03.f b.perimeter))⁻¹
  have hget : ∀ s, b.get s = a.2.natAbs + 10 := by intro s; cases s <;> rfl
  have hc : ∀ s c, lengthStep b s = some c → P161.cont b Φ s = 1 := by
    intro s c h
    simp only [P161.cont, h, Φ]
    refine ENNReal.mul_inv_cancel ?_ ENNReal.ofReal_ne_top
    exact (ENNReal.ofReal_pos.2 (div_pos (P161.f_pos P73.E3_3_of _)
      (P161.f_pos P73.E3_3_of _))).ne'
  have h1 : ∀ s, forgetStep s = a → P161.stepTerm b Φ s = rawAtom s := by
    intro s hs
    have h2 : s.increment = a.2 := congrArg Prod.snd hs
    cases s with
    | bridge side j =>
      simp only [Step.increment] at h2
      have : lengthStep b (.bridge side j) = some (b.set side (b.get side - j - 2)) := by
        simp only [lengthStep]
        rw [ite_eq_left]
        rw [hget]; omega
      rw [P161.stepTerm, hc _ _ this, mul_one]
    | face side runs =>
      simp only [Step.increment] at h2
      by_cases h0 : 0 < runs.length
      · have : lengthStep b (.face side runs) =
            some (b.set side (b.get side + runs.length - 2)) := by
          simp only [lengthStep]
          rw [ite_eq_left]
          rw [hget]; omega
        rw [P161.stepTerm, hc _ _ this, mul_one]
      · simp [P161.stepTerm, rawAtom, markedWeight, h0]
  have h3 : P161.cont b Φ (moveStep a) = 1 := by
    unfold moveStep
    split_ifs with h
    · refine hc _ (b.set a.1 (b.get a.1 - (-a.2 - 2).toNat - 2)) ?_
      simp only [lengthStep]
      rw [ite_eq_left]
      rw [hget]; omega
    · refine hc _ (b.set a.1 (b.get a.1 + (List.replicate (a.2 + 2).toNat 0).length - 2)) ?_
      simp only [lengthStep]
      rw [ite_eq_left]
      rw [hget, List.length_replicate]; omega
  have h := P161.step_sum P73.E3_3_of b Φ a
  rw [h3, mul_one] at h
  rw [mv, ← h]
  refine tsum_congr fun s => ?_
  split_ifs with hs
  · exact (h1 s hs).symm
  · rfl

/-- Mass which the independent tail gives to the rest of `v` after the word `w`. -/
def tailMass (w : Word) (v : List RawMove) : ℝ≥0∞ :=
  if w.map forgetStep <+: v then ((v.drop w.length).map mv).prod else 0

theorem tail_nil (v : List RawMove) : tailMass [] v = (v.map mv).prod := by simp [tailMass]

theorem tail_cons (s : Step) (w : Word) (a : RawMove) (v : List RawMove) :
    tailMass (s :: w) (a :: v) = if forgetStep s = a then tailMass w v else 0 := by
  unfold tailMass
  simp only [List.map_cons, List.cons_prefix_cons, List.length_cons, List.drop_succ_cons]
  by_cases h : forgetStep s = a <;> simp [h]

theorem word_split (F : Word → ℝ≥0∞) : ∑' w, F w = F [] + ∑' a : Step, ∑' w : Word, F (a :: w) := by
  let e : Unit ⊕ (Step × Word) ≃ Word :=
    { toFun := fun x => match x with | .inl _ => [] | .inr p => p.1 :: p.2
      invFun := fun s => match s with | [] => .inl () | a :: r => .inr (a, r)
      left_inv := by rintro (_ | ⟨a, r⟩) <;> rfl
      right_inv := by rintro (_ | ⟨a, r⟩) <;> rfl }
  rw [← e.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod']
  congr 1
  exact tsum_fintype _ |>.trans (by simp [e])

/-- Strong Markov inequality for the stopped raw word, atom by atom. -/
theorem stopped_tail_le (p : ℕ) : ∀ (v : List RawMove) (s : ℕ),
    (∑' w : Word, (if IsSegmentFrom p v.length s w then (w.map rawAtom).prod else 0) *
      tailMass w v) ≤ (v.map mv).prod := by
  intro v
  induction v with
  | nil =>
    intro s
    rw [tsum_eq_single []]
    · simp [IsSegmentFrom, tailMass]
    · intro w hw; simp [IsSegmentFrom, hw]
  | cons a v ih =>
    intro s
    rw [word_split]
    by_cases hb : InBand p s
    · have h0 : ¬ IsSegmentFrom p (a :: v).length s [] := by
        simp [IsSegmentFrom, hb]
      rw [ite_eq_right h0, zero_mul, zero_add, List.map_cons, List.prod_cons, ← marks_sum,
        ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases hba : forgetStep b = a
      swap
      · simp [tail_cons, hba]
      rw [ite_eq_left hba]
      refine le_trans ?_ (mul_le_mul_right (ih (b.next s)) (rawAtom b))
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ?_
      rw [tail_cons, ite_eq_left hba]
      by_cases hw : IsSegmentFrom p v.length (b.next s) w
      · rw [ite_eq_left hw, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        split_ifs
        · simp
        · exact zero_le
      · rw [ite_eq_right (fun h => hw h.2.2)]; simp
    · have h1 : ∀ (b : Step) (w : Word), ¬ IsSegmentFrom p (a :: v).length s (b :: w) :=
        fun b w h => hb h.1
      simp only [h1, ite_false, zero_mul, tsum_zero, add_zero, tail_nil]
      split_ifs <;> simp

theorem segment_length (p : ℕ) : ∀ (n s : ℕ) (w : Word), IsSegmentFrom p n s w → w.length ≤ n
  | 0, _, w, h => by simp [show w = [] from h]
  | n + 1, s, [], _ => by simp
  | n + 1, s, a :: w, h => by simpa using segment_length p n _ w h.2.2

theorem prod_options (l : List RawMove) : ∀ n, l.length ≤ n →
    (∏ j ∈ Finset.range n, (match l[j]? with | some a => mv a | none => 1)) = (l.map mv).prod := by
  induction l with
  | nil => intro n _; simp
  | cons a l ih =>
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by
      rintro rfl; simp at hn)
    rw [Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    congr 1
    simpa using ih m (by simpa using hn)

/-- The independent word agrees with a given list from place `k` on. -/
theorem tail_event (n k : ℕ) (l : List RawMove) (hl : l.length ≤ n) :
    rawWordLaw S03.cStar S03.f S03.gTilde n
      {u | ∀ j : Fin n, ∀ a, l[k + j.val]? = some a → u j = a} = ((l.drop k).map mv).prod := by
  have hs : {u : Fin n → RawMove | ∀ j : Fin n, ∀ a, l[k + j.val]? = some a → u j = a} =
      Set.pi univ fun j : Fin n => {x | ∀ a, l[k + j.val]? = some a → x = a} := by
    ext u; simp
  rw [hs, rawWordLaw, Measure.pi_pi, ← prod_options (l.drop k) n (by simp; omega),
    Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [List.getElem?_drop]
  cases h : l[k + j.val]? with
  | none => simp
  | some a =>
    have : {x : RawMove | ∀ b, some a = some b → x = b} = {a} := by
      ext x; simp
    rw [this, P161.rawMove_singleton]; rfl

end CriticalFK.P509
