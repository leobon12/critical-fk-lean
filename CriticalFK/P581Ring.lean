import CriticalFK.P394
import CriticalFK.P509Laws
import CriticalFK.P574Typical

/-! P581: long blocks of runs in the ring steps of the main word are not short (p. 184). The bound is
for the marked raw word, and passes to the balanced word by the uniform domination. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P581
open I01 F14 S08 S19 P161

/-- A block of at least `l` consecutive runs whose sum is less than half its length. -/
def ShortRuns (l : ℕ) (r : List ℕ) : Prop := ∃ a b : ℕ, a + l ≤ b ∧ b ≤ r.length ∧
  2 * (r.take b).sum < 2 * (r.take a).sum + (b - a)

def ShortStep (l : ℕ) : Step → Prop
  | .bridge _ _ => False
  | .face _ runs => ShortRuns l runs

/-- Total marked raw mass of a set of steps. -/
def stepMass (B : Step → Prop) : ℝ≥0∞ := ∑' a, if B a then rawAtom a else 0

theorem raw_total : ∑' a, rawAtom a = 1 := by
  have h1 : ∀ a : Step, rawAtom a = ∑' b : RawMove, if forgetStep a = b then rawAtom a else 0 :=
    fun a => (tsum_ite_eq' (forgetStep a) (fun _ => rawAtom a)).symm
  calc ∑' a, rawAtom a = ∑' a : Step, ∑' b : RawMove, if forgetStep a = b then rawAtom a else 0 :=
        tsum_congr h1
    _ = ∑' b : RawMove, P509.mv b := by
        rw [ENNReal.tsum_comm]; exact tsum_congr P509.marks_sum
    _ = 1 := by
        have h := measure_univ (μ := rawMoveLaw S03.cStar S03.f S03.gTilde)
        rw [rawMoveLaw, Measure.sum_apply _ .univ] at h
        simpa [P509.mv] using h

theorem segment_mass (p : ℕ) : ∀ n s, ∑' w : Word,
    (if IsSegmentFrom p n s w then (w.map rawAtom).prod else 0) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [tsum_eq_single []]
    · simp [IsSegmentFrom]
    · intro w hw; simp [IsSegmentFrom, hw]
  | succ n ih =>
    intro s
    rw [P509.word_split]
    by_cases hb : InBand p s
    · have h0 : ¬ IsSegmentFrom p (n+1) s [] := by simp [IsSegmentFrom, hb]
      rw [ite_eq_right h0, zero_add, ← raw_total]
      refine ENNReal.tsum_le_tsum fun a => ?_
      refine le_trans ?_ ((mul_le_mul_right (ih (a.next s)) (rawAtom a)).trans_eq (mul_one _))
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases hw : IsSegmentFrom p n (a.next s) w
      · rw [ite_eq_left hw]; split_ifs <;> simp
      · rw [ite_eq_right (fun h => hw h.2.2)]; exact zero_le
    · have h1 : ∀ (a : Step) (w : Word), ¬ IsSegmentFrom p (n+1) s (a :: w) := fun a w h => hb h.1
      simp only [h1, ite_false, tsum_zero, add_zero]
      split_ifs <;> simp

/-- Union bound over the steps of the stopped word. -/
theorem segment_union (B : Step → Prop) (p : ℕ) : ∀ n s, ∑' w : Word,
    (if IsSegmentFrom p n s w ∧ ∃ a ∈ w, B a then (w.map rawAtom).prod else 0) ≤ n * stepMass B := by
  intro n
  induction n with
  | zero =>
    intro s
    refine (ENNReal.tsum_eq_zero.2 fun w => ?_).le.trans zero_le
    rw [ite_eq_right]
    rintro ⟨h,a,ha,-⟩
    rw [show w = [] from h] at ha; simp at ha
  | succ n ih =>
    intro s
    rw [P509.word_split]
    simp only [List.not_mem_nil, false_and, exists_false, and_false, ite_false, zero_add]
    have key : ∀ a : Step, ∑' w : Word, (if IsSegmentFrom p (n+1) s (a :: w) ∧ ∃ b ∈ a :: w, B b
        then ((a :: w).map rawAtom).prod else 0) ≤
        (if B a then rawAtom a else 0) + rawAtom a * (n * stepMass B) := by
      intro a
      calc _ ≤ ∑' w : Word, ((if B a then rawAtom a else 0) *
              (if IsSegmentFrom p n (a.next s) w then (w.map rawAtom).prod else 0) +
            rawAtom a * (if IsSegmentFrom p n (a.next s) w ∧ ∃ b ∈ w, B b
              then (w.map rawAtom).prod else 0)) := by
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases hw : IsSegmentFrom p n (a.next s) w
            swap
            · rw [ite_eq_right (fun h => hw h.1.2.2)]; exact zero_le
            by_cases hc : IsSegmentFrom p (n+1) s (a :: w) ∧ ∃ b ∈ a :: w, B b
            swap
            · rw [ite_eq_right hc]; exact zero_le
            rw [ite_eq_left hc, List.map_cons, List.prod_cons, ite_eq_left hw]
            by_cases hB : B a
            · rw [ite_eq_left hB]; exact le_self_add
            · obtain ⟨-,b,hb,hBb⟩ := hc
              rcases List.mem_cons.1 hb with rfl | hb
              · exact absurd hBb hB
              · rw [ite_eq_left (show IsSegmentFrom p n (a.next s) w ∧ ∃ b ∈ w, B b from ⟨hw,b,hb,hBb⟩)]
                exact le_add_self
        _ ≤ _ := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            gcongr
            · exact (mul_le_mul_right (segment_mass p n _) _).trans_eq (mul_one _)
            · exact ih _
    refine (ENNReal.tsum_le_tsum key).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, raw_total, one_mul]
    push_cast
    rw [add_mul, one_mul, add_comm]
    rfl

/-- The mass of balanced words with a step of a bad type. -/
theorem word_union : ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ B : Step → Prop,
    finiteBalancedLaw p {z | ∃ a ∈ z.word, B a} ≤
      ENNReal.ofReal C * (segmentBudget p * stepMass B) := by
  obtain ⟨C,hC,p₀,h⟩ := P386.StoppedDomination_of
  refine ⟨C, hC, p₀, fun p hp B => ?_⟩
  have e1 : finiteBalancedLaw p {z | ∃ a ∈ z.word, B a} =
      diskLaw p {x | ∃ a ∈ (balancedSegment (diskCode x.1 x.2)).word, B a} := by
    rw [P509.law_eq, Measure.map_apply (P509.read_measurable p) .of_discrete]
    have : P509.readSample p ⁻¹' {z | ∃ a ∈ z.word, B a} =
        {x | ∃ a ∈ (balancedSegment (diskCode x.1 x.2)).word, B a} ×ˢ univ := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
      rw [P509.read_word]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  have e2 : {x : S03.Disk p × (ℕ → Bool) | ∃ a ∈ (balancedSegment (diskCode x.1 x.2)).word, B a} ⊆
      ⋃ w : {w : Word // ∃ a ∈ w, B a}, {x | (balancedSegment (diskCode x.1 x.2)).word = w.1} :=
    fun x hx => mem_iUnion.2 ⟨⟨_,hx⟩,rfl⟩
  rw [e1]
  refine (measure_mono e2).trans ((measure_iUnion_le _).trans ?_)
  calc ∑' w : {w : Word // ∃ a ∈ w, B a},
        diskLaw p {x | (balancedSegment (diskCode x.1 x.2)).word = w.1}
      ≤ ∑' w : {w : Word // ∃ a ∈ w, B a}, ENNReal.ofReal C * rawStoppedAtom p w.1 :=
        ENNReal.tsum_le_tsum fun w => (P509.word_event p w.1).trans_le (h p hp w.1)
    _ = ∑' w : Word, {w : Word | ∃ a ∈ w, B a}.indicator (fun w => ENNReal.ofReal C * rawStoppedAtom p w) w :=
        tsum_subtype {w : Word | ∃ a ∈ w, B a} (fun w => ENNReal.ofReal C * rawStoppedAtom p w)
    _ ≤ ∑' w : Word, ENNReal.ofReal C * (if IsSegmentFrom p (segmentBudget p) p w ∧ ∃ a ∈ w, B a
          then (w.map rawAtom).prod else 0) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases hw : ∃ a ∈ w, B a
        · rw [indicator_of_mem (show w ∈ {w : Word | ∃ a ∈ w, B a} from hw)]
          refine mul_le_mul_right ?_ _
          unfold rawStoppedAtom
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨h1.2.2,hw⟩ h2
          all_goals exact zero_le
        · rw [indicator_of_notMem (show w ∉ {w : Word | ∃ a ∈ w, B a} from hw)]; exact zero_le
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (segment_union B p _ _) _

end CriticalFK.P581
