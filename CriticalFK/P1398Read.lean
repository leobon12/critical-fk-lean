import CriticalFK.P1398Scales
import CriticalFK.P577Plan
import CriticalFK.P580Words
import CriticalFK.P572

/-! The buffered actual record reads the letters of the main word around its base, and the
law of these letters is dominated by the raw word. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1398
open I01 S08 P574 P577

/-- The first `m` letters of the balanced sample. -/
def letters (m : ℕ) (z : FiniteBalancedSample) : ℕ → RawMove :=
  extend (Finset.range m) fun i => z.increment i

lemma letters_apply {m i : ℕ} (h : i < m) (z : FiniteBalancedSample) :
    letters m z i = z.increment i := by
  simp [letters, extend, h]

lemma block_letters (z : FiniteBalancedSample) {m lo n : ℕ} (hm : lo + n ≤ m)
    (h : lo + n ≤ z.word.length) (first : ℤ) :
    primitiveBlock ((balancedTrace z.code).block lo n first) =
      (first, (List.range n).map fun i => letters m z (lo+i)) := by
  refine Prod.ext rfl ?_
  have hl := P580.main_length z
  simp only [primitiveBlock, SegmentTrace.block, List.map_map]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  have hj : lo + i < (balancedTrace z.code).steps.length := by omega
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range,
    Function.comp_apply]
  rw [letters_apply (by omega)]
  have hw : z.word[lo+i]? = some ((balancedTrace z.code).steps[lo+i]).1 := by
    rw [← P574.main_word, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  simp only [FiniteBalancedSample.increment, hw, plainMove]

lemma path_letters (z : FiniteBalancedSample) {m u v : ℕ} (huv : u ≤ v) (hm : v ≤ m)
    (h : v ≤ z.word.length) (a : Fin 2) :
    (balancedTrace z.code).path v a - (balancedTrace z.code).path u a = inc (letters m z) u v a := by
  rw [P580.main_path z (by exact_mod_cast h), P580.main_path z (by exact_mod_cast huv.trans h)]
  simp only [FiniteBalancedSample.path, Int.toNat_natCast]
  rw [← Finset.sum_range_add_sum_Ico _ huv, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i hi => by
    rw [letters_apply ((Finset.mem_Ico.1 hi).2.trans_le hm)]; rfl

variable {d : ℕ}

/-- Coded words of the record, as a function of the two lists of letters. -/
def codeWords (e : PassageCase) (r : ℝ) (w : Words) : ℕ :=
  countableCode (((-(outerCut e r false : ℤ), w.1), ((innerCut e r : ℤ), w.2), e.tags) : MainWords)

theorem buffered_read {e : PassageCase} (he : e.regime.Valid) {r P : ℝ} {grid : ℕ} (a : Fin d)
    (x : HelperSample × (Fin d → ℤ)) {h1 h2 : Bool}
    (hb : S20.Buffered e.regime r P (buffersOf e r P grid (actualView e r a x)) h1 h2 false) :
    let t := (x.2 a).toNat
    let m := F14.segmentBudget x.1.main.1
    outerCut e r false ≤ t ∧ t + outerCut e r true ≤ m ∧
    stageCode 0 (passageRecord e r P (actualView e r a x)) = codeWords e r
      (wordsAt t (innerCut e r) (outerCut e r false) (outerCut e r true) (letters m x.1.main)) ∧
    (passageRecord e r P (actualView e r a x)).mainOffsets =
      offsetsAt t (innerCut e r) (letters m x.1.main) := by
  intro t m
  have hr : 0 < r := hb.1
  have hv := he.2.1
  rw [lt_min_iff] at hv
  have hob : (0:ℝ) < e.regime.outerBefore := by exact_mod_cast he.1.trans hv.1
  have hoa : (0:ℝ) < e.regime.outerAfter := by exact_mod_cast he.1.trans hv.2
  have hc := hb.2.2.2.2.2.2.2
  have hfit : (actualView e r a x).Fits e := by
    by_contra hn
    rw [buffersOf, ite_eq_left hn] at hc
    simp only [failedBuffers, Nat.cast_zero, Int.cast_zero, zero_add] at hc
    exact absurd hc.1 (not_lt.2 (by positivity))
  rw [buffersOf, ite_eq_right (not_not.2 hfit)] at hc
  obtain ⟨c1,c2⟩ := hc
  simp only [Nat.cast_zero, zero_add, add_zero, Int.cast_natCast] at c1 c2
  change (e.regime.outerBefore : ℝ) * r < (t : ℝ) at c1
  change (t : ℝ) + (e.regime.outerAfter : ℝ) * r < ((balancedTrace x.1.main.code).steps.length : ℝ) at c2
  have hB : outerCut e r false ≤ t := by
    have : (outerCut e r false : ℝ) ≤ e.regime.outerBefore * r := by
      simpa [outerCut] using Nat.floor_le (show 0 ≤ (e.regime.outerBefore : ℝ) * r by positivity)
    exact_mod_cast (this.trans_lt c1).le
  have hA : t + outerCut e r true ≤ (balancedTrace x.1.main.code).steps.length := by
    have : (outerCut e r true : ℝ) ≤ e.regime.outerAfter * r := by
      simpa [outerCut] using Nat.floor_le (show 0 ≤ (e.regime.outerAfter : ℝ) * r by positivity)
    have h3 : (t : ℝ) + outerCut e r true ≤ (balancedTrace x.1.main.code).steps.length := by linarith
    exact_mod_cast h3
  have hbud : (balancedTrace x.1.main.code).steps.length ≤ m := by
    have := P574.trace_budget x.1.main.code
    rwa [← show (balancedTrace x.1.main.code).perimeter = x.1.main.code.perimeter from rfl,
      P574.main_perimeter] at this
  have hlen := P580.main_length x.1.main
  have q1 := cut_le he hr false
  have q2 := cut_le he hr true
  refine ⟨hB, hA.trans hbud, ?_, ?_⟩
  · have w1 := block_letters x.1.main (m := m) (lo := t - outerCut e r false)
      (n := outerCut e r false - innerCut e r) (by omega) (by omega) (-(outerCut e r false : ℤ))
    have w2 := block_letters x.1.main (m := m) (lo := t + innerCut e r)
      (n := outerCut e r true - innerCut e r) (by omega) (by omega) (innerCut e r)
    change countableCode ((primitiveBlock _, primitiveBlock _, e.tags) : MainWords) = _
    unfold codeWords wordsAt
    refine congrArg countableCode (Prod.ext w1 (Prod.ext w2 rfl))
  · funext j b
    change (balancedTrace x.1.main.code).path ((t:ℤ) + if j = 0 then -(innerCut e r : ℤ) else innerCut e r) b -
      (balancedTrace x.1.main.code).path t b = _
    by_cases hj : j = 0
    · simp only [hj, ite_true, offsetsAt, pair]
      rw [← path_letters x.1.main (m := m) (Nat.sub_le t (innerCut e r)) (by omega) (by omega) b,
        show (t:ℤ) + -(innerCut e r : ℤ) = ((t - innerCut e r : ℕ) : ℤ) by omega]
      ring
    · simp only [hj, ite_false, offsetsAt, pair]
      rw [← path_letters x.1.main (m := m) (Nat.le_add_right t (innerCut e r)) (by omega) (by omega) b]
      push_cast; rfl

/-- An integral over the first letters of the balanced sample is at most a constant times the
integral over the raw letters. -/
theorem letters_domination : ∃ (C : ℝ) (p₀ : ℕ), 1 ≤ C ∧ ∀ p ≥ p₀, ∀ F : (ℕ → RawMove) → ℝ≥0∞,
    Reads (Finset.range (F14.segmentBudget p) : Finset ℕ) F →
    ∫⁻ z, F (letters (F14.segmentBudget p) z) ∂finiteBalancedLaw p ≤ ENNReal.ofReal C * ∫⁻ y, F y ∂raw := by
  obtain ⟨p₀,C,hC,h⟩ := P509.MainRawDomination_of
  refine ⟨max 1 C.toReal, p₀, le_max_left _ _, fun p hp F hF => ?_⟩
  set m := F14.segmentBudget p
  let G : (Fin m → RawMove) → ℝ≥0∞ := fun w =>
    F (extend (Finset.range m) fun i => w ⟨i.1, Finset.mem_range.1 i.2⟩)
  have h1 : ∫⁻ z, F (letters m z) ∂finiteBalancedLaw p =
      ∫⁻ w, G w ∂(finiteBalancedLaw p).map fun z => fun i : Fin m => z.increment i := by
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
  have hr : raw.map (fun (y : ℕ → RawMove) (i : Fin m) => y i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde m := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  have h2 : ∫⁻ w, G w ∂rawWordLaw S03.cStar S03.f S03.gTilde m = ∫⁻ y, F y ∂raw := by
    rw [← hr, lintegral_map (measurable_of_countable _) (by fun_prop)]
    exact lintegral_congr fun y => (hF.factor y).symm
  rw [h1, ← h2]
  refine (lintegral_mono' (h p hp) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_toReal hC.ne]
  exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; exact le_max_right _ _)

end CriticalFK.P1398
