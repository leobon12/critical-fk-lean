import CriticalFK.P580Ring
import CriticalFK.P386Domination
import CriticalFK.F14ClockBand
import CriticalFK.F14LowerClock

/-! P1434: in a raw stopped word, no long block of steps is without a letter of a set of mass
`≥ 1 - r`. This is the strong Markov property, by induction on the horizon. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1434
open F14 S19

/-- The block of `m` steps after `j` steps is inside the word and has no letter of `B`. -/
def Dry (B : Set Step) (j m : ℕ) (w : Word) : Prop :=
  j + m ≤ w.length ∧ ∀ a ∈ (w.drop j).take m, a ∉ B

theorem dry_cons {B : Set Step} {j m : ℕ} {a : Step} {w : Word} :
    Dry B (j+1) m (a :: w) ↔ Dry B j m w := by
  simp only [Dry, List.length_cons, List.drop_succ_cons]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem dry_zero_cons {B : Set Step} {m : ℕ} {a : Step} {w : Word} :
    Dry B 0 (m+1) (a :: w) ↔ a ∉ B ∧ Dry B 0 m w := by
  simp only [Dry, List.length_cons, List.drop_zero, List.take_succ_cons, List.mem_cons,
    forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨by omega, h2, h3⟩

theorem dry_nil {B : Set Step} {j m : ℕ} (h : 0 < j + m) : ¬ Dry B j m [] := fun h1 => by
  have := h1.1; simp at this; omega

/-- Mass of the stopped words with one dry block. -/
theorem dry_mass (p : ℕ) (B : Set Step) {r : ℝ≥0∞}
    (hr : ∑' x : Step, (if x ∉ B then rawAtom x else 0) ≤ r) : ∀ (t s j m : ℕ),
    ∑' w : Word, (if IsSegmentFrom p t s w ∧ Dry B j m w then (w.map rawAtom).prod else 0) ≤ r ^ m := by
  intro t
  induction t with
  | zero =>
    intro s j m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]
      refine le_trans ?_ (P580.stopped_bad p ∅ (β := 0) (by simp) 0 s).1
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases h : IsSegmentFrom p 0 s w ∧ Dry B j 0 w
      · rw [ite_eq_left h, ite_eq_left h.1]
      · rw [ite_eq_right h]; exact zero_le
    · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun w => ite_eq_right ?_) zero_le
      rintro ⟨h1, h2⟩
      simp only [IsSegmentFrom] at h1
      subst h1
      exact dry_nil (by omega) h2
  | succ t ih =>
    intro s j m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]
      refine le_trans ?_ (P580.stopped_bad p ∅ (β := 0) (by simp) (t+1) s).1
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases h : IsSegmentFrom p (t+1) s w ∧ Dry B j 0 w
      · rw [ite_eq_left h, ite_eq_left h.1]
      · rw [ite_eq_right h]; exact zero_le
    rw [P509.word_split, ite_eq_right (fun h => dry_nil (by omega) h.2), zero_add]
    rcases j with _ | j
    · obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
      calc _ ≤ ∑' a : Step, (if a ∉ B then rawAtom a else 0) * r ^ m := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            refine le_trans ?_ (mul_le_mul_right (ih (a.next s) 0 m) _)
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases h : IsSegmentFrom p (t+1) s (a :: w) ∧ Dry B 0 (m+1) (a :: w)
            · have h2 := dry_zero_cons.1 h.2
              rw [ite_eq_left h, ite_eq_left h2.1, ite_eq_left ⟨h.1.2.2, h2.2⟩, List.map_cons,
                List.prod_cons]
            · rw [ite_eq_right h]; exact zero_le
        _ ≤ r * r ^ m := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left hr _
        _ = _ := (pow_succ' r m).symm
    · calc _ ≤ ∑' a : Step, rawAtom a * r ^ m := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            refine le_trans ?_ (mul_le_mul_right (ih (a.next s) j m) _)
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases h : IsSegmentFrom p (t+1) s (a :: w) ∧ Dry B (j+1) m (a :: w)
            · rw [ite_eq_left h, ite_eq_left ⟨h.1.2.2, dry_cons.1 h.2⟩, List.map_cons, List.prod_cons]
            · rw [ite_eq_right h]; exact zero_le
        _ ≤ 1 * r ^ m := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left P580.raw_total _
        _ = _ := one_mul _

/-- Union over the blocks of a grid. -/
theorem grid_mass (p : ℕ) (B : Set Step) {r : ℝ≥0∞}
    (hr : ∑' x : Step, (if x ∉ B then rawAtom x else 0) ≤ r) (t s m k : ℕ) :
    ∑' w : Word, (if IsSegmentFrom p t s w ∧ ∃ i < k, Dry B (i*m) m w then (w.map rawAtom).prod else 0) ≤
      k * r ^ m := by
  calc _ ≤ ∑' w : Word, ∑ i ∈ Finset.range k,
        (if IsSegmentFrom p t s w ∧ Dry B (i*m) m w then (w.map rawAtom).prod else 0) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        split_ifs with h
        · obtain ⟨hs, i, hi, hd⟩ := h
          refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
            if IsSegmentFrom p t s w ∧ Dry B (i*m) m w then (w.map rawAtom).prod else 0)
            (fun _ _ => zero_le) (Finset.mem_range.2 hi))
          simp only [hs, hd, and_self, ite_true, le_refl]
        · exact zero_le
    _ = ∑ i ∈ Finset.range k, ∑' w : Word,
        (if IsSegmentFrom p t s w ∧ Dry B (i*m) m w then (w.map rawAtom).prod else 0) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => dry_mass p B hr t s (i*m) m).trans_eq ?_
        rw [Finset.card_range, nsmul_eq_mul]

/-- Two letters of `B` at distinct places among the steps `i ≤ · < i+l`. -/
def TwoIn (B : Set Step) (i l : ℕ) (w : Word) : Prop :=
  ∃ u v, i ≤ u ∧ u < v ∧ v < i + l ∧ (∃ a ∈ B, w[u]? = some a) ∧ ∃ a ∈ B, w[v]? = some a

theorem not_dry {B : Set Step} {j m : ℕ} {w : Word} (hl : j + m ≤ w.length) (h : ¬ Dry B j m w) :
    ∃ u, j ≤ u ∧ u < j + m ∧ ∃ a ∈ B, w[u]? = some a := by
  have h1 : ∃ a ∈ (w.drop j).take m, a ∈ B := by
    by_contra hc
    push Not at hc
    exact h ⟨hl, hc⟩
  obtain ⟨a, ha, haB⟩ := h1
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 ha
  rw [List.getElem?_take] at hu
  split_ifs at hu with hum
  rw [List.getElem?_drop] at hu
  exact ⟨j+u, by omega, by omega, a, haB, hu⟩

/-- A window of `3m` steps contains two blocks of the grid. -/
theorem two_of_grid {B : Set Step} {m k : ℕ} (hm : 0 < m) {w : Word} (hk : w.length ≤ k * m)
    (h : ¬ ∃ i < k, Dry B (i*m) m w) {i : ℕ} (hi : i + 3*m ≤ w.length) : TwoIn B i (3*m) w := by
  push Not at h
  set q := i / m + 1 with hq
  have h1 := Nat.div_add_mod i m
  have h2 := Nat.mod_lt i hm
  have e1 : q * m = m * (i/m) + m := by rw [hq]; ring
  have e2 : (q+1) * m = q * m + m := by ring
  have h3 : q * m + 2*m ≤ w.length := by omega
  have h4 : q + 1 < k := by
    by_contra hc
    have : k * m ≤ (q+1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨u, hu1, hu2, hu3⟩ := not_dry (by omega) (h q (by omega))
  obtain ⟨v, hv1, hv2, hv3⟩ := not_dry (by omega) (h (q+1) h4)
  exact ⟨u, v, by omega, by omega, by omega, hu3, hv3⟩

end CriticalFK.P1434
