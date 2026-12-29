import CriticalFK.P1302Plan

/-! P1596: a ring word is fixed by its runs and by the number of red bases before the first blue one. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1596
open S03

/-- Number of blue bases up to the place i. -/
def blues {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) : ℕ := ((List.ofFn w.1).take (i.val+1)).count true

/-- The runs of a word, as in `P1302.centralRuns`. -/
def wordRuns {k l : ℕ} (w : RingWord k l) : List ℕ :=
  (List.range k).map fun j => ((List.finRange (k+l)).filter fun i => blues w i - 1 = j).length - 1

/-- Red bases before the first blue one. -/
def wordHead {k l : ℕ} (w : RingWord k l) : ℕ := (Finset.univ.filter fun i => blues w i = 0).card

theorem finRange_filter {n : ℕ} (p : Fin n → Prop) {d d' : DecidablePred p} :
    ((List.finRange n).filter fun i => @decide (p i) (d i)).length = (@Finset.filter _ p d' Finset.univ).card := by
  obtain rfl := Subsingleton.elim d d'
  rw [Fin.univ_def]
  simp only [Finset.card, Finset.filter_val, Multiset.filter_coe, Multiset.coe_card]

/-- Two monotone functions with fibres of equal size are equal. -/
theorem mono_unique {n : ℕ} {f g : Fin n → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ j, (Finset.univ.filter fun i => f i = j).card = (Finset.univ.filter fun i => g i = j).card) : f = g := by
  have low : ∀ {f : Fin n → ℕ}, Monotone f → ∀ i j, f i ≤ j ↔ i.val < (Finset.univ.filter fun i => f i ≤ j).card := by
    intro f hf i j
    constructor
    · intro hi
      have : Finset.Iic i ⊆ Finset.univ.filter fun i => f i ≤ j := fun a ha =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf (Finset.mem_Iic.1 ha)).trans hi⟩
      have := Finset.card_le_card this
      rw [Fin.card_Iic] at this; omega
    · intro hi
      by_contra hn
      have : (Finset.univ.filter fun i => f i ≤ j) ⊆ Finset.Iio i := fun a ha => by
        rw [Finset.mem_Iio]
        by_contra hc
        exact hn ((hf (not_lt.1 hc)).trans (Finset.mem_filter.1 ha).2)
      have := Finset.card_le_card this
      rw [Fin.card_Iio] at this; omega
  have sum : ∀ (f : Fin n → ℕ) j, (Finset.univ.filter fun i => f i ≤ j).card =
      ∑ a ∈ Finset.range (j+1), (Finset.univ.filter fun i => f i = a).card := by
    intro f j
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.range (j+1))
      (fun a ha => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ha).2)))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.filter_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    have := Finset.mem_range.1 ha; omega
  funext i
  refine le_antisymm ?_ ?_
  · rw [low hf, sum, Finset.sum_congr rfl fun a _ => h a, ← sum, ← low hg]
  · rw [low hg, sum, Finset.sum_congr rfl fun a _ => (h a).symm, ← sum, ← low hf]

/-- Number of blue bases before the place n. -/
def cnt {k l : ℕ} (w : RingWord k l) (n : ℕ) : ℕ := ((List.ofFn w.1).take n).count true

section
variable {k l : ℕ} (w : RingWord k l)

theorem cnt_zero : cnt w 0 = 0 := by simp [cnt]

theorem cnt_succ (i : Fin (k+l)) : cnt w (i.val+1) = cnt w i.val + if w.1 i = true then 1 else 0 := by
  unfold cnt
  rw [List.take_add_one, List.count_append, List.getElem?_ofFn]
  simp only [i.isLt, dite_true]
  cases w.1 i <;> simp

theorem cnt_all : cnt w (k+l) = k := by
  unfold cnt
  rw [List.take_of_length_le (by simp), List.ofFn_eq_map, List.count, List.countP_map, List.countP_eq_length_filter]
  refine Eq.trans ?_ w.2
  refine Eq.trans ?_ (finRange_filter (d := fun _ => inferInstance) fun i => w.1 i = true)
  congr 1

theorem cnt_mono : Monotone (cnt w) := fun _ _ h => by
  unfold cnt
  exact ((List.take_sublist_take_left h).count_le true)

theorem blues_mono : Monotone (blues w) := fun _ _ h => cnt_mono w (Nat.succ_le_succ h)

theorem blues_le (i : Fin (k+l)) : blues w i ≤ k := (cnt_mono w i.isLt).trans (cnt_all w).le

/-- Every number of blue bases occurs. -/
theorem blues_onto {j : ℕ} (hj : j < k) : ∃ i, blues w i = j + 1 := by
  have h : ∃ n, j + 1 ≤ cnt w n := ⟨k+l, by rw [cnt_all]; omega⟩
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≤ k + l := Nat.find_min' h (by rw [cnt_all]; omega)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0, cnt_zero] at h1; omega
  have h3 := Nat.find_min h (m := n) (by omega)
  rw [hn] at h1 h2
  refine ⟨⟨n, by omega⟩, le_antisymm ?_ h1⟩
  have := cnt_succ w ⟨n, by omega⟩
  change cnt w (n+1) = cnt w n + _ at this
  change cnt w (n+1) ≤ j + 1
  split_ifs at this <;> omega

/-- Size of a fibre of the numbering of the outer bases. -/
def fib (j : ℕ) : ℕ := (Finset.univ.filter fun i => blues w i - 1 = j).card

theorem fib_pos {j : ℕ} (hj : j < k) : 0 < fib w j := by
  obtain ⟨i, hi⟩ := blues_onto w hj
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩

theorem fib_large (hk : 0 < k) {j : ℕ} (hj : k ≤ j) : fib w j = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_)
  have := blues_le w i; omega

theorem runs_eq : wordRuns w = (List.range k).map fun j => fib w j - 1 := by
  unfold wordRuns fib
  exact List.map_congr_left fun j _ => congrArg (· - 1) (finRange_filter fun i => blues w i - 1 = j)

theorem runs_length : (wordRuns w).length = k := by simp [wordRuns]

theorem runs_sum (hk : 0 < k) : (wordRuns w).sum = l := by
  have h1 : ∑ j ∈ Finset.range k, fib w j = k + l := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := fun i => blues w i - 1) (t := Finset.range k)
      (fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (by have := blues_le w i; dsimp only; omega)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have h2 : ∑ j ∈ Finset.range k, fib w j = ∑ j ∈ Finset.range k, (fib w j - 1) + k := by
    have h0 : ∑ j ∈ Finset.range k, (fib w j - 1 + 1) = ∑ j ∈ Finset.range k, (fib w j - 1) + k := by
      rw [Finset.sum_add_distrib]; simp
    rw [← h0]
    exact Finset.sum_congr rfl fun j hj => by have := fib_pos w (Finset.mem_range.1 hj); omega
  have h3 : (wordRuns w).sum = ∑ j ∈ Finset.range k, (fib w j - 1) := by
    rw [runs_eq]; rfl
  omega

theorem fib_zero : fib w 0 = wordHead w + (Finset.univ.filter fun i => blues w i = 1).card := by
  unfold fib wordHead
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]; intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem runs_head (hk : 0 < k) : (wordRuns w).headD 0 = fib w 0 - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k-1, by omega⟩
  rw [runs_eq, List.range_succ_eq_map]; rfl

theorem head_le (hk : 0 < k) : wordHead w ≤ (wordRuns w).headD 0 := by
  obtain ⟨i, hi⟩ := blues_onto w hk
  have : 0 < (Finset.univ.filter fun i => blues w i = 1).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
  rw [runs_head w hk, fib_zero]; omega

end

theorem word_ext {k l : ℕ} (hk : 0 < k) {w v : RingWord k l} (h : wordRuns w = wordRuns v)
    (h' : wordHead w = wordHead v) : w = v := by
  have hf : ∀ j, fib w j = fib v j := by
    intro j
    by_cases hj : j < k
    · have h1 := congrArg (·[j]?) h
      simp only [runs_eq, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h1
      have := fib_pos w hj; have := fib_pos v hj; omega
    · rw [fib_large w hk (not_lt.1 hj), fib_large v hk (not_lt.1 hj)]
  have hb : blues w = blues v := by
    refine mono_unique (blues_mono w) (blues_mono v) fun j => ?_
    rcases j with - | - | j
    · exact h'
    · have h1 := fib_zero w; have h2 := fib_zero v; have h3 := hf 0
      simp only [zero_add]; omega
    · have e : ∀ u : RingWord k l, (Finset.univ.filter fun i => blues u i = j + 1 + 1).card = fib u (j+1) := by
        intro u; unfold fib; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [e, e, hf]
  have hc : ∀ n ≤ k + l, cnt w n = cnt v n := by
    intro n hn
    rcases n with - | n
    · rw [cnt_zero, cnt_zero]
    · exact congrFun hb ⟨n, hn⟩
  refine Subtype.ext (funext fun i => ?_)
  have h1 := cnt_succ w i
  have h2 := cnt_succ v i
  rw [hc _ i.isLt, hc _ i.isLt.le] at h1
  cases hw : w.1 i <;> cases hv : v.1 i <;> simp [hw, hv] at h1 h2 ⊢ <;> omega

/-- Number of words with given runs. -/
theorem words_card {k l : ℕ} (hk : 0 < k) (r : List ℕ) :
    (Finset.univ.filter fun w : RingWord k l => wordRuns w = r).card ≤ r.headD 0 + 1 := by
  rw [← Finset.card_range (r.headD 0 + 1)]
  refine Finset.card_le_card_of_injOn wordHead (fun w hw => ?_) fun w hw v hv h => ?_
  · have hw := (Finset.mem_filter.1 hw).2
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hw ▸ head_le w hk)))
  · exact word_ext hk ((Finset.mem_filter.1 hw).2.trans (Finset.mem_filter.1 hv).2.symm) h

open MeasureTheory
open scoped ENNReal

/-- The kernel times the probability of the runs. -/
theorem words_mass {k l : ℕ} (hk : 0 < k) (r : List ℕ) :
    ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | wordRuns w = r} ≤
      ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (r.map S13.geometricRunMass).prod := by
  by_cases hW : ∃ w : RingWord k l, wordRuns w = r
  swap
  · have : {w : RingWord k l | wordRuns w = r} = ∅ := eq_empty_of_forall_notMem fun w hw => hW ⟨w, hw⟩
    rw [this, measure_empty, mul_zero]; exact zero_le
  obtain ⟨w₀, h0⟩ := hW
  have hl : r.length = k := h0 ▸ runs_length w₀
  have hs : r.sum = l := h0 ▸ runs_sum w₀ hk
  have hp : (r.map S13.geometricRunMass).prod = (1/2 : ℝ≥0∞) ^ (k+l) := by
    rw [← hl, ← hs]
    clear hl hs h0
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons, List.prod_cons, ih, S13.geometricRunMass, geometricMass, ← pow_add]
      congr 1; simp only [List.length_cons, List.sum_cons]; omega
  have hm : ringWordLaw k l {w | wordRuns w = r} ≤
      ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹ := by
    have e : {w : RingWord k l | wordRuns w = r} = ↑(Finset.univ.filter fun w : RingWord k l => wordRuns w = r) := by
      ext w; simp
    rw [e, ← sum_measure_singleton]
    simp only [P84.word_atom, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast words_card hk r
  have hk' : ENNReal.ofReal (ringKernel k l) = (Fintype.card (RingWord k l) : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (k+l) := by
    rw [ringKernel, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, P161.card_ringWord,
      ENNReal.ofReal_pow (by norm_num)]
    congr 2
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hc : (Fintype.card (RingWord k l) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P84.word_card_pos k l).ne'
  rw [hp, hk']
  calc _ ≤ (Fintype.card (RingWord k l) : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (k+l) *
        (((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹) := by gcongr
    _ = ((Fintype.card (RingWord k l) : ℝ≥0∞) * (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹) *
        (((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (k+l)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]

end CriticalFK.P1596
