import CriticalFK.S08DefsLaws
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Transport between laws on the integers: the kernel which moves a law `p` to a law `q`
and moves as little mass as possible. Everything is explicit, hence measurable in `p`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166

/-- Mass which has to be moved. -/
def excess (p q : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' i, (p i - q i)

def move (p q : ℕ → ℝ≥0∞) (i j : ℕ) : ℝ≥0∞ :=
  if excess q p = 0 ∨ p i = 0 then (if i = j then 1 else 0)
  else (min (p i) (q i) / p i) * (if i = j then 1 else 0) +
    ((p i - q i) / p i) * ((q j - p j) / excess q p)

variable {p q : ℕ → ℝ≥0∞}

lemma min_add_sub (a b : ℝ≥0∞) : min a b + (a - b) = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

lemma excess_symm (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) : excess p q = excess q p := by
  have h1 : ∑' i, min (p i) (q i) + excess p q = 1 := by
    rw [excess, ← ENNReal.tsum_add, ← hp]; exact tsum_congr fun i => min_add_sub _ _
  have h2 : ∑' i, min (p i) (q i) + excess q p = 1 := by
    rw [excess, ← ENNReal.tsum_add, ← hq]
    exact tsum_congr fun i => by rw [min_comm, min_add_sub]
  have h3 : ∑' i, min (p i) (q i) ≠ ⊤ :=
    ((le_add_right le_rfl).trans_eq h1 |>.trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.add_right_inj h3).1 (h1.trans h2.symm)

lemma finite_of_sum (hp : ∑' i, p i = 1) (i : ℕ) : p i ≠ ⊤ :=
  ((ENNReal.le_tsum i).trans_eq hp |>.trans_lt ENNReal.one_lt_top).ne

lemma excess_le (hp : ∑' i, p i = 1) : excess p q ≤ 1 :=
  (ENNReal.tsum_le_tsum fun _ => tsub_le_self).trans_eq hp

lemma eq_of_excess (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) (h : excess q p = 0) : p = q := by
  have h' := (excess_symm hp hq).trans h
  funext i
  exact le_antisymm (tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 h' i))
    (tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 h i))

lemma move_sum (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) (i : ℕ) : ∑' j, move p q i j = 1 := by
  unfold move
  split_ifs with h
  · simp
  · push Not at h
    have hE : excess q p ≠ ⊤ := ((excess_le hq).trans_lt ENNReal.one_lt_top).ne
    have h1 : ∑' j, (q j - p j) / excess q p = 1 := by
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel h.1 hE
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, h1, tsum_ite_eq' i,
      mul_one, mul_one, ← ENNReal.add_div, min_add_sub]
    exact ENNReal.div_self h.2 (finite_of_sum hp i)

lemma mul_move (hp : ∑' i, p i = 1) (i j : ℕ) (hE : excess q p ≠ 0) :
    p i * move p q i j = min (p i) (q i) * (if i = j then 1 else 0) +
      (p i - q i) * ((q j - p j) / excess q p) := by
  unfold move
  by_cases h : p i = 0
  · simp [h]
  · rw [ite_eq_right (by tauto), mul_add, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_div_cancel h (finite_of_sum hp i), ENNReal.mul_div_cancel h (finite_of_sum hp i)]

/-- The kernel moves `p` to `q`. -/
lemma move_marginal (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) (j : ℕ) :
    ∑' i, p i * move p q i j = q j := by
  by_cases hE : excess q p = 0
  · simp only [move, hE, true_or, ite_true, mul_ite, mul_one, mul_zero]
    rw [tsum_ite_eq, eq_of_excess hp hq hE]
  · simp only [mul_move hp _ _ hE]
    have hE' : excess q p ≠ ⊤ := ((excess_le hq).trans_lt ENNReal.one_lt_top).ne
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    change _ + excess p q * _ = _
    rw [excess_symm hp hq, ENNReal.mul_div_cancel hE hE']
    simp only [mul_ite, mul_one, mul_zero]
    rw [tsum_ite_eq, min_comm, min_add_sub]

/-- Moving costs at most the excess, for a cost bounded by one. -/
lemma move_cost (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1) (i : ℕ) (g : ℕ → ℝ≥0∞)
    (hg : ∀ j, g j ≤ 1) : p i * ∑' j, move p q i j * g j ≤ min (p i) (q i) * g i + (p i - q i) := by
  by_cases h : excess q p = 0 ∨ p i = 0
  · simp only [move, h, ite_true, ite_mul, one_mul, zero_mul, tsum_ite_eq']
    rcases h with h | h
    · rw [← eq_of_excess hp hq h, min_self]; exact le_self_add
    · simp [h]
  · push Not at h
    have hE' : excess q p ≠ ⊤ := ((excess_le hq).trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.tsum_mul_left]
    simp only [← mul_assoc, mul_move hp _ _ h.1, add_mul]
    rw [ENNReal.tsum_add]
    gcongr ?_ + ?_
    · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, tsum_ite_eq']
      exact le_rfl
    · calc _ ≤ ∑' j, (p i - q i) * ((q j - p j) / excess q p) :=
            ENNReal.tsum_le_tsum fun j => mul_le_of_le_one_right (zero_le) (hg j)
        _ = p i - q i := by
            rw [ENNReal.tsum_mul_left]
            simp only [div_eq_mul_inv]
            rw [ENNReal.tsum_mul_right]
            change _ * (excess q p * _) = _
            rw [ENNReal.mul_inv_cancel h.1 hE', mul_one]

lemma measurable_excess {Z : Type*} [MeasurableSpace Z] {p q : Z → ℕ → ℝ≥0∞}
    (hp : ∀ i, Measurable fun z => p z i) (hq : ∀ i, Measurable fun z => q z i) :
    Measurable fun z => excess (p z) (q z) :=
  Measurable.tsum fun i => (hp i).sub (hq i)

lemma measurable_move {Z : Type*} [MeasurableSpace Z] {p : Z → ℕ → ℝ≥0∞} (q : ℕ → ℝ≥0∞)
    (hp : ∀ i, Measurable fun z => p z i) (i j : ℕ) :
    Measurable fun z => move (p z) q i j := by
  unfold move
  have h1 : Measurable fun z => excess q (p z) := measurable_excess (fun _ => measurable_const) hp
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_eq_fun h1 measurable_const).union
      (measurableSet_eq_fun (hp i) measurable_const)
  · exact ((((hp i).min measurable_const).div (hp i)).mul measurable_const).add
      ((((hp i).sub measurable_const).div (hp i)).mul ((measurable_const.sub (hp j)).div h1))

/-! ### A countable family of laws which is dense -/

/-- Laws with rational weights: `n i / N` for `i ≥ 1`, the rest at zero. -/
def simpleLaw (a : List ℕ × ℕ) (i : ℕ) : ℝ≥0∞ :=
  if i = 0 then 1 - ∑' j, (if j = 0 then 0 else (a.1.getD j 0 : ℝ≥0∞) / (a.2 + 1))
  else (a.1.getD i 0 : ℝ≥0∞) / (a.2 + 1)

/-- Every law can be moved to a rational one at small cost. -/
lemma exists_simple (hp : ∑' i, p i = 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ a, ∑' i, simpleLaw a i = 1 ∧ excess p (simpleLaw a) < ε := by
  have hfin := finite_of_sum hp
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  -- cut the tail
  obtain ⟨M, hM⟩ : ∃ M, ∑' i, p (i + M) < ε / 2 := by
    have := ENNReal.tendsto_sum_nat_add p (by rw [hp]; exact ENNReal.one_ne_top)
    exact (this.eventually_lt_const (pos_iff_ne_zero.2 hε2)).exists
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (M : ℝ≥0∞) / (N + 1) < ε / 2 := by
    have h1 : Tendsto (fun N : ℕ => (M : ℝ≥0∞) / (N + 1)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => ((N : ℝ≥0∞) + 1)) atTop (𝓝 ⊤) := by
        simpa using (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_nat_nhds_top
      simpa using ENNReal.Tendsto.const_div h2 (Or.inr (ENNReal.natCast_ne_top M))
    exact (h1.eventually_lt_const (pos_iff_ne_zero.2 hε2)).exists
  have hN0 : ((N : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hNt : ((N : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  let n : ℕ → ℕ := fun i => ⌊(p i).toReal * (N + 1)⌋₊
  let a : List ℕ × ℕ := ((List.range M).map n, N)
  have ha : ∀ i, a.1.getD i 0 = if i < M then n i else 0 := by
    intro i
    by_cases h : i < M <;> simp [a, List.getD, h]
  have hle : ∀ i, ((n i : ℕ) : ℝ≥0∞) / (N + 1) ≤ p i := by
    intro i
    rw [ENNReal.div_le_iff hN0 hNt]
    have h1 : ((n i : ℕ) : ℝ) ≤ (p i).toReal * (N + 1) := Nat.floor_le (by positivity)
    rw [← ENNReal.ofReal_toReal (hfin i), ← ENNReal.ofReal_natCast (n i)]
    calc ENNReal.ofReal (n i) ≤ ENNReal.ofReal ((p i).toReal * (N + 1)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (p i).toReal * (N + 1) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_add (by positivity) one_pos.le]
          simp
  have hge : ∀ i, p i ≤ ((n i : ℕ) : ℝ≥0∞) / (N + 1) + 1 / (N + 1) := by
    intro i
    rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)]
    have h1 : (p i).toReal * (N + 1) ≤ (n i : ℕ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin i),
      ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_add (by positivity) one_pos.le] at h2
    simpa using h2
  have hrest : ∑' j, (if j = 0 then 0 else (a.1.getD j 0 : ℝ≥0∞) / (a.2 + 1)) ≤
      ∑' j, (if j = 0 then 0 else p j) := by
    refine ENNReal.tsum_le_tsum fun j => ?_
    split_ifs with h
    · exact le_rfl
    · rw [ha]
      split_ifs with h'
      · exact hle j
      · simp
  have hsplit : ∀ f : ℕ → ℝ≥0∞, ∑' i, f i = f 0 + ∑' j, (if j = 0 then 0 else f j) := by
    intro f
    convert ENNReal.tsum_eq_add_tsum_ite 0
  have hp0 : p 0 + ∑' j, (if j = 0 then 0 else p j) = 1 := by rw [← hsplit, hp]
  have hR1 : ∑' j, (if j = 0 then 0 else (a.1.getD j 0 : ℝ≥0∞) / (a.2 + 1)) ≤ 1 :=
    hrest.trans (le_add_self.trans_eq hp0)
  have hsum : ∑' i, simpleLaw a i = 1 := by
    rw [hsplit]
    have : ∑' j, (if j = 0 then 0 else simpleLaw a j) =
        ∑' j, (if j = 0 then 0 else (a.1.getD j 0 : ℝ≥0∞) / (a.2 + 1)) :=
      tsum_congr fun j => by by_cases h : j = 0 <;> simp [simpleLaw, h]
    rw [this]
    simp only [simpleLaw, ite_true]
    exact tsub_add_cancel_of_le hR1
  refine ⟨a, hsum, ?_⟩
  have h0 : p 0 ≤ simpleLaw a 0 := by
    simp only [simpleLaw, ite_true]
    refine ENNReal.le_sub_of_add_le_right (hR1.trans_lt ENNReal.one_lt_top).ne ?_
    calc _ ≤ p 0 + ∑' j, (if j = 0 then 0 else p j) := by gcongr
      _ = 1 := hp0
  calc excess p (simpleLaw a)
      = ∑ i ∈ Finset.range M, (p i - simpleLaw a i) + ∑' i, (p (i + M) - simpleLaw a (i + M)) :=
        (ENNReal.summable.sum_add_tsum_nat_add' (k := M)).symm
    _ ≤ ∑ i ∈ Finset.range M, 1 / ((N : ℝ≥0∞) + 1) + ∑' i, p (i + M) := by
        gcongr with i hi i
        · by_cases h : i = 0
          · subst h; rw [tsub_eq_zero_of_le h0]; exact zero_le
          · rw [tsub_le_iff_left, simpleLaw, ite_eq_right h, ha, ite_eq_left (Finset.mem_range.1 hi)]
            exact hge i
        · exact tsub_le_self
    _ = (M : ℝ≥0∞) / (N + 1) + ∑' i, p (i + M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hN hM
    _ = ε := ENNReal.add_halves ε

/-- The rational laws in a list; those which are no laws are never used. -/
irreducible_def rational (k : ℕ) : ℕ → ℝ≥0∞ := simpleLaw (Denumerable.ofNat (List ℕ × ℕ) k)

lemma exists_rational (hp : ∑' i, p i = 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k, ∑' i, rational k i = 1 ∧ excess p (rational k) < ε := by
  obtain ⟨a, h, h'⟩ := exists_simple hp hε
  have : rational (Encodable.encode a) = simpleLaw a := by
    rw [rational_def, Denumerable.ofNat_encode]
  exact ⟨Encodable.encode a, by rw [this]; exact ⟨h, h'⟩⟩

end CriticalFK.P166
