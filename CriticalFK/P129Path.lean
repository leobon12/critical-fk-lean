import CriticalFK.P120Paths
import CriticalFK.S06DefsChains

/-! P129: calculus of `length` and `weightedLength`: superadditivity, pieces of a path,
monotonicity in the weight and in the distance. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

variable {D D' : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} {p : ℝ → ℂ} {w w' : ℂ → ℝ≥0∞}

theorem length_mono_Icc (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b c d : ℝ} (h : c ≤ a) (h' : b ≤ d) :
    length D p a b ≤ length D p c d :=
  iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 =>
    sum_le_length D p n t ht (h0 ▸ h) (h1 ▸ h')

theorem dist_le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) :
    D (p a) (p b) ≤ length D p a b := by
  have := sum_le_length D p (a := a) (b := b) 1 (fun i => if i = 0 then a else b)
    (monotone_nat_of_le_succ fun i => by rcases i with _ | i <;> simp [h]) (by simp) (by simp)
  simpa using this

/-- To bound `x + length` it is enough to look at the partitions. -/
theorem add_length_le {x L : ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = a → t n = b →
      x + ∑ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1))) ≤ L) : x + length D p a b ≤ L := by
  by_cases hx : x = ⊤
  · have := h 1 (fun i => if i = 0 then a else b)
      (monotone_nat_of_le_succ fun i => by rcases i with _ | i <;> simp [hab]) (by simp) (by simp)
    rw [hx, top_add] at this
    rw [hx, top_add]; exact this
  · refine (add_le_add_right (?_ : length D p a b ≤ L - x) x).trans ?_
    · exact iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 =>
        ENNReal.le_sub_of_add_le_left hx (h n t ht h0 h1)
    · have : x ≤ L := by
        have := h 1 (fun i => if i = 0 then a else b)
          (monotone_nat_of_le_succ fun i => by rcases i with _ | i <;> simp [hab]) (by simp) (by simp)
        exact le_self_add.trans this
      rw [add_tsub_cancel_of_le this]

theorem length_add_le (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    length D p a b + length D p b c ≤ length D p a c := by
  refine add_length_le hbc fun m u hu u0 um => ?_
  rw [add_comm]
  refine add_length_le hab fun n t ht t0 tn => ?_
  let v : ℕ → ℝ := fun i => if i ≤ n then t i else u (i - n)
  have hv1 : ∀ i ≤ n, v i = t i := fun i hi => by simp [v, hi]
  have hv2 : ∀ i, v (n + i) = u i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [v, tn, u0]
    · have : ¬ n + i ≤ n := by omega
      simp [v, this]
  have hv : Monotone v := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases lt_or_ge i n with h | h
    · rw [hv1 i h.le, hv1 (i + 1) h]; exact ht (Nat.le_succ i)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hv2, add_assoc, hv2]; exact hu (Nat.le_succ k)
  have := sum_le_length D p (a := a) (b := c) (n + m) v hv
    (by rw [hv1 0 (Nat.zero_le n), t0]) (by rw [hv2, um])
  rw [Finset.sum_range_add] at this
  rw [add_comm]
  refine le_trans (le_of_eq ?_) this
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [hv1 i hi.le, hv1 (i + 1) hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv2, add_assoc, hv2]

/-- The lengths of the pieces of a partition add up to at most the whole length. -/
theorem sum_length_le (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : a ≤ t 0) (hn : t n ≤ b) :
    ∑ i ∈ Finset.range n, length D p (t i) (t (i + 1)) ≤ length D p a b := by
  have h : ∀ k, ∑ i ∈ Finset.range k, length D p (t i) (t (i + 1)) ≤ length D p (t 0) (t k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add_left ih _).trans
        (length_add_le D p (ht (Nat.zero_le k)) (ht (Nat.le_succ k)))
  exact (h n).trans (length_mono_Icc D p h0 hn)

/-- The piece of `p` on `[a, b]`, run through on `[0, 1]`. -/
def piece (p : ℝ → ℂ) (a b : ℝ) : ℝ → ℂ := fun r => p (a + r * (b - a))

theorem length_piece (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    length D (piece p a b) 0 1 = length D p a b := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun u0 => iSup_le fun un => ?_
    refine sum_le_length D p n (fun i => a + u i * (b - a)) (fun i j hij => ?_) ?_ ?_
    · have := mul_le_mul_of_nonneg_right (hu hij) (sub_nonneg.mpr hab)
      simp only; linarith
    · simp [u0]
    · simp [un]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun u0 => iSup_le fun un => ?_
    rcases hab.eq_or_lt with rfl | h
    · have hc : ∀ i ≤ n, u i = a := fun i hi =>
        le_antisymm (un ▸ hu hi) (u0 ▸ hu (Nat.zero_le i))
      refine le_trans (le_of_eq ?_) (sum_le_length D (piece p a a) n (fun _ => 0)
        monotone_const le_rfl zero_le_one)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [hc i hi.le, hc (i + 1) hi]; simp [piece]
    · have hd : 0 < b - a := sub_pos.mpr h
      have e : ∀ x, piece p a b ((x - a) / (b - a)) = p x := by
        intro x; unfold piece; congr 1; field_simp; ring
      refine le_trans (le_of_eq ?_) (sum_le_length D (piece p a b) n
        (fun i => (u i - a) / (b - a)) (fun i j hij => ?_) ?_ ?_)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [e, e]
      · exact div_le_div_of_nonneg_right (by linarith [hu hij]) hd.le
      · simp [u0]
      · simp only [un]; rw [div_self hd.ne']

/-- One interval of the partition is enough for a lower bound. -/
theorem le_weightedLength_piece (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    (⨅ u ∈ Icc (0 : ℝ) b, w (p u)) * length D p 0 b ≤ weightedLength D w p := by
  let t : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then b else 1
  have ht : Monotone t := monotone_nat_of_le_succ fun i => by
    rcases i with _ | _ | i
    · simpa [t] using hb.1
    · simpa [t] using hb.2
    · simp [t]
  have : ∑ i ∈ Finset.range 2, (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) *
      length D p (t i) (t (i + 1)) ≤ weightedLength D w p := by
    unfold weightedLength
    exact le_iSup_of_le 2 (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le (by simp [t])
      (le_iSup_of_le (by simp [t]) le_rfl))))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at this
  refine le_trans (le_of_eq ?_) (le_self_add.trans this)
  simp [t]

/-- Weighted lengths are compared piece by piece. -/
theorem weightedLength_le {M : ℝ≥0∞} (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (p t) ≤ M * w' (p t))
    (hM : M ≠ ⊤) (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → length D p a b ≤ length D' p a b) :
    weightedLength D w p ≤ M * weightedLength D' w' p := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hS : ∑ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w' (p u)) *
      length D' p (t i) (t (i + 1)) ≤ weightedLength D' w' p := by
    unfold weightedLength
    exact le_iSup_of_le n (le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup_of_le h0 (le_iSup_of_le hn le_rfl))))
  refine le_trans ?_ (mul_le_mul_right hS M)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have m0 : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have m1 : t (i + 1) ≤ 1 := hn ▸ ht hi
  have h01 := ht (Nat.le_succ i)
  rw [← mul_assoc]
  refine mul_le_mul' ?_ (h _ _ m0 h01 m1)
  have hpt : ∀ u ∈ Icc (t i) (t (i + 1)),
      (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) ≤ M * w' (p u) := fun u hu =>
    (iInf₂_le u hu).trans (hw u ⟨m0.trans hu.1, hu.2.trans m1⟩)
  rcases eq_or_ne M 0 with rfl | hM0
  · simpa using hpt (t i) ⟨le_rfl, h01⟩
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hM)]
    refine le_iInf₂ fun u hu => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hM), mul_comm]
    exact hpt u hu

theorem weightedLength_le_length {M : ℝ≥0∞} (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (p t) ≤ M) :
    weightedLength D w p ≤ M * length D p 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans ?_ (mul_le_mul_right (sum_length_le D p n t ht h0.ge hn.le) M)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_left ?_ _
  have hi := Finset.mem_range.mp hi
  exact (iInf₂_le (t i) ⟨le_rfl, ht (Nat.le_succ i)⟩).trans
    (hw _ ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi.le⟩)

end CriticalFK.P129
