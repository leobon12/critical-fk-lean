import CriticalFK.P129Path

/-! P129: `weightedLength` on subintervals, change of parameter, reversal and concatenation. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

variable {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} {p q : ℝ → ℂ} {w : ℂ → ℝ≥0∞}

/-- One term of the weighted length. -/
def term (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  (⨅ u ∈ Icc a b, w (p u)) * length D p a b

/-- The weighted length on `[a, b]`, written as a length on the real line, so that the lemmas
on partitions apply. -/
def wl (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  length (fun z z' => term D w p z.re z'.re) (fun t => (t : ℂ)) a b

theorem weightedLength_eq_wl : weightedLength D w p = wl D w p 0 1 := by
  simp only [weightedLength, wl, length, term, Complex.ofReal_re]

theorem wl_le {a b : ℝ} {L : ℝ≥0∞} (h : ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = a → t n = b →
    ∑ i ∈ Finset.range n, term D w p (t i) (t (i + 1)) ≤ L) : wl D w p a b ≤ L :=
  iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => by
    simpa only [Complex.ofReal_re] using h n t ht h0 h1

theorem sum_term_le {a b : ℝ} (n : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h0 : a ≤ t 0) (hn : t n ≤ b) :
    ∑ i ∈ Finset.range n, term D w p (t i) (t (i + 1)) ≤ wl D w p a b := by
  have := sum_le_length (fun z z' => term D w p z.re z'.re) (fun t => (t : ℂ)) n t ht h0 hn
  simp only [Complex.ofReal_re] at this
  exact this

theorem sum_wl_le {a b : ℝ} (n : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h0 : a ≤ t 0) (hn : t n ≤ b) :
    ∑ i ∈ Finset.range n, wl D w p (t i) (t (i + 1)) ≤ wl D w p a b :=
  sum_length_le _ _ n t ht h0 hn

theorem length_congr {a b : ℝ} (h : ∀ u ∈ Icc a b, p u = q u) : length D p a b = length D q a b := by
  unfold length
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 =>
    iSup_congr fun hn => Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [h _ ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi.le⟩, h _ ⟨h0 ▸ ht (Nat.zero_le _), hn ▸ ht hi⟩]

theorem term_congr {a b : ℝ} (h : ∀ u ∈ Icc a b, p u = q u) : term D w p a b = term D w q a b := by
  unfold term
  rw [length_congr h]
  congr 1
  exact iInf_congr fun u => iInf_congr fun hu => by rw [h u hu]

theorem wl_congr {a b : ℝ} (h : ∀ u ∈ Icc a b, p u = q u) : wl D w p a b = wl D w q a b := by
  unfold wl length
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 =>
    iSup_congr fun hn => Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  simp only [Complex.ofReal_re]
  exact term_congr fun u hu => h u
    ⟨(h0 ▸ ht (Nat.zero_le i)).trans hu.1, hu.2.trans (hn ▸ ht hi)⟩

/-- Increasing affine change of parameter. -/
theorem length_affine_le {α : ℝ} (hα : 0 ≤ α) (β a b : ℝ) :
    length D (fun t => p (α * t + β)) a b ≤ length D p (α * a + β) (α * b + β) :=
  iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 =>
    sum_le_length D p n (fun i => α * t i + β)
      (fun i j hij => by have := mul_le_mul_of_nonneg_left (ht hij) hα; simp only; linarith)
      (by simp [h0]) (by simp [h1])

theorem wl_affine_le {α : ℝ} (hα : 0 < α) (β a b : ℝ) :
    wl D w (fun t => p (α * t + β)) a b ≤ wl D w p (α * a + β) (α * b + β) := by
  refine wl_le fun n t ht h0 hn => ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_term_le n (fun i => α * t i + β)
    (fun i j hij => by have := mul_le_mul_of_nonneg_left (ht hij) hα.le; simp only; linarith)
    (by simp [h0]) (by simp [hn]))
  refine mul_le_mul' (le_iInf₂ fun u hu => ?_) (length_affine_le hα.le β _ _)
  refine (iInf₂_le ((u - β) / α) ⟨?_, ?_⟩).trans (le_of_eq ?_)
  · have e : α * ((u - β) / α) + β = u := by rw [mul_div_cancel₀ _ hα.ne']; ring
    simp only [e]
  · rw [le_div_iff₀ hα]; linarith [hu.1]
  · rw [div_le_iff₀ hα]; linarith [hu.2]

/-- Decreasing change of parameter: reversal. -/
theorem length_reverse_le (hsymm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    D (p s) (p t) = D (p t) (p s)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    length D (fun t => p (1 - t)) a b ≤ length D p (1 - b) (1 - a) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i ≤ n, 1 - t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by linarith [(hn ▸ ht hi : t i ≤ b)], by linarith [(h0 ▸ ht (Nat.zero_le i) : a ≤ t i)]⟩
  refine le_trans (le_of_eq ?_) (sum_le_length D p n (fun i => 1 - t (n - i))
    (fun i j hij => by have := ht (Nat.sub_le_sub_left hij n); simp only; linarith)
    (by simp [hn]) (by simp [h0]))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have e1 : n - 1 - i + 1 = n - i := by omega
  have e2 : n - 1 - i = n - (i + 1) := by omega
  rw [e1, e2]
  exact hsymm _ (hm _ (by omega)) _ (hm _ (by omega))

theorem weightedLength_reverse_le (hsymm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    D (p s) (p t) = D (p t) (p s)) :
    weightedLength D w (fun t => p (1 - t)) ≤ weightedLength D w p := by
  rw [weightedLength_eq_wl, weightedLength_eq_wl]
  refine wl_le fun n t ht h0 hn => ?_
  refine le_trans ?_ (sum_term_le n (fun i => 1 - t (n - i))
    (fun i j hij => by have := ht (Nat.sub_le_sub_left hij n); simp only; linarith)
    (by simp [hn]) (by simp [h0]))
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have e1 : n - 1 - i + 1 = n - i := by omega
  have e2 : n - 1 - i = n - (i + 1) := by omega
  rw [e1, e2]
  refine mul_le_mul' (le_iInf₂ fun u hu => ?_) (length_reverse_le hsymm
    (h0 ▸ ht (Nat.zero_le _)) (hn ▸ ht (Nat.sub_le n i)))
  refine (iInf₂_le (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans (le_of_eq ?_)
  simp

/-- Splitting of a length at an intermediate time, by the triangle inequality. -/
theorem length_split (hdiag : ∀ t, D (p t) (p t) = 0)
    (htri : ∀ r s t, D (p r) (p t) ≤ D (p r) (p s) + D (p s) (p t)) {a b m : ℝ} :
    length D p a b ≤ length D p (min a m) (min b m) + length D p (max a m) (max b m) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans ?_ (add_le_add
    (sum_le_length D p n (fun i => min (t i) m) (fun i j hij => min_le_min_right _ (ht hij))
      (by simp [h0]) (by simp [hn]))
    (sum_le_length D p n (fun i => max (t i) m) (fun i j hij => max_le_max_right _ (ht hij))
      (by simp [h0]) (by simp [hn])))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h12 := ht (Nat.le_succ i)
  rcases le_total (t (i + 1)) m with h | h
  · rw [min_eq_left h, min_eq_left (h12.trans h)]; exact le_self_add
  · rcases le_total (t i) m with h' | h'
    · rw [min_eq_left h', min_eq_right h, max_eq_right h', max_eq_left h]; exact htri _ _ _
    · rw [max_eq_left h, max_eq_left h']; exact le_add_self

theorem length_self (hdiag : ∀ t, D (p t) (p t) = 0) (a : ℝ) : length D p a a = 0 := by
  refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 =>
    iSup_le fun hn => ?_) bot_le
  refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
  have hi := Finset.mem_range.mp hi
  have hc : ∀ i ≤ n, t i = a := fun i hi =>
    le_antisymm (hn ▸ ht hi) (h0 ▸ ht (Nat.zero_le i))
  rw [hc i hi.le, hc (i + 1) hi, hdiag]

theorem wl_split (hdiag : ∀ t, D (p t) (p t) = 0)
    (htri : ∀ r s t, D (p r) (p t) ≤ D (p r) (p s) + D (p s) (p t)) {a b m : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) : wl D w p a b ≤ wl D w p a m + wl D w p m b := by
  refine wl_le fun n t ht h0 hn => ?_
  refine le_trans ?_ (add_le_add
    (sum_term_le n (fun i => min (t i) m) (fun i j hij => min_le_min_right _ (ht hij))
      (by simp [h0, ham]) (by simp))
    (sum_term_le n (fun i => max (t i) m) (fun i j hij => max_le_max_right _ (ht hij))
      (by simp) (by simp [hn, hmb])))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h12 := ht (Nat.le_succ i)
  unfold term
  refine (mul_le_mul_right (length_split hdiag htri (m := m)) _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rcases le_total (t i) m with h | h
    · refine mul_le_mul_left (iInf₂_mono' fun u hu => ⟨u, ⟨?_, ?_⟩, le_rfl⟩) _
      · simpa [h] using hu.1
      · exact hu.2.trans (min_le_left _ _)
    · rw [min_eq_right h, min_eq_right (h.trans h12), length_self hdiag]; simp
  · rcases le_total m (t (i + 1)) with h | h
    · refine mul_le_mul_left (iInf₂_mono' fun u hu => ⟨u, ⟨?_, ?_⟩, le_rfl⟩) _
      · exact (le_max_left _ _).trans hu.1
      · simpa [h] using hu.2
    · rw [max_eq_right h, max_eq_right (h12.trans h), length_self hdiag]; simp

end CriticalFK.P129
