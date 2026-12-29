import CriticalFK.P120Paths
import CriticalFK.S06DefsImages

/-! P131: weighted path lengths under a chart. If the lengths of all image paths are the weighted
lengths of the paths in the source, then a second weight on the image multiplies the first one. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P131
open CriticalFK.S06 CriticalFK.P120

/-- Finite partitions of `[a,b]`. -/
def Part (a b : ℝ) : Type := {P : ℕ × (ℕ → ℝ) // Monotone P.2 ∧ P.2 0 = a ∧ P.2 P.1 = b}

theorem part_nonempty {a b : ℝ} (h : a ≤ b) : Nonempty (Part a b) :=
  ⟨⟨(1, fun i => if i = 0 then a else b), by
    refine ⟨monotone_nat_of_le_succ fun i => ?_, by simp, by simp⟩
    by_cases hi : i = 0 <;> simp [hi, h]⟩⟩

def psum (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) (n : ℕ) (t : ℕ → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) * length D p (t i) (t (i + 1))

/-- `weightedLength` on a subinterval. -/
def wl (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ P : Part a b, psum D w p P.1.1 P.1.2

theorem le_wl {D : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {p : ℝ → ℂ} {a b : ℝ} {n : ℕ} {t : ℕ → ℝ}
    (h : Monotone t) (h0 : t 0 = a) (h1 : t n = b) : psum D w p n t ≤ wl D w p a b :=
  le_iSup (fun P : Part a b => psum D w p P.1.1 P.1.2) ⟨(n, t), h, h0, h1⟩

theorem weightedLength_eq (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) :
    weightedLength D w p = wl D w p 0 1 := by
  refine le_antisymm ?_ (iSup_le fun P => ?_)
  · exact iSup_le fun n => iSup_le fun t => iSup_le fun h => iSup_le fun h0 => iSup_le fun h1 =>
      le_wl h h0 h1
  · exact le_iSup_of_le P.1.1 (le_iSup_of_le P.1.2 (le_iSup_of_le P.2.1 (le_iSup_of_le P.2.2.1
      (le_iSup_of_le P.2.2.2 le_rfl))))

theorem wl_add (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    wl D w p a b + wl D w p b c ≤ wl D w p a c := by
  have := part_nonempty h
  have := part_nonempty h'
  refine ENNReal.iSup_add_iSup_le fun P R => ?_
  obtain ⟨⟨n, t⟩, ht, h0, h1⟩ := P
  obtain ⟨⟨m, r⟩, hr, k0, k1⟩ := R
  simp only at ht h0 h1 hr k0 k1 ⊢
  let v : ℕ → ℝ := fun i => if i ≤ n then t i else r (i - n)
  have v1 : ∀ i ≤ n, v i = t i := fun i hi => by simp [v, hi]
  have v2 : ∀ i, v (n + i) = r i := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [add_zero, v1 n le_rfl, h1, k0]
    · have : ¬ n + i ≤ n := by omega
      simp [v, this]
  have hv : Monotone v := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [v1 i hi.le, v1 (i + 1) hi]; exact ht (Nat.le_succ i)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [v2 k, add_assoc, v2 (k + 1)]; exact hr (Nat.le_succ k)
  refine le_trans (le_of_eq ?_) (le_wl (n := n + m) hv ((v1 0 (Nat.zero_le n)).trans h0) ((v2 m).trans k1))
  unfold psum
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [v1 i hi.le, v1 (i + 1) hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [v2 i, add_assoc, v2 (i + 1)]

theorem wl_sum (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    ∑ i ∈ Finset.range n, wl D w p (t i) (t (i + 1)) ≤ wl D w p (t 0) (t n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (wl_add D w p (ht (Nat.zero_le n)) (ht (Nat.le_succ n)))

/-- The piece of a path over `[a,b]`, on the unit interval. -/
def piece (p : ℝ → ℂ) (a b : ℝ) : ℝ → ℂ := fun r => p (a + r * (b - a))

theorem length_piece (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) :
    length D p a b ≤ length D (piece p a b) 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  have key : ∀ i ≤ n, piece p a b ((t i - a) / (b - a)) = p (t i) := by
    intro i hi
    unfold piece
    rcases h.eq_or_lt with e | e
    · have hi' : t i = a := le_antisymm ((ht hi).trans (by rw [h1, e])) (h0 ▸ ht (Nat.zero_le i))
      rw [← e, sub_self, mul_zero, add_zero, hi']
    · rw [div_mul_cancel₀ _ (sub_pos.2 e).ne', add_sub_cancel]
  refine le_trans (le_of_eq ?_) (sum_le_length D (piece p a b) (a := 0) (b := 1) n
    (fun i => (t i - a) / (b - a)) (fun i j hij => ?_) ?_ ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [key i hi.le, key (i + 1) hi]
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (ht hij) a) (sub_nonneg.2 h)
  · rw [h0, sub_self, zero_div]
  · rw [h1]; exact div_self_le_one _

theorem piece_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) (r s : ℝ) :
    length D (piece p a b) r s ≤ length D p (a + r * (b - a)) (a + s * (b - a)) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  refine sum_le_length D p n (fun i => a + t i * (b - a)) (fun i j hij => ?_) (by rw [h0]) (by rw [h1])
  have := mul_le_mul_of_nonneg_right (ht hij) (sub_nonneg.2 h)
  simp only; linarith

theorem piece_wl (D : ℂ → ℂ → ℝ≥0∞) {w₁ W : ℂ → ℝ≥0∞} {c : ℝ≥0∞} (p : ℝ → ℂ) {a b : ℝ} (h : a ≤ b)
    (hc : ∀ u ∈ Icc a b, c * w₁ (p u) ≤ W (p u)) :
    c * wl D w₁ (piece p a b) 0 1 ≤ wl D W p a b := by
  unfold wl
  rw [ENNReal.mul_iSup]
  refine iSup_le fun P => ?_
  obtain ⟨⟨n, t⟩, ht, h0, h1⟩ := P
  simp only at ht h0 h1 ⊢
  have hba := sub_nonneg.2 h
  have hm : Monotone fun i => a + t i * (b - a) := fun i j hij => by
    have := mul_le_mul_of_nonneg_right (ht hij) hba
    simp only; linarith
  refine le_trans ?_ (le_wl (n := n) hm (by simp [h0]) (by simp [h1]))
  unfold psum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have ti : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have ti1 : t (i + 1) ≤ 1 := h1 ▸ ht hi
  have tt := ht (Nat.le_succ i)
  rw [← mul_assoc]
  refine mul_le_mul' (le_iInf₂ fun u hu => ?_) (piece_length D p h _ _)
  have hu' : ∃ r ∈ Icc (t i) (t (i + 1)), a + r * (b - a) = u := by
    rcases h.eq_or_lt with e | e
    · refine ⟨t i, ⟨le_rfl, tt⟩, ?_⟩
      have h2 : a + t i * (b - a) ≤ u := hu.1
      have h3 : u ≤ a + t (i + 1) * (b - a) := hu.2
      rw [← e, sub_self, mul_zero, add_zero] at h2 h3 ⊢
      exact le_antisymm h2 h3
    · have e' := sub_pos.2 e
      refine ⟨(u - a) / (b - a), ⟨?_, ?_⟩, by rw [div_mul_cancel₀ _ e'.ne', add_sub_cancel]⟩
      · rw [le_div_iff₀ e']; linarith [hu.1]
      · rw [div_le_iff₀ e']; linarith [hu.2]
  obtain ⟨r, hr, rfl⟩ := hu'
  have hab : a + r * (b - a) ∈ Icc a b := by
    have r0 := ti.trans hr.1
    have r1 := hr.2.trans ti1
    constructor <;> nlinarith
  exact (mul_le_mul_right (iInf₂_le r hr) c).trans (hc _ hab)

/-- **The product of the weights.** -/
theorem weighted_push {V : Set ℂ} {D₁ D₂ : ℂ → ℂ → ℝ≥0∞} {w₁ w₂ W : ℂ → ℝ≥0∞} {φ : ℂ → ℂ}
    (H : ∀ p : InteriorPath V, length D₂ (φ ∘ p.1) 0 1 = weightedLength D₁ w₁ p.1)
    (hW : ∀ z ∈ V, w₂ (φ z) * w₁ z ≤ W z) (p : InteriorPath V) :
    weightedLength D₂ w₂ (φ ∘ p.1) ≤ weightedLength D₁ W p.1 := by
  rw [weightedLength_eq, weightedLength_eq]
  refine iSup_le fun P => ?_
  obtain ⟨⟨n, t⟩, ht, h0, h1⟩ := P
  simp only at ht h0 h1 ⊢
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((wl_sum D₁ W p.1 ht n).trans (by rw [h0, h1]))
  have hi := Finset.mem_range.1 hi
  have ti : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have ti1 : t (i + 1) ≤ 1 := h1 ▸ ht hi
  have tt := ht (Nat.le_succ i)
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, t i + r * (t (i + 1) - t i) ∈ Icc (0 : ℝ) 1 := fun r hr => by
    constructor <;> nlinarith [hr.1, hr.2]
  let q : InteriorPath V := ⟨⟨piece p.1 (t i) (t (i + 1)), by unfold piece; fun_prop⟩, fun r hr => p.2 _ (hin r hr)⟩
  have e1 : length D₂ (φ ∘ p.1) (t i) (t (i + 1)) ≤ wl D₁ w₁ (piece p.1 (t i) (t (i + 1))) 0 1 := by
    refine (length_piece D₂ (φ ∘ p.1) tt).trans (le_of_eq ?_)
    rw [← weightedLength_eq]
    exact H q
  refine (mul_le_mul_right e1 _).trans (piece_wl D₁ p.1 tt fun u hu => ?_)
  refine (mul_le_mul_left (iInf₂_le u hu) _).trans (hW _ (p.2 u ⟨ti.trans hu.1, hu.2.trans ti1⟩))

theorem wl_mono {D : ℂ → ℂ → ℝ≥0∞} {w w' : ℂ → ℝ≥0∞} {V : Set ℂ} (h : ∀ z ∈ V, w z ≤ w' z) (p : InteriorPath V) :
    weightedLength D w p.1 ≤ weightedLength D w' p.1 := by
  rw [weightedLength_eq, weightedLength_eq]
  refine iSup_le fun P => le_trans (Finset.sum_le_sum fun i hi => ?_) (le_iSup (fun P : Part 0 1 => psum D w' p.1 P.1.1 P.1.2) P)
  have hi := Finset.mem_range.1 hi
  refine mul_le_mul_left (iInf₂_mono fun u hu => h _ (p.2 u ⟨?_, ?_⟩)) _
  · exact (P.2.2.1.symm.le.trans (P.2.1 (Nat.zero_le i))).trans hu.1
  · exact hu.2.trans ((P.2.1 (show i + 1 ≤ P.1.1 from hi)).trans P.2.2.2.le)

end CriticalFK.P131
