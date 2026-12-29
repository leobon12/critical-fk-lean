import CriticalFK.P161Peel
import CriticalFK.S03StatementsVolume
import CriticalFK.S03StatementsAnalytic
import Mathlib.Analysis.PSeries

/-! P483: one step of the reference walk killed at the two sides. The function `log (perimeter) + A` is
superharmonic, and the total mass falls by at least `c / perimeter`. Both come from bounds of single terms. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483

/-- What is used of the critical disk weights. -/
structure Weights (C₁ C₂ : ℝ) : Prop where
  c1 : 0 < C₁
  c2 : 0 < C₂
  pos : ∀ i, 0 < S03.f i
  gpos : ∀ i, 0 ≤ S03.gTilde i
  low : ∀ p : ℕ, C₁ * Real.log (p + 2) / (p + 1 : ℝ) ^ 2 ≤ S03.f p
  up : ∀ p : ℕ, S03.f p ≤ C₂ * Real.log (p + 2) / (p + 1 : ℝ) ^ 2
  err : Summable fun i : ℕ => (i : ℝ) * |S03.gTilde i - 2 * S03.f i|

lemma log_quarter {t : ℝ} (ht : 0 < t) : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1 / 4))
  rw [Real.log_rpow ht] at h
  linarith

lemma Weights.root {C₁ C₂ : ℝ} (h : Weights C₁ C₂) : Summable fun i : ℕ => √(i : ℝ) * S03.f i := by
  have hs : Summable fun i : ℕ => (8 * C₂) * ((i + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (h.pos i).le) (fun i => ?_) hs
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h0 := h.c2
  have h1 : Real.log (i + 2) ≤ 8 * ((i : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    refine (log_quarter (by positivity)).trans ?_
    have : ((i : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (2 * ((i : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hi.le] at this
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    have h3 : 0 ≤ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have h2 : √(i : ℝ) ≤ ((i : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  calc √(i : ℝ) * S03.f i ≤ ((i : ℝ) + 1) ^ (1 / 2 : ℝ) *
        (C₂ * (8 * ((i : ℝ) + 1) ^ (1 / 4 : ℝ)) / ((i : ℝ) + 1) ^ 2) := by
        refine mul_le_mul h2 ((h.up i).trans ?_) (h.pos i).le (by positivity)
        gcongr
    _ = (8 * C₂) * (((i : ℝ) + 1) ^ (1 / 2 : ℝ) * ((i : ℝ) + 1) ^ (1 / 4 : ℝ) / ((i : ℝ) + 1) ^ (2 : ℝ)) := by
        rw [Real.rpow_two]; ring
    _ = _ := by
        rw [← Real.rpow_add hi, ← Real.rpow_sub hi]
        push_cast; norm_num

/-- The mass of the long bridges. -/
lemma Weights.tail {C₁ C₂ : ℝ} (h : Weights C₁ C₂) (hf : Summable S03.f) : ∃ c, 0 < c ∧ ∀ S : ℕ, 1 ≤ S →
    c / S ≤ ∑' i, if S ≤ i then S03.f i else 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₁ * Real.log 2 / 9, by have := h.c1; positivity, fun S hS => ?_⟩
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hs : Summable fun i => if S ≤ i then S03.f i else 0 :=
    Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [(h.pos i).le])
      (fun i => by split_ifs <;> simp [(h.pos i).le]) hf
  refine le_trans ?_ (hs.sum_le_tsum (Finset.Ico S (2 * S)) fun i _ => by split_ifs <;> simp [(h.pos i).le])
  have hterm : ∀ i ∈ Finset.Ico S (2 * S), C₁ * Real.log 2 / (9 * S ^ 2) ≤ if S ≤ i then S03.f i else 0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    rw [ite_eq_left h1]
    refine le_trans ?_ (h.low i)
    have h3 : (i : ℝ) + 1 ≤ 3 * S := by
      have : i + 1 ≤ 3 * S := by omega
      exact_mod_cast this
    have h4 : Real.log 2 ≤ Real.log (i + 2) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have h5 := h.c1
    refine div_le_div₀ (by nlinarith [mul_nonneg h5.le (hl.le.trans h4)]) (by gcongr) (by positivity) ?_
    calc ((i : ℝ) + 1) ^ 2 ≤ (3 * S) ^ 2 := by gcongr
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Nat.card_Ico, show 2 * S - S = S by omega, nsmul_eq_mul]
  field_simp

/-- One side: the bridge `i` and the face of degree `i`, with the value `Φ` of the new perimeter. -/
def term (Φ : ℕ → ℝ) (S x i : ℕ) : ℝ :=
  S03.f i / 8 * (if i + 2 ≤ x then Φ (S - 2 - i) else 0) + S03.gTilde i / 16 * (if 1 ≤ i then Φ (S + i - 2) else 0)

def logPlus (A : ℝ) (p : ℕ) : ℝ := Real.log p + A

lemma log_excess {S i : ℕ} (hS : 2 ≤ S) : Real.log (1 + i / S) - Real.log S ≤ 3 * √(i : ℝ) / S := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e : Real.log (1 + i / S) - Real.log S = Real.log ((S + i) / S ^ 2) := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
  rw [e]
  have hr : 0 ≤ 3 * √(i : ℝ) / S := by positivity
  by_cases h : (S + i : ℝ) ≤ S ^ 2
  · exact (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 h)).trans hr
  · have h1 : (S : ℝ) ≤ i := by nlinarith
    have hu : 0 < ((S : ℝ) + i) / S ^ 2 := by positivity
    have h2 : Real.log ((S + i) / S ^ 2) ≤ 2 * √((S + i) / S ^ 2) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu)
      rw [Real.log_sqrt hu.le] at this; linarith
    refine h2.trans ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hi]; linarith

/-- The bound of a single term. -/
lemma term_le {C₁ C₂ : ℝ} (h : Weights C₁ C₂) {A : ℝ} (hA : 0 ≤ A) {S x i : ℕ} (hS : 2 ≤ S) (hx : x + 2 ≤ S) :
    term (logPlus A) S x i ≤ (S03.f i / 8 + S03.gTilde i / 16) * logPlus A S +
      ((i : ℝ) * |S03.gTilde i - 2 * S03.f i| / 16 + 3 / 8 * (√(i : ℝ) * S03.f i)) / S -
      A / 8 * (if S ≤ i then S03.f i else 0) := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := by linarith
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hf := h.pos i
  have hg := h.gpos i
  have hlS : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  set a := |S03.gTilde i - 2 * S03.f i| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hga : S03.gTilde i ≤ 2 * S03.f i + a := by have := le_abs_self (S03.gTilde i - 2 * S03.f i); linarith
  have hl0 : 0 ≤ Real.log (1 + i / S) := Real.log_nonneg (by linarith [div_nonneg hi hS0.le])
  have hl1 : Real.log (1 + i / S) ≤ i / S := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (i : ℝ) / S by positivity); linarith
  -- the face
  have hface : S03.gTilde i / 16 * (if 1 ≤ i then logPlus A (S + i - 2) else 0) ≤
      S03.gTilde i / 16 * logPlus A S + S03.f i / 8 * Real.log (1 + i / S) + i * a / 16 / S := by
    have hr : 0 ≤ i * a / 16 / S := by positivity
    have hm : 0 ≤ S03.f i / 8 * Real.log (1 + i / S) := by positivity
    have hp : 0 ≤ logPlus A S := add_nonneg hlS hA
    split_ifs with h1
    · by_cases h2 : i = 1
      · have : logPlus A (S + i - 2) ≤ logPlus A S := by
          unfold logPlus
          have : Real.log ((S + i - 2 : ℕ) : ℝ) ≤ Real.log S := by
            refine Real.log_le_log ?_ ?_
            · exact_mod_cast (show 0 < S + i - 2 by omega)
            · exact_mod_cast (show S + i - 2 ≤ S by omega)
          linarith
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ S03.gTilde i / 16 by positivity)
        linarith
      · have h3 : logPlus A (S + i - 2) ≤ logPlus A S + Real.log (1 + i / S) := by
          unfold logPlus
          have e : Real.log S + Real.log (1 + i / S) = Real.log (S + i) := by
            rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
          have : Real.log ((S + i - 2 : ℕ) : ℝ) ≤ Real.log (S + i) := by
            refine Real.log_le_log ?_ ?_
            · exact_mod_cast (show 0 < S + i - 2 by omega)
            · exact_mod_cast (show S + i - 2 ≤ S + i by omega)
          linarith
        calc S03.gTilde i / 16 * logPlus A (S + i - 2)
            ≤ S03.gTilde i / 16 * (logPlus A S + Real.log (1 + i / S)) := by gcongr
          _ = S03.gTilde i / 16 * logPlus A S + S03.gTilde i / 16 * Real.log (1 + i / S) := by ring
          _ ≤ S03.gTilde i / 16 * logPlus A S + (2 * S03.f i + a) / 16 * Real.log (1 + i / S) := by gcongr
          _ = S03.gTilde i / 16 * logPlus A S + S03.f i / 8 * Real.log (1 + i / S) +
              a / 16 * Real.log (1 + i / S) := by ring
          _ ≤ S03.gTilde i / 16 * logPlus A S + S03.f i / 8 * Real.log (1 + i / S) + a / 16 * (i / S) := by gcongr
          _ = _ := by ring
    · have := mul_nonneg (show 0 ≤ S03.gTilde i / 16 by positivity) hp
      linarith
  -- the bridge
  have hbridge : S03.f i / 8 * (if i + 2 ≤ x then logPlus A (S - 2 - i) else 0) +
      S03.f i / 8 * Real.log (1 + i / S) ≤ S03.f i / 8 * logPlus A S +
        3 / 8 * (√(i : ℝ) * S03.f i) / S - A / 8 * (if S ≤ i then S03.f i else 0) := by
    have hr : 0 ≤ 3 / 8 * (√(i : ℝ) * S03.f i) / S := by positivity
    split_ifs with h1 h2 h2
    · omega
    · have hd : (0 : ℝ) < 1 - (i + 2) / S := by
        have : (i : ℝ) + 2 + 2 ≤ S := by exact_mod_cast (show i + 2 + 2 ≤ S by omega)
        rw [sub_pos, div_lt_one hS0]; linarith
      have e : ((S - 2 - i : ℕ) : ℝ) = S * (1 - (i + 2) / S) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; field_simp; push_cast; ring
      have h3 : logPlus A (S - 2 - i) + Real.log (1 + i / S) ≤ logPlus A S := by
        unfold logPlus
        rw [e, Real.log_mul hS0.ne' hd.ne']
        have h4 := Real.log_le_sub_one_of_pos hd
        have h5 : ((i : ℝ) + 2) / S = i / S + 2 / S := by ring
        have h6 : 0 < 2 / (S : ℝ) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ S03.f i / 8 by positivity)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (log_excess (i := i) hS) (show 0 ≤ S03.f i / 8 by positivity)
      have e : S03.f i / 8 * (3 * √(i : ℝ) / S) = 3 / 8 * (√(i : ℝ) * S03.f i) / S := by ring
      rw [e] at h3
      unfold logPlus; linarith
    · have h3 := mul_le_mul_of_nonneg_left (log_excess (i := i) hS) (show 0 ≤ S03.f i / 8 by positivity)
      have e : S03.f i / 8 * (3 * √(i : ℝ) / S) = 3 / 8 * (√(i : ℝ) * S03.f i) / S := by ring
      rw [e] at h3
      have := mul_nonneg (show 0 ≤ S03.f i / 8 by positivity) hA
      unfold logPlus; linarith
  have e : (i * a / 16 + 3 / 8 * (√(i : ℝ) * S03.f i)) / S =
    i * a / 16 / S + 3 / 8 * (√(i : ℝ) * S03.f i) / S := by ring
  unfold term
  rw [e]; linarith

lemma term_nonneg {C₁ C₂ : ℝ} (h : Weights C₁ C₂) {Φ : ℕ → ℝ} (hΦ : ∀ p, 0 ≤ Φ p) (S x i : ℕ) :
    0 ≤ term Φ S x i := by
  have h1 := h.pos i
  have h2 := h.gpos i
  unfold term
  refine add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_) <;>
    · split_ifs; exacts [hΦ _, le_rfl]

lemma logPlus_nonneg {A : ℝ} (hA : 0 ≤ A) (p : ℕ) : 0 ≤ logPlus A p := add_nonneg (Real.log_natCast_nonneg p) hA

/-- **`log + A` is superharmonic for the walk killed at a side.** -/
theorem drift {C₁ C₂ : ℝ} (h : Weights C₁ C₂) (hf : Summable S03.f)
    (hm : HasSum (fun i => S03.f i / 8 + S03.gTilde i / 16) (1 / 2)) :
    ∃ A, 1 ≤ A ∧ ∀ S x : ℕ, 2 ≤ S → x + 2 ≤ S →
      Summable (term (logPlus A) S x) ∧ ∑' i, term (logPlus A) S x i ≤ logPlus A S / 2 := by
  obtain ⟨c, hc, ht⟩ := h.tail hf
  have hE : Summable fun i : ℕ => (i : ℝ) * |S03.gTilde i - 2 * S03.f i| / 16 + 3 / 8 * (√(i : ℝ) * S03.f i) :=
    (h.err.div_const 16).add (h.root.mul_left _)
  set E := ∑' i : ℕ, ((i : ℝ) * |S03.gTilde i - 2 * S03.f i| / 16 + 3 / 8 * (√(i : ℝ) * S03.f i)) with hEdef
  refine ⟨max 1 (8 * E / c), le_max_left _ _, fun S x hS hx => ?_⟩
  set A := max 1 (8 * E / c)
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hs : Summable fun i => if S ≤ i then S03.f i else 0 :=
    Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [(h.pos i).le])
      (fun i => by split_ifs <;> simp [(h.pos i).le]) hf
  have hR := ((hm.mul_right (logPlus A S)).add (hE.hasSum.div_const (S : ℝ))).sub (hs.hasSum.mul_left (A / 8))
  have hle := fun i => term_le h hA (i := i) hS hx
  have hsum := Summable.of_nonneg_of_le (term_nonneg h (logPlus_nonneg hA) S x) hle hR.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hR.summable).trans ?_⟩
  rw [hR.tsum_eq]
  have h1 := ht S (by omega)
  have h2 : 8 * E ≤ A * c := (div_le_iff₀ hc).1 (le_max_right _ _)
  have h3 : E / S ≤ A / 8 * (c / S) := by
    rw [div_le_iff₀ hS0]; field_simp; linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A / 8 by positivity)
  linarith

/-- The mass which is left after one step. -/
theorem loss {C₁ C₂ : ℝ} (h : Weights C₁ C₂) (hf : Summable S03.f)
    (hm : HasSum (fun i => S03.f i / 8 + S03.gTilde i / 16) (1 / 2)) :
    ∃ c, 0 < c ∧ ∀ S x : ℕ, 2 ≤ S → x + 2 ≤ S →
      Summable (term (fun _ => 1) S x) ∧ ∑' i, term (fun _ => 1) S x i ≤ 1 / 2 - c / S := by
  obtain ⟨c, hc, ht⟩ := h.tail hf
  refine ⟨c / 8, by positivity, fun S x hS hx => ?_⟩
  have hs : Summable fun i => if S ≤ i then S03.f i else 0 :=
    Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [(h.pos i).le])
      (fun i => by split_ifs <;> simp [(h.pos i).le]) hf
  have hR := hm.sub (hs.hasSum.mul_left (1 / 8))
  have hle : ∀ i, term (fun _ => 1) S x i ≤ S03.f i / 8 + S03.gTilde i / 16 -
      1 / 8 * (if S ≤ i then S03.f i else 0) := by
    intro i
    have h1 := h.pos i
    have h2 := h.gpos i
    unfold term
    split_ifs <;> first | omega | linarith
  have hsum := Summable.of_nonneg_of_le (term_nonneg h (fun _ => zero_le_one) S x) hle hR.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hR.summable).trans ?_⟩
  rw [hR.tsum_eq]
  have h1 := ht S (by omega)
  have e : c / 8 / (S : ℝ) = 1 / 8 * (c / S) := by ring
  linarith

end CriticalFK.P483
