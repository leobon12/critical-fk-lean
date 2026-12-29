import CriticalFK.P1062Asym

/-! P1062: the function `1 / perimeter` loses at least `log S / S ^ 2` in one step, for large `S`. -/
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace CriticalFK.P1062
open P483

def inv (p : ℕ) : ℝ := 1 / (p : ℝ)
lemma inv_nonneg (p : ℕ) : 0 ≤ inv p := by unfold inv; positivity

/-- Gain of the two moves of size `i`. -/
def gain (R i : ℕ) : ℝ := 1 / ((R : ℝ) + i) + 1 / ((R : ℝ) - i)

/-- Errors of lower order. -/
def err (i : ℕ) : ℝ := S03.f i + ((i : ℝ) + 2) * |S03.gTilde i - 2 * S03.f i|

lemma summable_err : Summable err := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  have hg : Summable S03.gTilde := by
    have h := (mass_half.summable.sub (summable_f.div_const 8)).mul_left 16
    refine h.congr fun i => ?_
    ring
  have h1 : Summable fun i => |S03.gTilde i - 2 * S03.f i| := (hg.sub (summable_f.mul_left 2)).abs
  refine (summable_f.add (hw.err.add (h1.mul_left 2))).congr fun i => ?_
  unfold err; ring

/-- The middle part of the bound of one term. -/
def mid (R x T i : ℕ) : ℝ :=
  9 / 8 * (if i ∈ Finset.Ico 1 (x - 1) then gain R i else 0) -
    7 / 8 * (if i ∈ Finset.Ico (max (x - 1) T) (16 * R + 1) then cost R i else 0)

lemma cost_nonneg {R i : ℕ} (hi : 1 ≤ i) : 0 ≤ cost R i := by
  have h0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 1 / ((R : ℝ) + i) ≤ 1 / i :=
    one_div_le_one_div_of_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have h2 : 0 ≤ (R : ℝ) / (i : ℝ) ^ 2 := by positivity
  unfold cost; linarith

/-- The main comparison, for `i ≥ 1`. -/
lemma main_le {S R x T i : ℕ} (hx : x ≤ R) (hR : 1 ≤ R) (hS : S = R + 2) (hi : 1 ≤ i)
    (hup : ∀ i : ℕ, i ≤ S → S03.f i * (i : ℝ) ^ 2 ≤ 9 / 8 * L S)
    (hlow : ∀ i : ℕ, T ≤ i → 7 / 8 * L S ≤ S03.f i * (i : ℝ) ^ 2) :
    S03.f i * ((if i + 2 ≤ x then 1 / ((R : ℝ) - i) else 0) + 1 / ((R : ℝ) + i) - 2 / R) ≤
      L S / (R : ℝ) ^ 2 * mid R x T i := by
  have hf := (P161.f_pos recursion i).le
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold mid
  by_cases h : i + 2 ≤ x
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_Ico.2 ⟨hi, by omega⟩),
      ite_eq_right (by rw [Finset.mem_Ico]; omega)]
    have h1 : (i : ℝ) + 2 ≤ R := by exact_mod_cast h.trans hx
    have h2 : (0 : ℝ) < R - i := by linarith
    have hg : 0 ≤ gain R i := by unfold gain; positivity
    have e : 1 / ((R : ℝ) - i) + 1 / ((R : ℝ) + i) - 2 / R = (i : ℝ) ^ 2 / (R : ℝ) ^ 2 * gain R i := by
      unfold gain; field_simp; ring
    rw [e]
    calc S03.f i * ((i : ℝ) ^ 2 / (R : ℝ) ^ 2 * gain R i) = (S03.f i * (i : ℝ) ^ 2) * (gain R i / (R : ℝ) ^ 2) := by ring
      _ ≤ (9 / 8 * L S) * (gain R i / (R : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (hup i (by omega)) (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right h, ite_eq_right (show ¬ i ∈ Finset.Ico 1 (x - 1) by rw [Finset.mem_Ico]; omega)]
    have hc := cost_nonneg (R := R) hi
    have e : 0 + 1 / ((R : ℝ) + i) - 2 / R = -((i : ℝ) ^ 2 / (R : ℝ) ^ 2 * cost R i) := by
      unfold cost; field_simp; ring
    rw [e]
    split_ifs with h3
    · rw [Finset.mem_Ico] at h3
      have h4 := hlow i (by omega)
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ cost R i / (R : ℝ) ^ 2 by positivity)
      calc _ = -((S03.f i * (i : ℝ) ^ 2) * (cost R i / (R : ℝ) ^ 2)) := by ring
        _ ≤ -(7 / 8 * L S * (cost R i / (R : ℝ) ^ 2)) := neg_le_neg h5
        _ = _ := by ring
    · have : 0 ≤ S03.f i * ((i : ℝ) ^ 2 / (R : ℝ) ^ 2 * cost R i) := by positivity
      simp only [mul_zero, sub_zero]; linarith

lemma term_inv_le {S R x T i : ℕ} (hx : x ≤ R) (hR : 1 ≤ R) (hS : S = R + 2) (hT : 1 ≤ T) (hL : 0 ≤ L S)
    (hup : ∀ i : ℕ, i ≤ S → S03.f i * (i : ℝ) ^ 2 ≤ 9 / 8 * L S)
    (hlow : ∀ i : ℕ, T ≤ i → 7 / 8 * L S ≤ S03.f i * (i : ℝ) ^ 2) :
    term inv S x i ≤ (S03.f i / 8 + S03.gTilde i / 16) * (1 / S) + err i / (R : ℝ) ^ 2 +
      L S / (8 * (R : ℝ) ^ 2) * mid R x T i := by
  have hf := (P161.f_pos recursion i).le
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hS' : (S : ℝ) = R + 2 := by exact_mod_cast hS
  have hd : 1 / (R : ℝ) - 1 / S ≤ 2 / (R : ℝ) ^ 2 := by
    have : 1 / (R : ℝ) - 1 / S = 2 / (R * (R + 2)) := by rw [hS']; field_simp; ring
    rw [this]; gcongr; nlinarith
  have hfd := mul_le_mul_of_nonneg_left hd (show 0 ≤ S03.f i / 4 by positivity)
  have hB : (if i + 2 ≤ x then inv (S - 2 - i) else 0) = if i + 2 ≤ x then 1 / ((R : ℝ) - i) else 0 := by
    split_ifs with h
    · unfold inv
      rw [show S - 2 - i = R - i by omega, Nat.cast_sub (by omega)]
    · rfl
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · subst h0
    have hm : mid R x T 0 = 0 := by
      unfold mid
      rw [ite_eq_right (by simp), ite_eq_right (by rw [Finset.mem_Ico]; omega)]; simp
    have hb : (if 0 + 2 ≤ x then 1 / ((R : ℝ) - (0 : ℕ)) else 0) ≤ 1 / R := by
      split_ifs
      · simp
      · positivity
    unfold term
    rw [hB, hm, gTilde_zero]
    have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ S03.f 0 / 8 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ S03.f 0 / 8 by positivity)
    have h3 : err 0 / (R : ℝ) ^ 2 = 5 / 2 * (S03.f 0 * (2 / (R : ℝ) ^ 2)) := by
      unfold err; rw [gTilde_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
    have h4 : 0 ≤ S03.f 0 * (2 / (R : ℝ) ^ 2) := by positivity
    rw [h3]
    simp only [mul_zero, zero_div, add_zero]
    linarith
  · have hF : (if 1 ≤ i then inv (S + i - 2) else 0) = 1 / ((R : ℝ) + i) := by
      rw [ite_eq_left (show 1 ≤ i from hi)]; unfold inv
      rw [show S + i - 2 = R + i by omega]; push_cast; rfl
    have hm := main_le hx hR hS hi hup hlow
    have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hdiff : |1 / ((R : ℝ) + i) - 1 / S| ≤ ((i : ℝ) + 2) / (R : ℝ) ^ 2 := by
      have e : 1 / ((R : ℝ) + i) - 1 / S = (2 - i) / ((R + i) * (R + 2)) := by rw [hS']; field_simp; ring
      rw [e, abs_div, abs_of_pos (show (0 : ℝ) < (R + i) * (R + 2) by positivity)]
      gcongr
      · rw [abs_le]; constructor <;> linarith
      · nlinarith
    have hg : (S03.gTilde i - 2 * S03.f i) * (1 / ((R : ℝ) + i) - 1 / S) ≤
        |S03.gTilde i - 2 * S03.f i| * (((i : ℝ) + 2) / (R : ℝ) ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    have hn : 0 ≤ |S03.gTilde i - 2 * S03.f i| * (((i : ℝ) + 2) / (R : ℝ) ^ 2) := by positivity
    have hn2 : 0 ≤ S03.f i * (2 / (R : ℝ) ^ 2) := by positivity
    have e1 : err i / (R : ℝ) ^ 2 = 1 / 2 * (S03.f i * (2 / (R : ℝ) ^ 2)) +
        |S03.gTilde i - 2 * S03.f i| * (((i : ℝ) + 2) / (R : ℝ) ^ 2) := by unfold err; ring
    have e2 : L S / (8 * (R : ℝ) ^ 2) * mid R x T i = 1 / 8 * (L S / (R : ℝ) ^ 2 * mid R x T i) := by
      field_simp
    unfold term
    rw [hB, hF, e1, e2]
    generalize (if i + 2 ≤ x then 1 / ((R : ℝ) - i) else 0) = B at *
    have e3 : S03.f i / 8 * B + S03.gTilde i / 16 * (1 / ((R : ℝ) + i)) =
        (S03.f i / 8 + S03.gTilde i / 16) * (1 / S) + 1 / 16 * ((S03.gTilde i - 2 * S03.f i) *
          (1 / ((R : ℝ) + i) - 1 / S)) + S03.f i / 4 * (1 / (R : ℝ) - 1 / S) +
          1 / 8 * (S03.f i * (B + 1 / ((R : ℝ) + i) - 2 / R)) := by ring
    rw [e3]
    linarith

lemma sum_mid {R x y T : ℕ} (hxy : x + y = R) :
    HasSum (mid R x T) (9 / 8 * (∑ i ∈ Finset.Ico 1 (x - 1), gain R i) -
      7 / 8 * ∑ i ∈ Finset.Ico (max (x - 1) T) (16 * R + 1), cost R i) ∧
    ∑ i ∈ Finset.Ico 1 (x - 1), gain R i ≤ H (R + x) - H y := by
  have h : ∀ (s : Finset ℕ) (g : ℕ → ℝ), HasSum (fun i => if i ∈ s then g i else 0) (∑ i ∈ s, g i) := by
    intro s g
    have h1 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := s) (f := fun i => if i ∈ s then g i else 0)
      (fun i hi => ite_eq_right hi)
    rwa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at h1
  refine ⟨((h _ _).mul_left _).sub ((h _ _).mul_left _), ?_⟩
  unfold gain
  rw [Finset.sum_add_distrib]
  have h1 := sum_up R x
  have h2 := sum_down (show x ≤ R by omega)
  rw [show R - x = y by omega] at h2
  linarith

/-- **The loss of `1 / perimeter`.** -/
theorem loss_inv : ∀ᶠ S : ℕ in atTop, ∀ x y : ℕ, x + y + 2 = S →
    Summable (term inv S x) ∧ Summable (term inv S y) ∧
      ∑' i, term inv S x i + ∑' i, term inv S y i ≤ 1 / S - L S / (16 * (S : ℝ) ^ 2) := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  set E := ∑' i, err i with hE
  filter_upwards [weight_uniform, cut_small, L_atTop.eventually_ge_atTop (32 * |E|), eventually_ge_atTop 4]
    with S h1 h2 h3 h4 x y hxy
  obtain ⟨R, hS⟩ : ∃ R, S = R + 2 := ⟨S - 2, by omega⟩
  have hL : 0 ≤ L S := le_trans (by positivity) h3
  have hR : 1 ≤ R := by omega
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hS' : (S : ℝ) = R + 2 := by exact_mod_cast hS
  have hlow : ∀ i : ℕ, cut S ≤ i → 7 / 8 * L S ≤ S03.f i * (i : ℝ) ^ 2 := fun i hi => h1.2 i (Nat.ceil_le.1 hi)
  have one : ∀ x y : ℕ, x + y = R → Summable (term inv S x) ∧ ∑' i, term inv S x i ≤
      1 / 2 * (1 / S) + E / (R : ℝ) ^ 2 + L S / (8 * (R : ℝ) ^ 2) * (9 / 8 * (H (R + x) - H y) -
        7 / 8 * ∑ i ∈ Finset.Ico (max (x - 1) (cut S)) (16 * R + 1), cost R i) := by
    intro x y h
    obtain ⟨m1, m2⟩ := sum_mid (T := cut S) h
    have hs := ((mass_half.mul_right (1 / (S : ℝ))).add (summable_err.hasSum.div_const ((R : ℝ) ^ 2))).add
      (m1.mul_left (L S / (8 * (R : ℝ) ^ 2)))
    have hle := fun i => term_inv_le (i := i) (show x ≤ R by omega) hR hS h2.1 hL h1.1 hlow
    have hsum := Summable.of_nonneg_of_le (term_nonneg hw inv_nonneg S x) hle hs.summable
    refine ⟨hsum, (hsum.tsum_le_tsum hle hs.summable).trans ?_⟩
    rw [hs.tsum_eq]
    gcongr
  obtain ⟨s1, t1⟩ := one x y (by omega)
  obtain ⟨s2, t2⟩ := one y x (by omega)
  refine ⟨s1, s2, (add_le_add t1 t2).trans ?_⟩
  have b1 := side (show x ≤ R by omega) h2.1 (h2.2 R hS)
  have b2 := side (show y ≤ R by omega) h2.1 (h2.2 R hS)
  set N1 := ∑ i ∈ Finset.Ico (max (x - 1) (cut S)) (16 * R + 1), cost R i
  set N2 := ∑ i ∈ Finset.Ico (max (y - 1) (cut S)) (16 * R + 1), cost R i
  have hk : 0 ≤ L S / (8 * (R : ℝ) ^ 2) := by positivity
  have b3 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) hk
  have b4 : E / (R : ℝ) ^ 2 ≤ L S / 32 / (R : ℝ) ^ 2 := by
    gcongr; linarith [le_abs_self E]
  have b5 : L S / (16 * (S : ℝ) ^ 2) ≤ L S / (16 * (R : ℝ) ^ 2) := by
    gcongr; linarith
  have e1 : L S / 32 / (R : ℝ) ^ 2 = 1 / 2 * (L S / (16 * (R : ℝ) ^ 2)) := by ring
  have e2 : L S / (8 * (R : ℝ) ^ 2) = 2 * (L S / (16 * (R : ℝ) ^ 2)) := by ring
  rw [e1] at b4
  rw [e2] at b3 ⊢
  linarith

end CriticalFK.P1062
