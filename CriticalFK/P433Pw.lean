import CriticalFK.P433Bead
import CriticalFK.P433Neg

/-! P433, part V: pointwise estimates with small powers. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P433

theorem rpow_neg_small {x : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : x ^ (-p) ≤ 1 + x ^ (-q) := by
  rcases le_total x 1 with h1 | h1
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 (neg_le_neg h)).trans le_add_self
  · refine le_trans ?_ (le_self_add (a := (1 : ℝ≥0∞)))
    rw [ENNReal.rpow_neg]
    rcases hp.eq_or_lt with h2 | h2
    · rw [← h2]; simp
    · exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow h1 h2)

theorem mul3 (a b c : ℝ≥0∞) : a * b * c ≤ a ^ (3 : ℝ) + b ^ (3 : ℝ) + c ^ (3 : ℝ) := by
  have h : ∀ t : ℝ≥0∞, t * t * t = t ^ (3 : ℝ) := fun t => by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; ring
  have m1 : ∀ m, a ≤ m → b ≤ m → c ≤ m → a * b * c ≤ m ^ (3 : ℝ) := fun m ha hb hc => (mul_le_mul' (mul_le_mul' ha hb) hc).trans (h m).le
  rcases le_total a b with h1 | h1
  · rcases le_total b c with h2 | h2
    · exact (m1 c (h1.trans h2) h2 le_rfl).trans le_add_self
    · exact (m1 b h1 le_rfl h2).trans (le_add_self.trans le_self_add)
  · rcases le_total a c with h2 | h2
    · exact (m1 c h2 (h1.trans h2) le_rfl).trans le_add_self
    · exact (m1 a le_rfl h1 h2).trans (le_self_add.trans le_self_add)

/-- The bound by all moments. -/
def VV (q₀ : ℝ) (X W N J DD : ℝ≥0∞) : ℝ≥0∞ := 1 + X ^ (-2 : ℝ) + X ^ q₀ + DD + N ^ q₀ + W ^ q₀ + J ^ (-1 : ℝ)

/-- The exponential moments of `D`. -/
def ED (D : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp D) + ENNReal.ofReal (Real.exp (-D))

theorem ed_le {D t c : ℝ} (ht : |t| ≤ 1) (hc : |c| ≤ 3) : ENNReal.ofReal (Real.exp (t * (D + c))) ≤ ENNReal.ofReal (Real.exp 3) * ED D := by
  have h1 : t * (D + c) ≤ |D| + 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h2 := abs_add_le D c
    nlinarith [abs_nonneg t, abs_nonneg (D + c)]
  have h3 : Real.exp |D| ≤ Real.exp D + Real.exp (-D) := by
    rcases abs_cases D with h | h <;> rw [h.1] <;> linarith [Real.exp_pos D, Real.exp_pos (-D)]
  unfold ED
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 h1).trans ?_)
  rw [Real.exp_add, mul_comm]; gcongr

section
variable {q₀ q s D c η : ℝ} {X W N J : ℝ≥0∞}

theorem VV_mem : 1 ≤ VV q₀ X W N J (ED D) ∧ 1 + X ^ (-2 : ℝ) + X ^ q₀ ≤ VV q₀ X W N J (ED D) ∧ ED D ≤ VV q₀ X W N J (ED D) ∧
    1 + N ^ q₀ ≤ VV q₀ X W N J (ED D) ∧ 1 + W ^ q₀ ≤ VV q₀ X W N J (ED D) ∧ 1 + J ^ (-1 : ℝ) ≤ VV q₀ X W N J (ED D) := by
  unfold VV
  generalize X ^ (-2 : ℝ) = x₁; generalize X ^ q₀ = x₂; generalize ED D = x₃; generalize N ^ q₀ = x₄; generalize W ^ q₀ = x₅
  generalize J ^ (-1 : ℝ) = x₆
  have e : ∀ {u v w : ℝ≥0∞}, w = u + v → u ≤ w := fun h => h ▸ le_self_add
  exact ⟨e (v := x₁ + x₂ + x₃ + x₄ + x₅ + x₆) (by ring), e (v := x₃ + x₄ + x₅ + x₆) (by ring), e (v := 1 + x₁ + x₂ + x₄ + x₅ + x₆) (by ring),
    e (v := x₁ + x₂ + x₃ + x₅ + x₆) (by ring), e (v := x₁ + x₂ + x₃ + x₄ + x₆) (by ring), e (v := x₁ + x₂ + x₃ + x₄ + x₅) (by ring)⟩

theorem sum3 {a b d V : ℝ≥0∞} (ha : a ≤ V) (hb : b ≤ ENNReal.ofReal (Real.exp 3) * V) (hd : d ≤ V) : a + b + d ≤ ENNReal.ofReal (3 * Real.exp 3) * V := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 3) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by norm_num))
  have h2 : V ≤ ENNReal.ofReal (Real.exp 3) * V := le_mul_of_one_le_left' h1
  refine (add_le_add (add_le_add (ha.trans h2) hb) (hd.trans h2)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 3 = 3 by norm_num]; ring

theorem T_pow (t : ℝ) : ENNReal.ofReal (Real.exp (η / 2 * (D + c))) ^ t = ENNReal.ofReal (Real.exp (t * (η / 2) * (D + c))) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring

theorem T_ne : ENNReal.ofReal (Real.exp (η / 2 * (D + c))) ≠ 0 ∧ ENNReal.ofReal (Real.exp (η / 2 * (D + c))) ≠ ⊤ :=
  ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩

theorem pw_up (hX : X ≠ 0) (hXt : X ≠ ⊤) (hη : η ∈ Icc (0 : ℝ) 2) (hc : |c| ≤ 3) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hq : 0 < q) (hq1 : q ≤ 1 / 9) (hq0 : 3 * q ≤ q₀) :
    X ^ (-s) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * W) ^ q ≤ ENNReal.ofReal (3 * Real.exp 3) * VV q₀ X W N J (ED D) := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := VV_mem (q₀ := q₀) (X := X) (W := W) (N := N) (J := J) (D := D)
  have e : X ^ (-s) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * W) ^ q =
      X ^ (-(s + q)) * ENNReal.ofReal (Real.exp (η / 2 * (D + c))) ^ q * W ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      neg_add, ENNReal.rpow_add _ _ hX hXt]
    ring
  rw [e]
  refine (mul3 _ _ _).trans (sum3 ?_ ?_ ?_)
  · rw [← ENNReal.rpow_mul, show -(s + q) * 3 = -(3 * (s + q)) by ring]
    exact (rpow_neg_small (by linarith [hs.1]) (by linarith [hs.2])).trans (le_self_add.trans v2)
  · rw [← ENNReal.rpow_mul, T_pow]
    refine (ed_le ?_ hc).trans (by gcongr)
    rw [abs_of_nonneg (by have := hη.1; positivity)]; nlinarith [hη.1, hη.2]
  · rw [← ENNReal.rpow_mul]
    exact (rpow_small (by positivity) (by linarith)).trans v5

theorem pw_far (hX : X ≠ 0) (hXt : X ≠ ⊤) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hq : 0 < q) (hq1 : q ≤ 1 / 9) (hq0 : 3 * q ≤ q₀) :
    X ^ (-s) * (X⁻¹ * N) ^ q ≤ ENNReal.ofReal (3 * Real.exp 3) * VV q₀ X W N J (ED D) := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := VV_mem (q₀ := q₀) (X := X) (W := W) (N := N) (J := J) (D := D)
  have e : X ^ (-s) * (X⁻¹ * N) ^ q = X ^ (-(s + q)) * 1 * N ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_add, ENNReal.rpow_add _ _ hX hXt]
    ring
  rw [e]
  refine (mul3 _ _ _).trans (sum3 ?_ ?_ ?_)
  · rw [← ENNReal.rpow_mul, show -(s + q) * 3 = -(3 * (s + q)) by ring]
    exact (rpow_neg_small (by linarith [hs.1]) (by linarith [hs.2])).trans (le_self_add.trans v2)
  · rw [ENNReal.one_rpow]
    exact v1.trans (le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by norm_num))))
  · rw [← ENNReal.rpow_mul]
    exact (rpow_small (by positivity) (by linarith)).trans v4

theorem inv_split {A B : ℝ≥0∞} (h0 : A ≠ 0) (ht : A ≠ ⊤) (hq : 0 < q) : (A * B) ^ (-q) = A ^ (-q) * B ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_inv, ENNReal.rpow_neg, ENNReal.rpow_neg]
  · exact Or.inl (by simp [h0, ht, hq.le])
  · exact Or.inl (ENNReal.rpow_ne_top_of_nonneg hq.le ht)

theorem pw_low (hX : X ≠ 0) (hXt : X ≠ ⊤) (hη : η ∈ Icc (0 : ℝ) 2) (hc : |c| ≤ 3) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hq : 0 < q) (hq1 : q ≤ 1 / 9) (hq0 : 3 * q ≤ q₀) :
    X ^ (-s) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * J) ^ (-q) ≤ ENNReal.ofReal (3 * Real.exp 3) * VV q₀ X W N J (ED D) := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := VV_mem (q₀ := q₀) (X := X) (W := W) (N := N) (J := J) (D := D)
  have hT := T_ne (η := η) (D := D) (c := c)
  have e : X ^ (-s) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * J) ^ (-q) =
      X ^ (-s + q) * ENNReal.ofReal (Real.exp (η / 2 * (D + c))) ^ (-q) * J ^ (-q) := by
    rw [inv_split (mul_ne_zero hT.1 (ENNReal.inv_ne_zero.2 hXt)) (ENNReal.mul_ne_top hT.2 (ENNReal.inv_ne_top.2 hX)) hq, inv_split hT.1 hT.2 hq,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg, ENNReal.rpow_add _ _ hX hXt]
    ring
  rw [e]
  refine (mul3 _ _ _).trans (sum3 ?_ ?_ ?_)
  · rw [← ENNReal.rpow_mul]
    refine le_trans ?_ v2
    rcases le_total s q with h | h
    · exact (rpow_small (q := q₀) (by linarith) (by linarith [hs.1])).trans (by rw [add_right_comm]; exact le_self_add)
    · rw [show (-s + q) * 3 = -(3 * (s - q)) by ring]
      exact (rpow_neg_small (q := 2) (by linarith) (by linarith [hs.2])).trans le_self_add
  · rw [← ENNReal.rpow_mul, T_pow]
    refine (ed_le ?_ hc).trans (by gcongr)
    rw [abs_le]; constructor <;> nlinarith [hη.1, hη.2]
  · rw [← ENNReal.rpow_mul, show -q * 3 = -(3 * q) by ring]
    exact (rpow_neg_small (by positivity) (by linarith)).trans v6

/-- **The estimate in the height.** -/
theorem pw_main (hX : X ≠ 0) (hXt : X ≠ ⊤) (hη : η ∈ Icc (1 : ℝ) 2) (hc : |c| ≤ 3) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hq : 0 < q) (hq1 : q ≤ 1 / 9) (hq0 : 3 * q ≤ q₀)
    {R F S : ℝ≥0∞} {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hF : F ≤ S) (hF0 : F ≠ 0 → ENNReal.ofReal δ ≤ R ∧ R ≤ ENNReal.ofReal δ⁻¹)
    (h1 : R ≤ ENNReal.ofReal (Real.exp (η / 2 * M)) * (ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * W) + X⁻¹ * N))
    (h2 : ENNReal.ofReal (Real.exp (η / 2 * M)) * (ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹ * J) ≤ ENNReal.ofReal (Real.exp 1) * R) :
    X ^ (-s) * F ≤ S * ENNReal.ofReal (δ⁻¹ * (6 * Real.exp 4)) * ENNReal.ofReal (Real.exp (-(q / 2 * |M|))) * VV q₀ X W N J (ED D) := by
  by_cases hz : F = 0
  · rw [hz, mul_zero]; exact zero_le
  obtain ⟨r1, r2⟩ := hF0 hz
  set V := VV q₀ X W N J (ED D)
  set A := ENNReal.ofReal (Real.exp (η / 2 * (D + c))) * X⁻¹
  have hδ' : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have he : ∀ {t : ℝ}, 0 ≤ t → (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp t) := fun ht => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp ht)
  have pe : ∀ t u : ℝ, ENNReal.ofReal (Real.exp t) ^ u = ENNReal.ofReal (Real.exp (u * t)) := fun t u => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
  have hδq : ENNReal.ofReal δ⁻¹ ^ q ≤ ENNReal.ofReal δ⁻¹ := by
    conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal δ⁻¹)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ') (by linarith)
  have heq : ENNReal.ofReal (Real.exp 1) ^ q ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [pe]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have e6 : ENNReal.ofReal (6 * Real.exp 4) = 2 * (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (3 * Real.exp 3)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      show (4 : ℝ) = 1 + 3 by norm_num, Real.exp_add]
    congr 1; ring
  have key : X ^ (-s) * 1 ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (-(q * (η / 2 * |M|)))) * (ENNReal.ofReal (6 * Real.exp 4) * V) := by
    rcases le_total M 0 with hM | hM
    · -- the length is not too small
      have g1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal δ⁻¹ * R) ^ q := ENNReal.one_le_rpow (by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ := by rw [← ENNReal.ofReal_mul (inv_pos.2 hδ).le, inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]
          _ ≤ _ := by gcongr) hq
      have g2 : (ENNReal.ofReal δ⁻¹ * R) ^ q ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (Real.exp (q * (η / 2 * M))) *
          (ENNReal.ofReal (Real.exp 1) * (A * W) ^ q + (X⁻¹ * N) ^ q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        refine mul_le_mul' hδq ((ENNReal.rpow_le_rpow h1 hq.le).trans ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, pe]
        refine mul_le_mul_right ((ENNReal.rpow_add_le_add_rpow _ _ hq.le (by linarith)).trans ?_) _
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        gcongr
      have a1 := pw_up (W := W) (N := N) (J := J) hX hXt ⟨by linarith [hη.1], hη.2⟩ hc hs hq hq1 hq0 (D := D)
      have a2 := pw_far (W := W) (N := N) (J := J) hX hXt hs hq hq1 hq0 (D := D)
      calc _ ≤ X ^ (-s) * _ := mul_le_mul_right (g1.trans g2) _
        _ = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (q * (η / 2 * M))) *
            (ENNReal.ofReal (Real.exp 1) * (X ^ (-s) * (A * W) ^ q) + X ^ (-s) * (X⁻¹ * N) ^ q) := by ring
        _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (q * (η / 2 * M))) *
            (ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (3 * Real.exp 3) * V) + ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (3 * Real.exp 3) * V)) := by
          exact mul_le_mul_right (add_le_add (mul_le_mul_right a1 _) (a2.trans (le_mul_of_one_le_left' (he zero_le_one)))) _
        _ = _ := by
          rw [abs_of_nonpos hM, show -(q * (η / 2 * -M)) = q * (η / 2 * M) by ring, e6]; ring
    · have g1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ * R ^ (-q) := by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal δ⁻¹ ^ q * ENNReal.ofReal δ⁻¹ ^ (-q) := by
              rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 (inv_pos.2 hδ)).ne' ENNReal.ofReal_ne_top, add_neg_cancel, ENNReal.rpow_zero]
          _ ≤ _ := mul_le_mul' hδq (by rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow r2 hq.le))
      have g2 := neg_le hq (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h2
      rw [inv_split (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hq, pe _ (-q)] at g2
      have a1 := pw_low (W := W) (N := N) (J := J) hX hXt ⟨by linarith [hη.1], hη.2⟩ hc hs hq hq1 hq0 (D := D)
      calc _ ≤ X ^ (-s) * (ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp (-q * (η / 2 * M))) * (A * J) ^ (-q)))) := by
            gcongr
            exact g1.trans (mul_le_mul_right (g2.trans (mul_le_mul_left heq _)) _)
        _ = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (-q * (η / 2 * M))) * (ENNReal.ofReal (Real.exp 1) * (X ^ (-s) * (A * J) ^ (-q))) := by ring
        _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (-q * (η / 2 * M))) * (ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (3 * Real.exp 3) * V)) := by gcongr
        _ ≤ _ := by
          rw [abs_of_nonneg hM, show -(q * (η / 2 * M)) = -q * (η / 2 * M) by ring, e6]
          exact mul_le_mul_right ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_left (by rw [two_mul]; exact le_self_add) _)) _
  calc X ^ (-s) * F ≤ X ^ (-s) * 1 * S := by rw [mul_one]; gcongr
    _ ≤ (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (-(q / 2 * |M|))) * (ENNReal.ofReal (6 * Real.exp 4) * V)) * S := by
        refine mul_le_mul_left (key.trans (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) _) _)) _
        nlinarith [mul_nonneg (mul_nonneg hq.le (abs_nonneg M)) (sub_nonneg.2 hη.1)]
    _ = _ := by rw [ENNReal.ofReal_mul (inv_pos.2 hδ).le]; ring

end

end CriticalFK.P433
