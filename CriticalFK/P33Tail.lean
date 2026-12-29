import CriticalFK.P33Words

/-! Truncated moments of one step: tail mass, second moment and drift. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

attribute [local instance] fintypeSide

lemma LogTail.integral_move (h : LogTail w) (f : F14.Side → ℤ → ℝ) {C : ℝ}
    (hf : ∀ s d, |f s d| ≤ C) :
    ∫ a, f a.1 a.2 ∂moveLaw w = ∑' d, w d * f .left d + ∑' d, w d * f .right d := by
  have := h.isProbabilityMeasure_move
  have hint : Integrable (fun a : S08.RawMove => f a.1 a.2) (moveLaw w) :=
    Integrable.of_bound (C := C)
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun a => hf a.1 a.2)
  have hs : Summable (fun a : F14.Side × ℤ => (moveLaw w).real {a} • f a.1 a.2) := by
    refine Summable.of_norm_bounded (g := fun a : F14.Side × ℤ => w a.2 * C) ?_ fun a => ?_
    · refine Summable.mul_right C ?_
      exact (summable_prod_of_nonneg (fun a => h.nonneg a.2)).2
        ⟨fun _ => h.total.summable, (hasSum_fintype _).summable⟩
    · rw [measureReal_def, moveLaw_singleton, ENNReal.toReal_ofReal (h.nonneg _), norm_smul,
        Real.norm_of_nonneg (h.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hf a.1 a.2) (h.nonneg _)
  rw [integral_countable hint]
  change ∑' a : F14.Side × ℤ, _ = _
  rw [hs.tsum_prod' (fun s => hs.comp_injective (Prod.mk_right_injective s)), tsum_fintype, sum_side]
  congr 1 <;> refine tsum_congr fun d => ?_ <;>
    rw [measureReal_def, moveLaw_singleton, ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

/-- `Σ w_d min((θ d)²,1) = O(θ log(1/θ))`. -/
lemma LogTail.sum_min_le (h : LogTail w) : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
    ∑' d : ℤ, w d * min ((θ * d) ^ 2) 1 ≤ 40 * (θ * Real.log (1 / θ)) := by
  obtain ⟨θ₁, h1, H1⟩ := small_weight_sum (r := fun k => (w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k)
    (g := fun θ k => min ((θ * k) ^ 2) 1) (fun η hη => by
      obtain ⟨N, hN⟩ := tail_close h.right (half_pos hη)
      obtain ⟨M, hM⟩ := tail_close h.left (half_pos hη)
      refine ⟨max N M, fun k hk => ?_⟩
      have a1 := hN k (le_of_max_le_left hk)
      have a2 := hM k (le_of_max_le_right hk)
      calc _ = |(w k - ell k / Real.pi ^ 2) + (w (-(k : ℤ)) - ell k / Real.pi ^ 2)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith))
    (fun θ k _ => by
      have : 0 ≤ min ((θ * k) ^ 2) 1 := le_min (by positivity) zero_le_one
      rw [abs_of_nonneg this]; linarith) one_pos
  refine ⟨min θ₁ (Real.exp (-1)), by positivity, fun θ h0 hθ => ?_⟩
  obtain ⟨s1, b1⟩ := H1 θ h0 (hθ.trans (min_le_left _ _))
  obtain ⟨s2, b2⟩ := sum_ell_min_le h0 (hθ.trans (min_le_right _ _))
  have hs : Summable (fun d : ℤ => w d * min ((θ * d) ^ 2) 1) := by
    refine h.total.summable.of_nonneg_of_le (fun d => ?_) fun d => ?_
    · exact mul_nonneg (h.nonneg d) (le_min (by positivity) zero_le_one)
    · exact mul_le_of_le_one_right (h.nonneg d) (min_le_right _ _)
  have e := (hs.hasSum.nat_add_neg).tsum_eq
  simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_le_one, min_eq_left, add_zero] at e
  rw [← e]
  have e2 : ∀ k : ℕ, w k * min ((θ * ((k : ℤ) : ℝ)) ^ 2) 1 +
      w (-(k : ℤ)) * min ((θ * ((-(k : ℤ) : ℤ) : ℝ)) ^ 2) 1 =
      2 / Real.pi ^ 2 * (ell k * min ((θ * k) ^ 2) 1) +
        ((w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k) * min ((θ * k) ^ 2) 1 := by
    intro k
    push_cast
    rw [show (θ * -(k : ℝ)) ^ 2 = (θ * k) ^ 2 by ring]
    ring
  rw [tsum_congr e2, (s2.mul_left _).tsum_add s1, tsum_mul_left]
  have h3 : 2 / Real.pi ^ 2 ≤ 2 :=
    div_le_self (by norm_num) (by nlinarith [Real.two_le_pi])
  have h4 : 0 ≤ ∑' k : ℕ, ell k * min ((θ * k) ^ 2) 1 :=
    tsum_nonneg fun k => mul_nonneg (ell_nonneg k) (le_min (by positivity) zero_le_one)
  have h5 := (le_abs_self _).trans b1
  have h6 := mul_le_mul_of_nonneg_right h3 h4
  have h7 : 0 ≤ θ * Real.log (1 / θ) := by linarith
  linarith

/-- The truncated increment on the side `s`. -/
def trunc (P : ℝ) (s : F14.Side) (a : S08.RawMove) : ℝ :=
  if a.1 = s ∧ |(a.2 : ℝ)| ≤ P then a.2 else 0

/-- The capped square of one step. -/
def cap (P : ℝ) (a : S08.RawMove) : ℝ := min (((a.2 : ℝ) / P) ^ 2) 1

lemma cap_nonneg (P : ℝ) (a : S08.RawMove) : 0 ≤ cap P a := le_min (by positivity) zero_le_one

lemma trunc_abs {P : ℝ} (hP : 0 < P) (s : F14.Side) (a : S08.RawMove) : |trunc P s a| ≤ P := by
  unfold trunc
  split_ifs with h
  · exact h.2
  · simpa using hP.le

lemma trunc_sq {P : ℝ} (hP : 0 < P) (s : F14.Side) (a : S08.RawMove) :
    trunc P s a ^ 2 ≤ P ^ 2 * cap P a := by
  unfold trunc
  split_ifs with h
  · unfold cap
    have h1 : ((a.2 : ℝ) / P) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hP, div_le_one hP]; exact h.2
    rw [min_eq_left h1]; field_simp; rfl
  · have := cap_nonneg P a
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

lemma cap_large {P : ℝ} (hP : 0 < P) {a : S08.RawMove} (h : P < |(a.2 : ℝ)|) : cap P a = 1 := by
  unfold cap
  refine min_eq_right ?_
  rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos hP, one_le_div hP]; exact h.le

lemma integrable_cap (h : LogTail w) (P : ℝ) : Integrable (cap P) (moveLaw w) := by
  have := h.isProbabilityMeasure_move
  refine Integrable.of_bound (C := 1) (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (cap_nonneg P a)]; exact min_le_right _ _

lemma LogTail.integral_cap_le (h : LogTail w) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
    ∫ a, cap P a ∂moveLaw w ≤ 80 * (Real.log P / P) := by
  obtain ⟨θ₀, h0, H⟩ := h.sum_min_le
  refine ⟨1 / θ₀, fun P hP h1 => ?_⟩
  have hP0 : 0 < P := by linarith
  have h2 : 1 / P ≤ θ₀ := by
    rw [div_le_iff₀ hP0]; rw [ge_iff_le, div_le_iff₀ h0] at hP; linarith
  have h3 := H (1 / P) (by positivity) h2
  have e := h.integral_move (fun _ d => min (((d : ℝ) / P) ^ 2) 1) (C := 1) (fun _ d => by
    rw [abs_of_nonneg (le_min (by positivity) zero_le_one)]; exact min_le_right _ _)
  have e2 : ∑' d : ℤ, w d * min (((d : ℝ) / P) ^ 2) 1 = ∑' d : ℤ, w d * min ((1 / P * d) ^ 2) 1 :=
    tsum_congr fun d => by rw [show (d : ℝ) / P = 1 / P * d by ring]
  unfold cap
  rw [e, e2]
  rw [one_div_one_div] at h3
  have : 1 / P * Real.log P = Real.log P / P := by ring
  rw [this] at h3; linarith

/-- The truncated mean of one step is bounded. -/
lemma LogTail.trunc_mean (h : LogTail w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 0 < P → ∀ s,
    |∫ a, trunc P s a ∂moveLaw w| ≤ C := by
  obtain ⟨C, hC⟩ := h.drift
  refine ⟨C, (abs_nonneg _).trans (hC 0), fun P hP s => ?_⟩
  have e := h.integral_move (fun r d => trunc P s (r, d)) (C := P) (fun r d => trunc_abs hP s (r, d))
  have e3 : ∫ a, trunc P s a ∂moveLaw w = ∑' d : ℤ, w d * (if |(d : ℝ)| ≤ P then (d : ℝ) else 0) := by
    change ∫ a : S08.RawMove, trunc P s (a.1, a.2) ∂moveLaw w = _
    rw [e]
    cases s <;> simp [trunc]
  have e4 : ∑' d : ℤ, w d * (if |(d : ℝ)| ≤ P then (d : ℝ) else 0) =
      ∑ d ∈ Finset.Icc (-(⌊P⌋₊ : ℤ)) (⌊P⌋₊ : ℤ), (d : ℝ) * w d := by
    have hm : ∀ d : ℤ, d ∈ Finset.Icc (-(⌊P⌋₊ : ℤ)) (⌊P⌋₊ : ℤ) ↔ |(d : ℝ)| ≤ P := by
      intro d
      rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Nat.cast_le, Nat.le_floor_iff hP.le,
        Nat.cast_natAbs, Int.cast_abs]
    rw [tsum_eq_sum (s := Finset.Icc (-(⌊P⌋₊ : ℤ)) (⌊P⌋₊ : ℤ))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [ite_eq_left ((hm d).1 hd), mul_comm]
    · intro d hd
      rw [ite_eq_right (fun h => hd ((hm d).2 h)), mul_zero]
  rw [e3, e4]; exact hC _

end CriticalFK.P33
