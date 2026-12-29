import CriticalFK.P442Ring

/-! U7.7a, exact part: point masses, total, mean and variance of the runs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P442
open S08 P161

lemma choose_identity (k l : ℕ) (hk : 1 ≤ k) :
    (Nat.choose (k + l) k : ℝ) / (k + l) = (Nat.choose (k + l - 1) l : ℝ) / k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (m + l) m
  have e1 : m + 1 + l = m + l + 1 := by omega
  have e2 : m + 1 + l - 1 = m + l := by omega
  have e3 : (m + l).choose l = (m + l).choose m := (Nat.choose_symm_add).symm
  rw [e2, e3, e1, div_eq_div_iff (by positivity) (by positivity)]
  have h' : ((m : ℝ) + l + 1) * ((m + l).choose m) = ((m + l + 1).choose (m + 1)) * (m + 1) := by
    exact_mod_cast h
  push_cast
  linarith

lemma ofReal_geom (a : ℕ) : (1 / 2 : ℝ≥0∞) ^ (a + 1) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (a + 1)) := by
  rw [half_eq, ENNReal.ofReal_pow (by norm_num)]

lemma geo_zero : ∑' a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) = 1 := by
  simpa [geoM] using geoM_one

lemma hasSum_one : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * a) 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
    (by norm_num)).mul_left (1 / 2)
  norm_num at h
  refine h.congr_fun fun a => ?_
  simp only [one_div, inv_pow, pow_succ]; ring

lemma hasSum_two : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (a : ℝ) ^ 2) 3 := by
  have h0 := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have h1 := hasSum_one
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := 1 / 2)
    (by norm_num)).mul_left (1 / 2)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  norm_num at h
  refine h.congr_fun fun a => ?_
  have hc : (((a + 2).choose 2 : ℕ) : ℝ) = (a + 2) * (a + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [hc]
  simp only [one_div, inv_pow, pow_succ]; ring

lemma geo_one : ∑' a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * a = 1 := by
  have e : ∀ a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * a = ENNReal.ofReal ((1 / 2 : ℝ) ^ (a + 1) * a) := by
    intro a
    rw [ofReal_geom, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hasSum_one.summable,
    hasSum_one.tsum_eq, ENNReal.ofReal_one]

lemma geo_two : ∑' a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * (a : ℝ≥0∞) ^ 2 = 3 := by
  have e : ∀ a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * (a : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (a + 1) * (a : ℝ) ^ 2) := by
    intro a
    rw [ofReal_geom, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg a), ENNReal.ofReal_natCast]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hasSum_two.summable,
    hasSum_two.tsum_eq]
  simp

lemma lenSum_add (k : ℕ) (G H : List ℕ → ℝ≥0∞) :
    lenSum k (fun r => G r + H r) = lenSum k G + lenSum k H := by
  simp only [lenSum]
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun r => by split_ifs <;> simp

/-- Split off the first run. -/
lemma weighted_succ (k : ℕ) (F : ℕ → ℝ≥0∞) :
    lenSum (k + 1) (fun r => (1 / 2 : ℝ≥0∞) ^ (k + 1 + r.sum) * F r.sum) =
      ∑' a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) *
        lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * F (a + r.sum)) := by
  rw [lenSum_succ]
  refine tsum_congr fun a => ?_
  rw [← lenSum_mul_left]
  refine lenSum_congr fun r _ => ?_
  rw [List.sum_cons, show k + 1 + (a + r.sum) = (a + 1) + (k + r.sum) by omega, pow_add, mul_assoc]

lemma first_moment (k : ℕ) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * (r.sum : ℝ≥0∞)) = k := by
  induction k with
  | zero => simp [lenSum_zero]
  | succ k ih =>
    rw [weighted_succ k (fun s => (s : ℝ≥0∞))]
    have e : ∀ a : ℕ, lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ((a + r.sum : ℕ) : ℝ≥0∞)) =
        a + k := by
      intro a
      have : ∀ r : List ℕ, (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ((a + r.sum : ℕ) : ℝ≥0∞) =
          a * (1 / 2 : ℝ≥0∞) ^ (k + r.sum) + (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * (r.sum : ℝ≥0∞) := by
        intro r; push_cast; ring
      simp_rw [this]
      rw [lenSum_add, lenSum_mul_left, lenSum_one, ih, mul_one]
    simp_rw [e, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, geo_one, geo_zero, one_mul]
    push_cast; ring

lemma second_moment (k : ℕ) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * (r.sum : ℝ≥0∞) ^ 2) =
      (k : ℝ≥0∞) ^ 2 + 2 * k := by
  induction k with
  | zero => simp [lenSum_zero]
  | succ k ih =>
    rw [weighted_succ k (fun s => (s : ℝ≥0∞) ^ 2)]
    have e : ∀ a : ℕ, lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
        ((a + r.sum : ℕ) : ℝ≥0∞) ^ 2) = (a : ℝ≥0∞) ^ 2 + (2 * k) * a + (k ^ 2 + 2 * k) := by
      intro a
      have : ∀ r : List ℕ, (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ((a + r.sum : ℕ) : ℝ≥0∞) ^ 2 =
          (a : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ (k + r.sum) +
          ((2 * a) * ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) * (r.sum : ℝ≥0∞)) +
            (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * (r.sum : ℝ≥0∞) ^ 2) := by
        intro r; push_cast; ring
      simp_rw [this]
      rw [lenSum_add, lenSum_add, lenSum_mul_left, lenSum_mul_left, lenSum_one, ih, first_moment]
      ring
    simp_rw [e, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_add]
    have e2 : ∀ a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * (2 * k * a) =
        (2 * k) * ((1 / 2 : ℝ≥0∞) ^ (a + 1) * a) := fun a => by ring
    simp_rw [e2, ← mul_add]
    rw [geo_two, ENNReal.tsum_mul_left, geo_one, ENNReal.tsum_mul_right, geo_zero]
    push_cast; ring

lemma lintegral_sum_one (k : ℕ) :
    ∫⁻ r, ENNReal.ofReal ((r.sum : ℕ) : ℝ) ∂ringLaw (fun _ => 1) k = k := by
  rw [law_one_lintegral, ← first_moment k]
  simp_rw [ENNReal.ofReal_natCast]

lemma lintegral_sum_two (k : ℕ) :
    ∫⁻ r, ENNReal.ofReal (((r.sum : ℕ) : ℝ) ^ 2) ∂ringLaw (fun _ => 1) k = (k : ℝ≥0∞) ^ 2 + 2 * k := by
  rw [law_one_lintegral, ← second_moment k]
  simp_rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- U7.7a, exact part. No hypothesis. -/
theorem U7_7a_exact_of : CriticalFK.S12.U7_7a_exact := by
  refine ⟨fun k l hk => choose_identity k l hk, fun k hk => ?_⟩
  have hp := law_one_probability k
  have m1 : Measurable (fun r : List ℕ => ((r.sum : ℕ) : ℝ)) := measurable_of_countable _
  have m2 : Measurable (fun r : List ℕ => ((r.sum : ℕ) : ℝ) ^ 2) := measurable_of_countable _
  have i1 : Integrable (fun r : List ℕ => ((r.sum : ℕ) : ℝ)) (ringLaw (fun _ => 1) k) := by
    refine ⟨m1.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun r => by positivity), lintegral_sum_one]
    exact ENNReal.natCast_lt_top k
  have i2 : Integrable (fun r : List ℕ => ((r.sum : ℕ) : ℝ) ^ 2) (ringLaw (fun _ => 1) k) := by
    refine ⟨m2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun r => by positivity), lintegral_sum_two]
    finiteness
  have v1 : (∫ r, ((r.sum : ℕ) : ℝ) ∂ringLaw (fun _ => 1) k) = k := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => by positivity)
      m1.aestronglyMeasurable, lintegral_sum_one, ENNReal.toReal_natCast]
  have v2 : (∫ r, ((r.sum : ℕ) : ℝ) ^ 2 ∂ringLaw (fun _ => 1) k) = (k : ℝ) ^ 2 + 2 * k := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => by positivity)
      m2.aestronglyMeasurable, lintegral_sum_two,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
  refine ⟨hp, fun runs => ?_, fun l => ?_, v1, ?_⟩
  · rw [law_one_apply, tsum_eq_single runs]
    · rw [indicator_of_mem (mem_singleton _)]
      unfold ringMass geometricComposition
      split_ifs <;> simp
    · intro r hr
      exact indicator_of_notMem (by simpa using hr) _
  · have h := ringLaw_sum (fun _ => 1) k l
    rw [← ringTotal_eq, total_one, div_one, mul_one] at h
    exact h
  · have e : ∀ r : List ℕ, ((S12.runTotal r : ℝ) - k) ^ 2 =
        ((r.sum : ℕ) : ℝ) ^ 2 - (2 * k) * ((r.sum : ℕ) : ℝ) + (k : ℝ) ^ 2 := by
      intro r; unfold S12.runTotal; ring
    simp_rw [e]
    have i3 := i1.const_mul (2 * (k : ℝ))
    have e4 : (∫ r : List ℕ, (((r.sum : ℕ) : ℝ) ^ 2 - (2 * k) * ((r.sum : ℕ) : ℝ) + (k : ℝ) ^ 2)
        ∂ringLaw (fun _ => 1) k) = (∫ r : List ℕ, (((r.sum : ℕ) : ℝ) ^ 2 -
          (2 * k) * ((r.sum : ℕ) : ℝ)) ∂ringLaw (fun _ => 1) k) + ∫ _ : List ℕ, (k : ℝ) ^ 2
            ∂ringLaw (fun _ => 1) k := integral_add (i2.sub i3) (integrable_const _)
    rw [e4, integral_sub i2 i3, integral_const_mul, v1, v2]
    simp; ring

end CriticalFK.P442
