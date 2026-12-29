import CriticalFK.P96Oscillation
import CriticalFK.P96Cells

/-! P96. **L4.3 barrier** (pp. 36–37), without any hypothesis, for all real times at once. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04 CriticalFK.P05

/-- failure of the barrier of slope `√2` at some time and some real centre -/
def Bad (H : ℝ → ℂ → PlaneField → ℝ) (b : ℝ) : Set PlaneField :=
  {h | ∃ t ≥ (0 : ℝ), ∃ x ∈ Icc (-1 : ℝ) 1, √2 * t + b < H (Real.exp (-t)) (x : ℂ) h - H 4 0 h}

/-- failure in the dyadic block of radii `[ρ/2, ρ]` -/
def Bad0 (H : ℝ → ℂ → PlaneField → ℝ) (ρ b : ℝ) : Set PlaneField :=
  {h | ∃ ε : ℝ, (ρ / 2 ≤ ε ∧ ε ≤ ρ) ∧ ∃ x : ℂ, ‖x‖ ≤ 1 ∧ b < H ε x h - H 4 0 h}

lemma exp_neg_mul_log (k : ℕ) : Real.exp (-((k : ℝ) * Real.log 2)) = (2 ^ k)⁻¹ := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]

/-- the radii `e^{-t}`, `0 ≤ t ≤ 3 log 2`, lie in three dyadic blocks -/
lemma three_blocks {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 * Real.log 2)) :
    ∃ k : Fin 3, ((2 : ℝ) ^ (k : ℕ))⁻¹ / 2 ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ ((2 : ℝ) ^ (k : ℕ))⁻¹ := by
  have key : ∀ k : ℕ, (k : ℝ) * Real.log 2 ≤ t → t ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 →
      ((2 : ℝ) ^ k)⁻¹ / 2 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k h1 h2
    constructor
    · have e : ((2 : ℝ) ^ k)⁻¹ / 2 = (2 ^ (k + 1))⁻¹ := by rw [pow_succ, mul_inv]; rfl
      rw [e, ← exp_neg_mul_log]
      exact Real.exp_le_exp.2 (neg_le_neg h2)
    · rw [← exp_neg_mul_log]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
  rcases le_total t (Real.log 2) with h1 | h1
  · exact ⟨0, key 0 (by simpa using ht.1) (by simpa using h1)⟩
  · rcases le_total t (2 * Real.log 2) with h2 | h2
    · exact ⟨1, key 1 (by simpa using h1) (by norm_num; exact h2)⟩
    · exact ⟨2, key 2 (by norm_num; exact h2) (by norm_num; exact ht.2)⟩

lemma bad_subset {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (m : ℕ → ℕ)
    (w : ∀ n, Fin (m n) → ℝ) (hw : ∀ n i, w n i ∈ Icc (-1 : ℝ) 1)
    (hnet : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, ∃ i, |x - w n i| ≤ ceilingRadius n) (b : ℝ) :
    Bad H b ⊆ (⋃ k : Fin 3, Bad0 H ((2 : ℝ) ^ (k : ℕ))⁻¹ b) ∪
      ⋃ n, ⋃ i, cell hH.ver n (w n i : ℂ) b := by
  intro h hbad
  by_cases hin : h ∈ ⋃ k : Fin 3, Bad0 H ((2 : ℝ) ^ (k : ℕ))⁻¹ b
  · exact Or.inl hin
  refine Or.inr ?_
  have hs0 := Real.sqrt_nonneg 2
  obtain ⟨n, t, ht, x, hx, htx, hpast⟩ := first_block
    (fun t (x : ℝ) => H (Real.exp (-t)) (x : ℂ) h - H 4 0 h) (Icc (-1 : ℝ) 1)
    (Real.log_pos one_lt_two) (s := √2) (b := b)
    (fun t ht x hx => by
      by_contra! hf
      obtain ⟨k, hk⟩ := three_blocks ht
      refine hin (mem_iUnion.2 ⟨k, _, hk, (x : ℂ), ?_, ?_⟩)
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
      · have := mul_nonneg hs0 ht.1
        linarith) hbad
  obtain ⟨i, hi⟩ := hnet n x hx
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, ?_, ?_⟩⟩
  · intro u hu
    have hp := hpast u ⟨u.2, hu⟩ (w n i) (hw n i)
    change 0 < b + 1 - (H 1 (w n i) h - H 4 0 h) + √2 * (u : ℝ) +
      -(H (Real.exp (-(u : ℝ))) (w n i) h - H 1 (w n i) h)
    linarith
  · have hx1 : ‖(x : ℂ) - (w n i : ℂ)‖ ≤ ceilingRadius n * ((1 : ℝ≥0) : ℝ) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, mul_one]
      exact hi
    have ho := (le_abs_self _).trans (block_dom hH.ver (ceilingRadius_pos n)
      (ceilingRadius_interval ht) hx1 h)
    rw [ceilingRadius_time n] at ho
    have htime : (ceilingTime n : ℝ) ≤ t := by
      change ((n : ℝ) + 1) * Real.log 2 ≤ t
      nlinarith [ht.1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have h2 := mul_le_mul_of_nonneg_left htime hs0
    change b - (H 1 (w n i) h - H 4 0 h) ≤
      - -(H (Real.exp (-(ceilingTime n : ℝ))) (w n i) h - H 1 (w n i) h) +
        blockSup H (ceilingRadius n) (w n i : ℂ) 1 h - √2 * (ceilingTime n : ℝ)
    linarith

/-- **The barrier for the plane, all times.** -/
theorem bad_le {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 0 ≤ b →
      S01.wholePlaneLaw (Bad H b) ≤ ENNReal.ofReal (K * ((b + 1) * Real.exp (-√2 * b))) := by
  choose m w hcard hw hnet using fun n =>
    interval_net (ceilingRadius_pos n) (ceilingRadius_le_one n)
  obtain ⟨K, hK, hc⟩ := cells_le hW hH.ver hH.meas m w hcard hw
  choose C hC hi using fun k : Fin 3 =>
    init_block hW hH.ver hH.meas (show (0 : ℝ) < (2 ^ (k : ℕ))⁻¹ by positivity)
  have hCs : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ => hC k
  refine ⟨∑ k, C k + K + 1, by positivity, fun b hb => ?_⟩
  set q := (b + 1) * Real.exp (-√2 * b)
  have hq : 0 ≤ q := by positivity
  have hq1 : Real.exp (-√2 * b) ≤ q :=
    le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  calc _ ≤ S01.wholePlaneLaw (⋃ k : Fin 3, Bad0 H ((2 : ℝ) ^ (k : ℕ))⁻¹ b) +
        S01.wholePlaneLaw (⋃ n, ⋃ i, cell hH.ver n (w n i : ℂ) b) :=
        (measure_mono (bad_subset hH m w hw hnet b)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((∑ k, C k) * q) + ENNReal.ofReal (K * q) := by
        refine add_le_add ?_ (hc b hb)
        calc _ ≤ ∑ k : Fin 3, S01.wholePlaneLaw (Bad0 H ((2 : ℝ) ^ (k : ℕ))⁻¹ b) :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ k : Fin 3, ENNReal.ofReal (C k * q) := Finset.sum_le_sum fun k _ =>
              (hi k b).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq1 (hC k)))
          _ = _ := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hC k) hq,
                Finset.sum_mul]
    _ = ENNReal.ofReal ((∑ k, C k) * q + K * q) :=
        (ENNReal.ofReal_add (mul_nonneg hCs hq) (mul_nonneg hK hq)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The barrier for all real times `t ≥ 0`, all centres in `[-1,1]`. -/
theorem barrier_all_times : ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 0 ≤ y →
    pinnedLaw {h | ∃ t ≥ (0 : ℝ), ∃ x ∈ enlargedInterval, 2 * t + y < semicircleAverage h t x} ≤
      ENNReal.ofReal (K * (1 + y) * Real.exp (-y)) := by
  obtain ⟨H, hH⟩ := exists_version
  obtain ⟨K, hK, hb⟩ := bad_le hH
  refine ⟨K, hK, fun y hy => ?_⟩
  set B : Set PlaneField :=
    {h | ∃ t ≥ (0 : ℝ), ∃ x ∈ enlargedInterval, 2 * t + y < semicircleAverage h t x}
  have hs : 0 < (√2 : ℝ) := by positivity
  have hs1 : 1 ≤ (√2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  obtain ⟨S, hS, he⟩ : ∃ S, MeasurableSet S ∧ B =ᵐ[pinnedLaw] S := by
    obtain ⟨s, hsc, hd⟩ :=
      TopologicalSpace.exists_countable_dense (Ici (0 : ℝ) ×ˢ enlargedInterval : Set (ℝ × ℝ))
    refine ⟨⋃ p ∈ s, {h | 2 * p.val.1 + y < semicircleAverage h p.val.1 p.val.2},
      MeasurableSet.biUnion hsc fun p _ =>
        measurableSet_lt measurable_const (measurable_semicircle _ _), ?_⟩
    filter_upwards [pinned_continuous] with h hh
    apply propext
    change h ∈ B ↔ h ∈ _
    simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, x, hx, hlt⟩
      have ho : IsOpen {p : (Ici (0 : ℝ) ×ˢ enlargedInterval : Set (ℝ × ℝ)) |
          2 * p.val.1 + y < semicircleAverage h p.val.1 p.val.2} :=
        isOpen_lt (by fun_prop) (hh.comp continuous_subtype_val)
      obtain ⟨p, hp, hps⟩ := hd.exists_mem_open ho ⟨⟨(t, x), ht, hx⟩, hlt⟩
      exact ⟨p, hp, hps⟩
    · rintro ⟨p, -, hp⟩
      exact ⟨p.val.1, p.2.1, p.val.2, p.2.2, hp⟩
  have hae : ∀ᵐ h ∂S01.wholePlaneLaw, h ∈ T4 ⁻¹' S → h ∈ Bad H (y / √2) := by
    have h1 : ∀ᵐ h ∂S01.wholePlaneLaw.map T4, (h ∈ B) = (h ∈ S) := by
      rw [← pinnedLaw_eq]; exact he
    filter_upwards [ae_of_ae_map measurable_T4.aemeasurable h1, ae_semi hH] with h a c h2
    obtain ⟨t, ht, x, hx, hlt⟩ := a.mpr h2
    refine ⟨t, ht, x, hx, ?_⟩
    rw [c, semi] at hlt
    have e : √2 * (√2 * t + y / √2) = 2 * t + y := by
      rw [mul_add, ← mul_assoc, sqrt2_sq, mul_div_cancel₀ _ hs.ne']
    exact lt_of_mul_lt_mul_left (e.trans_lt hlt) hs.le
  calc pinnedLaw B = pinnedLaw S := measure_congr he
    _ = S01.wholePlaneLaw (T4 ⁻¹' S) := by
        rw [pinnedLaw_eq, Measure.map_apply measurable_T4 hS]
    _ ≤ S01.wholePlaneLaw (Bad H (y / √2)) := measure_mono_ae hae
    _ ≤ _ := hb _ (by positivity)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [neg_mul, mul_div_cancel₀ _ hs.ne', mul_assoc]
        have h1 : y / √2 + 1 ≤ 1 + y := by linarith [div_le_self hy hs1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hK.le

theorem L4_3_barrier_repaired_of : L4_3_barrier_repaired := by
  obtain ⟨K, hK, hb⟩ := barrier_all_times
  refine ⟨K, hK, 1, fun y hy => ⟨barrier_null y, ?_⟩⟩
  rw [pow_one]
  refine (measure_mono fun h hh => ?_).trans (hb y hy)
  have hh' : ¬ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ enlargedInterval, semicircleAverage h n x ≤ 2 * n + y := hh
  push Not at hh'
  obtain ⟨n, -, x, hx, hlt⟩ := hh'
  exact ⟨n, Nat.cast_nonneg n, x, hx, hlt⟩

theorem L4_3_repaired_of (h : U4_2_ballot) : L4_3_repaired :=
  ⟨L4_3_barrier_repaired_of, h, U4_2_oscillation_repaired_of⟩

end CriticalFK.P96
