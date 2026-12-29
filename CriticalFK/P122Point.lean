import CriticalFK.P122Tilt

/-! One fixed centre and one scale: survival above the barrier, endpoint in the band and too many
visits. The endpoint tilt is undone at the end. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric HigherDimLFPP
  IGBlueprint
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace CriticalFK.P122
open CriticalFK.P95 CriticalFK.S04

/-- Survival up to level `n+5` and an endpoint of height at most `a`. -/
def Surv (y a : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {c | (∀ i : ℕ, 1 ≤ i → i ≤ n + 5 → 0 ≤ 2 * (i : ℝ) - c i + y) ∧
    2 * ((n + 5 : ℕ) : ℝ) - c (n + 5) + y ≤ a}

lemma measurableSet_surv (y a : ℝ) (n : ℕ) : MeasurableSet (Surv y a n) := by
  have h : ∀ i : ℕ, Measurable fun c : ℕ → ℝ => 2 * (i : ℝ) - c i + y := fun i => by fun_prop
  refine MeasurableSet.inter (s₁ := {c : ℕ → ℝ | ∀ i : ℕ, 1 ≤ i → i ≤ n + 5 →
    0 ≤ 2 * (i : ℝ) - c i + y}) ?_ (measurableSet_le (h (n + 5)) measurable_const)
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun _ => .iInter fun _ => measurableSet_le measurable_const (h i)

/-- The bad event of one centre. -/
def Bad (y a : ℝ) (k n : ℕ) : Set (ℕ → ℝ) :=
  Surv y a n ∩ {c | k ≤ cnt a (n + 1) (heights y c)}

lemma measurableSet_bad (y a : ℝ) (k n : ℕ) : MeasurableSet (Bad y a k n) :=
  (measurableSet_surv y a n).inter
    (((measurable_cnt a (n + 1)).comp (measurable_heights y)) (measurableSet_Ici (a := k)))

lemma variance_level {x : ℝ} (hx : x ∈ enlargedInterval) (N : ℕ) :
    averageVariance N x = 2 * N + 2 * Real.log 4 := by
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl 2 (by norm_num)).1
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise 2
  rw [variance_eq hW hκ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
    ← real_inner_self_eq_norm_sq, inner_vec hκ (abs_le.2 hx), min_self]
  ring

/-- Undo the endpoint tilt on an event whose endpoint has height at most `a`. -/
lemma undo_tilt {x : ℝ} (hx : x ∈ enlargedInterval) (N : ℕ) (y a : ℝ) {E : Set PlaneField}
    (hE : MeasurableSet E) (h : ∀ h ∈ E, 2 * (N : ℝ) - semicircleAverage h N x + y ≤ a) :
    pinnedLaw E ≤ ENNReal.ofReal (4 * Real.exp (-(N : ℝ)) * Real.exp (a - y)) *
      gaussianTilt 1 N x E := by
  rw [gaussianTilt, withDensity_apply _ hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
  refine setLIntegral_mono' hE fun g hg => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [variance_level hx, ← Real.exp_log (show (0 : ℝ) < 4 by norm_num), ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_log (show (0 : ℝ) < 4 by norm_num)]
  refine Real.one_le_exp ?_
  have := h g hg
  linarith

/-- The survival bound: a sum of the ballot estimate over the unit bands. -/
lemma surv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ y : ℝ, 0 ≤ y →
    ∀ a : ℝ, 0 ≤ a → gaussianTilt 1 ((n + 5 : ℕ) : ℝ) x (path x ⁻¹' Surv y a n) ≤
      ENNReal.ofReal (C * (1 + y) ^ m * (a + 1) ^ (m + 1) *
        (1 + Real.log (2 + ((n + 5 : ℕ) : ℝ))) ^ m * ((n + 5 : ℕ) : ℝ) ^ (-(3/2 : ℝ))) := by
  obtain ⟨-, C, hC, m, H⟩ := U4_2_ballot_of
  refine ⟨max C 1, le_max_right _ _, m, fun n x hx y hy a ha => ?_⟩
  set N := n + 5 with hN
  have hL : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith)
  have hsub : path x ⁻¹' Surv y a n ⊆ ⋃ j ∈ Finset.range (⌊a⌋₊ + 1),
      P06.ballotEvent (fun i h => 2 * (i : ℝ) - semicircleAverage h i x) N y ((j : ℤ) : ℝ) := by
    rintro h ⟨h1, h2⟩
    have h3 := h1 N (by omega) le_rfl
    change 2 * (N : ℝ) - semicircleAverage h N x + y ≤ a at h2
    change 0 ≤ 2 * (N : ℝ) - semicircleAverage h N x + y at h3
    refine mem_iUnion₂.2 ⟨⌊2 * (N : ℝ) - semicircleAverage h N x + y⌋₊, ?_, ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor h2))
    · have := Nat.floor_le h3
      push_cast; linarith
    · have := Nat.lt_floor_add_one (2 * (N : ℝ) - semicircleAverage h N x + y)
      push_cast; linarith
    · intro i hi hin
      have h4 : 0 ≤ 2 * (i : ℝ) - semicircleAverage h i x + y := h1 i hi hin.le
      linarith
  have hterm : ∀ j ∈ Finset.range (⌊a⌋₊ + 1), gaussianTilt 1 (N : ℝ) x
      (P06.ballotEvent (fun i h => 2 * (i : ℝ) - semicircleAverage h i x) N y ((j : ℤ) : ℝ)) ≤
      ENNReal.ofReal (max C 1 * ((1 + y) * (a + 1) * (1 + Real.log (2 + (N : ℝ)))) ^ m *
        (N : ℝ) ^ (-(3/2 : ℝ))) := fun j hj => by
    refine ((H N (by omega) x hx).2 y hy j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hja : (j : ℝ) ≤ a := (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
      (Nat.floor_le ha)
    have e : |((j : ℤ) : ℝ)| = j := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg j)
    rw [e]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h5 : 1 + y + (j : ℝ) + Real.log (2 + (N : ℝ)) ≤
        (1 + y) * (a + 1) * (1 + Real.log (2 + (N : ℝ))) := by
      have h6 : 1 + y + a ≤ (1 + y) * (a + 1) := by nlinarith [mul_nonneg hy ha]
      have h7 : 1 ≤ (1 + y) * (a + 1) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h7) hL]
    gcongr
    exact le_max_left _ _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hterm).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ a + 1 := by push_cast; linarith [Nat.floor_le ha]
  refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, pow_succ (a + 1)]; ring

/-- Interpolation between two bounds for one probability. -/
lemma le_interp {p : ℝ≥0∞} {R V : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V) (h1 : p ≤ ENNReal.ofReal R)
    (h2 : p ≤ ENNReal.ofReal V) : p ≤ ENNReal.ofReal (R ^ (5/6 : ℝ) * V ^ (1/6 : ℝ)) := by
  calc p = p ^ (5/6 : ℝ) * p ^ (1/6 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal R ^ (5/6 : ℝ) * ENNReal.ofReal V ^ (1/6 : ℝ) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hR (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hV (by norm_num), ← ENNReal.ofReal_mul (by positivity)]

end CriticalFK.P122
