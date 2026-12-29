import CriticalFK.P122Point
import CriticalFK.P122Sums
import CriticalFK.P122Transfer
import CriticalFK.P40CircleVersion

/-! The union bound over the mesh centres, the scales and the bands. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P122
open CriticalFK.P95 CriticalFK.S04 CriticalFK.S06

lemma ae_cont : ∀ᵐ h ∂pinnedLaw, ∀ n : ℕ, Continuous fun x : ℝ => semicircleAverage h n x := by
  have := P40.ReferenceObjects_of.1
  rw [pinnedLaw_eq]
  refine Lib.N79_1Image.ae_map_of_standard measurable_fold.aemeasurable ?_
  filter_upwards [P40.ae_planeCircleGood, P40.plane_st2_good] with h h1 h2 n
  have h3 : (fun x : ℝ => semicircleAverage (fold h) n x) = fun x : ℝ =>
      √2 * (LQGMetric.circleAvg h (Real.exp (-(n : ℝ))) (x : ℂ) - LQGMetric.circleAvg h 4 0) :=
    funext fun x => average_fold h1 n x
  rw [h3]
  refine continuous_const.mul (Continuous.sub ?_ continuous_const)
  exact h2.1.comp_continuous (f := fun x : ℝ => (Real.exp (-(n : ℝ)), (x : ℂ)))
    (continuous_const.prodMk Complex.continuous_ofReal) fun x => ⟨Real.exp_pos _, mem_univ _⟩

/-- The mesh centres as a finite set. -/
def centers (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-⌊1 / scale n⌋) ⌊1 / scale n⌋).image fun j : ℤ => (j : ℝ) * scale n

lemma mem_centers {n : ℕ} {x : ℝ} (hx : x ∈ meshCenters n) : x ∈ centers n := by
  obtain ⟨j, rfl, h1, h2⟩ := hx
  have hs := scale_pos n
  refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
  · rw [neg_le, Int.le_floor, le_div_iff₀ hs]; push_cast; linarith
  · rw [Int.le_floor, le_div_iff₀ hs]; exact h2

lemma card_centers (n : ℕ) : ((centers n).card : ℝ) ≤ 3 * Real.exp (((n + 4 : ℕ)) : ℝ) := by
  have hs := scale_pos n
  have e : 1 / scale n = Real.exp (((n + 4 : ℕ)) : ℝ) := by
    rw [scale_eq, one_div, ← Real.exp_neg, neg_neg]
  have h1 : 1 ≤ Real.exp (((n + 4 : ℕ)) : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  have h2 : (centers n).card ≤ (2 * ⌊1 / scale n⌋ + 1).toNat := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]; omega
  have h0 : 0 ≤ ⌊1 / scale n⌋ := Int.floor_nonneg.2 (by positivity)
  have h3 : (((2 * ⌊1 / scale n⌋ + 1).toNat : ℤ) : ℝ) = 2 * (⌊1 / scale n⌋ : ℝ) + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have h4 := Int.floor_le (1 / scale n)
  have h5 : ((centers n).card : ℝ) ≤ ((2 * ⌊1 / scale n⌋ + 1).toNat : ℝ) := by exact_mod_cast h2
  rw [Int.cast_natCast] at h3
  rw [h3] at h5
  rw [e] at h4 h5
  linarith

/-- The bad event of scale `n` and band `J`: some centre in `[-1,1]`. -/
def BadAt (K y : ℝ) (n J : ℕ) : Set PlaneField :=
  ⋃ p ∈ (centers (n + 1)).filter (· ∈ enlargedInterval),
    path p ⁻¹' Bad y (K * (J + 1)) ((J + 1) ^ 4) n

lemma measurableSet_badAt (K y : ℝ) (n J : ℕ) : MeasurableSet (BadAt K y n J) :=
  Finset.measurableSet_biUnion _ fun p _ => measurable_path p (measurableSet_bad _ _ _ _)

/-- **The bound of one scale and one band.** -/
lemma badAt_bound {K : ℝ} (hK : 1 ≤ K) : ∃ Q : ℝ, 0 < Q ∧ ∃ m : ℕ, ∀ y : ℝ, 0 ≤ y → ∀ n J : ℕ,
    pinnedLaw (BadAt K y n J) ≤ ENNReal.ofReal (Q * (1 + y) ^ m * Real.exp (-y) *
      (((1 + Real.log (2 + ((n + 5 : ℕ) : ℝ))) ^ m * ((n + 5 : ℕ) : ℝ) ^ (-(5/4 : ℝ))) *
      (Real.exp (K * (J + 1)) * (K * (J + 1) + 1) ^ (m + 1) *
        Real.exp (-(rate K 1 / 6 * ((J : ℝ) + 1) ^ 2))))) := by
  obtain ⟨C, hC, m, H⟩ := surv_bound
  have hM := MM_pos
  have hK0 : 0 < K := by linarith
  refine ⟨12 * C * (Real.exp 1 * MM) ^ (1/6 : ℝ), by positivity, m, fun y hy n J => ?_⟩
  have hN0 : (0 : ℝ) < ((n + 5 : ℕ) : ℝ) := by positivity
  set N : ℝ := ((n + 5 : ℕ) : ℝ) with hN
  have hL : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
  set a : ℝ := K * (J + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have hJ : (0 : ℝ) < J + 1 := by positivity
  set D : ℝ := C * (1 + y) ^ m * (a + 1) ^ (m + 1) * (1 + Real.log (2 + N)) ^ m with hD
  have hD1 : 1 ≤ D := by
    have h1 : 1 ≤ (1 + y) ^ m := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (a + 1) ^ (m + 1) := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ (1 + Real.log (2 + N)) ^ m := one_le_pow₀ (by linarith)
    have h4 : 1 ≤ C * (1 + y) ^ m := by nlinarith
    have h5 : 1 ≤ C * (1 + y) ^ m * (a + 1) ^ (m + 1) := by nlinarith
    rw [hD]; nlinarith
  have hrate : rate K (1 / ((J : ℝ) + 1)) * (((J + 1) ^ 4 : ℕ) : ℝ) =
      rate K 1 * ((J : ℝ) + 1) ^ 2 := by
    unfold rate; push_cast; field_simp
  set r := rate K 1
  set V : ℝ := Real.exp 1 * MM * Real.exp (-(r * ((J : ℝ) + 1) ^ 2)) with hV
  set S : ℝ := D * N ^ (-(5/4 : ℝ)) *
    ((Real.exp 1 * MM) ^ (1/6 : ℝ) * Real.exp (-(r / 6 * ((J : ℝ) + 1) ^ 2))) with hS
  have hS0 : 0 ≤ S := by positivity
  have hpoint : ∀ p ∈ (centers (n + 1)).filter (· ∈ enlargedInterval),
      pinnedLaw (path p ⁻¹' Bad y a ((J + 1) ^ 4) n) ≤
        ENNReal.ofReal (4 * Real.exp (-N) * Real.exp (a - y) * S) := by
    intro p hp
    have hpe := (Finset.mem_filter.1 hp).2
    refine (undo_tilt hpe (n + 5) y a (measurable_path p (measurableSet_bad _ _ _ _))
      fun h hh => hh.1.2).trans ?_
    rw [ENNReal.ofReal_mul (q := S) (by positivity)]
    suffices hS1 : gaussianTilt 1 N p (path p ⁻¹' Bad y a ((J + 1) ^ 4) n) ≤ ENNReal.ofReal S from
      mul_le_mul' le_rfl hS1
    have h1 := (measure_mono (μ := gaussianTilt 1 N p) (show path p ⁻¹' Bad y a ((J + 1) ^ 4) n ⊆
      path p ⁻¹' Surv y a n from fun h hh => hh.1)).trans (H n p hpe y hy a ha0)
    have h2 := (measure_mono (μ := gaussianTilt 1 N p) (show path p ⁻¹' Bad y a ((J + 1) ^ 4) n ⊆
      path p ⁻¹' {c | (J + 1) ^ 4 ≤ cnt a (n + 1) (heights y c)} from fun h hh => hh.2)).trans
        (tilt_visits hpe n y hK0.le (l := 1 / ((J : ℝ) + 1)) (by positivity)
          (by rw [div_le_one hJ]; linarith [Nat.cast_nonneg (α := ℝ) J])
          (le_of_eq (by rw [ha]; field_simp)) ((J + 1) ^ 4))
    rw [hrate] at h2
    refine (le_interp (by positivity) (by positivity) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hS]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
    · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le]
      have e : (-(3/2 : ℝ)) * (5/6 : ℝ) = -(5/4 : ℝ) := by norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one _)
    · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
      congr 2; ring
  have hcard : (((centers (n + 1)).filter (· ∈ enlargedInterval)).card : ℝ) ≤ 3 * Real.exp N := by
    refine le_trans ?_ (card_centers (n + 1))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
  have e1 : Real.exp N * Real.exp (-N) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (a - y) = Real.exp a * Real.exp (-y) := by rw [← Real.exp_add]; ring_nf
  rw [e2, hS, hD]
  linear_combination (12 * Real.exp a * Real.exp (-y) * (C * (1 + y) ^ m * (a + 1) ^ (m + 1) *
    (1 + Real.log (2 + N)) ^ m * N ^ (-(5/4 : ℝ)) * ((Real.exp 1 * MM) ^ (1/6 : ℝ) *
      Real.exp (-(r / 6 * ((J : ℝ) + 1) ^ 2))))) * e1

/-- **The union of all bad events.** -/
lemma union_bound {K : ℝ} (hK : 1 ≤ K) : ∃ Q : ℝ, 0 < Q ∧ ∃ m : ℕ, ∀ y : ℝ, 0 ≤ y →
    pinnedLaw (⋃ n, ⋃ J, BadAt K y n J) ≤ ENNReal.ofReal (Q * (1 + y) ^ m * Real.exp (-y)) := by
  obtain ⟨Q, hQ, m, H⟩ := badAt_bound hK
  have s1 := summable_scales m
  have s2 := summable_bands (show 0 ≤ K by linarith)
    (show 0 < rate K 1 / 6 by have := rate_pos K one_pos; positivity) (m + 1)
  set α : ℕ → ℝ := fun n =>
    (1 + Real.log (2 + ((n + 5 : ℕ) : ℝ))) ^ m * ((n + 5 : ℕ) : ℝ) ^ (-(5/4 : ℝ)) with hα
  set β : ℕ → ℝ := fun J => Real.exp (K * (J + 1)) * (K * (J + 1) + 1) ^ (m + 1) *
    Real.exp (-(rate K 1 / 6 * ((J : ℝ) + 1) ^ 2)) with hβ
  have a0 : ∀ n, 0 ≤ α n := fun n => by
    have : 0 ≤ Real.log (2 + ((n + 5 : ℕ) : ℝ)) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (n + 5); linarith)
    simp only [hα]; positivity
  have b0 : ∀ J, 0 ≤ β J := fun J => by simp only [hβ]; positivity
  have t1 : 0 ≤ ∑' n, α n := tsum_nonneg a0
  have t2 : 0 ≤ ∑' J, β J := tsum_nonneg b0
  refine ⟨Q * ((∑' n, α n) * (∑' J, β J) + 1), by positivity, m, fun y hy => ?_⟩
  set q : ℝ := Q * (1 + y) ^ m * Real.exp (-y) with hq
  have q0 : 0 ≤ q := by positivity
  calc pinnedLaw (⋃ n, ⋃ J, BadAt K y n J)
      ≤ ∑' n, ∑' J, pinnedLaw (BadAt K y n J) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => measure_iUnion_le _)
    _ ≤ ∑' n, ∑' J, ENNReal.ofReal q * (ENNReal.ofReal (α n) * ENNReal.ofReal (β J)) := by
        refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun J => (H y hy n J).trans ?_
        rw [ENNReal.ofReal_mul q0, ENNReal.ofReal_mul (a0 n)]
    _ = ENNReal.ofReal (q * ((∑' n, α n) * ∑' J, β J)) := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg a0 s1,
          ← ENNReal.ofReal_tsum_of_nonneg b0 s2, ← ENNReal.ofReal_mul t1,
          ← ENNReal.ofReal_mul q0]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hq]
        have : 0 ≤ Q * (1 + y) ^ m * Real.exp (-y) := q0
        nlinarith

end CriticalFK.P122
