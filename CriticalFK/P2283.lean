import CriticalFK.P494PairIntegral
import CriticalFK.P763
import CriticalFK.K22Pair

/-! P2283: Proposition 5.9, scaling identity (page 69): the separated pair of critical disks is made of two independent critical disks of
perimeter one, scaled to total area one. `P494.pair_disks` is the identity on bounded windows of the perimeter; here the windows fill `(0,∞)`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2283
open S04 S08

/-- Perimeter windows. -/
def win (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

theorem win_pos (n : ℕ) : win n ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by positivity) h.1

theorem win_union : ⋃ n, win n = Ioi 0 := by
  refine Subset.antisymm (iUnion_subset win_pos) fun s hs => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (1 / s))
  have hs' : (0 : ℝ) < s := hs
  have h1 : s < n := (le_max_left _ _).trans_lt hn
  have h2 : 1 / s < n := (le_max_right _ _).trans_lt hn
  refine mem_iUnion.2 ⟨n, ?_, by linarith⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hs'] at h2
  nlinarith

theorem win_finite (n : ℕ) : IsFiniteMeasure (P494.scaleLaw (win n)) :=
  P494.scaleLaw_finite measurableSet_Icc (by positivity) Subset.rfl

theorem measurable_sep : Measurable fun q : QuantumPair => separationWeight q.1.2 := by
  unfold separationWeight; fun_prop

theorem separated_eq : separatedQuantumPairLaw 2 criticalPalmConstant =
    (quantumPairLaw 2 criticalPalmConstant).withDensity fun q => separationWeight q.1.2 := rfl

theorem homogeneous_eq : homogeneousPairLaw 2 criticalPalmConstant =
    (P763.pairs.withDensity fun y => P763.pairWeight y.1).map P763.pairOut := rfl

/-- The two weights agree. -/
theorem weight_eq (J : Set ℝ) (A : Set QuantumPair) (e₁ e₂ : DiskState) (φ : ℝ) :
    P494.weight J (diskArea e₁ + diskArea e₂) *
      (A.indicator 1 ((1 / Real.sqrt (diskArea e₁ + diskArea e₂), (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁),
        P494.scaleBoth ((1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2) ((e₁, e₂), φ)) *
        separationWeight ((1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁)) =
    P763.pairWeight (e₁, e₂) * (A ∩ {q | q.1.1 ∈ J}).indicator 1 (P763.pairOut ((e₁, e₂), φ)) := by
  have ha := P763.area_nonneg e₁
  have hb := P763.area_nonneg e₂
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · have a0 : diskArea e₁ = 0 := by linarith
    have b0 : diskArea e₂ = 0 := by linarith
    simp [P494.weight, P763.pairWeight, unitPairWeight, a0, b0]
  · have e1 : 1 / Real.sqrt (diskArea e₁ + diskArea e₂) = (diskArea e₁ + diskArea e₂) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, one_div]
    have e2 : (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 = (diskArea e₁ + diskArea e₂)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hs.le, one_pow, one_div]
    have e3 : (((1 / Real.sqrt (diskArea e₁ + diskArea e₂), (diskArea e₁ + diskArea e₂)⁻¹ * diskArea e₁),
        P494.scaleBoth (diskArea e₁ + diskArea e₂)⁻¹ ((e₁, e₂), φ)) : QuantumPair) = P763.pairOut ((e₁, e₂), φ) := by
      rw [e1, inv_mul_eq_div]; rfl
    have e4 : (P763.pairOut ((e₁, e₂), φ)).1.1 = 1 / Real.sqrt (diskArea e₁ + diskArea e₂) := e1.symm
    have e5 : ENNReal.ofReal (P494.cp / 2 * (diskArea e₁ + diskArea e₂) ^ 2) *
        separationWeight ((diskArea e₁ + diskArea e₂)⁻¹ * diskArea e₁) = P763.pairWeight (e₁, e₂) := by
      have hc := P494.cp_pos
      rw [separationWeight, P763.pairWeight, unitPairWeight, P189.shape_two, ← ENNReal.ofReal_mul (by positivity),
        show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1
      have := hs.ne'
      rw [P494.cp]
      field_simp
      ring
    rw [e2, e3, P494.weight, ← e5, ← e4]
    by_cases h1 : P763.pairOut ((e₁, e₂), φ) ∈ A
    · by_cases h2 : (P763.pairOut ((e₁, e₂), φ)).1.1 ∈ J
      · rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (show _ ∈ A ∩ _ from ⟨h1, h2⟩)]
        simp
      · rw [indicator_of_notMem h2, indicator_of_notMem (fun h : _ ∈ A ∩ _ => h2 h.2)]
        simp
    · rw [indicator_of_notMem h1, indicator_of_notMem (fun h : _ ∈ A ∩ _ => h1 h.1)]
      simp

theorem window_eq {J : Set ℝ} (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0) (hf : IsFiniteMeasure (P494.scaleLaw J)) :
    (homogeneousPairLaw 2 criticalPalmConstant).restrict {q | q.1.1 ∈ J} =
      (separatedQuantumPairLaw 2 criticalPalmConstant).restrict {q | q.1.1 ∈ J} := by
  have mJ : MeasurableSet {q : QuantumPair | q.1.1 ∈ J} := measurable_fst.fst hJ
  ext A hA
  have mI : Measurable (A.indicator (1 : QuantumPair → ℝ≥0∞)) := measurable_one.indicator hA
  have mB := hA.inter mJ
  have mw : Measurable fun y : (DiskState × DiskState) × ℝ => P763.pairWeight y.1 := P763.measurable_pairWeight.comp measurable_fst
  have mO : Measurable fun y => (A ∩ {q : QuantumPair | q.1.1 ∈ J}).indicator (1 : QuantumPair → ℝ≥0∞) (P763.pairOut y) :=
    (measurable_one.indicator mB).comp P763.measurable_pairOut
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  have hR : separatedQuantumPairLaw 2 criticalPalmConstant (A ∩ {q | q.1.1 ∈ J}) =
      ∫⁻ q, J.indicator 1 q.1.1 * (A.indicator 1 q * separationWeight q.1.2) ∂quantumPairLaw 2 criticalPalmConstant := by
    rw [separated_eq, withDensity_apply _ mB, ← lintegral_indicator mB]
    refine lintegral_congr fun q => ?_
    by_cases h1 : q ∈ A <;> by_cases h2 : q.1.1 ∈ J <;> simp [h1, h2]
  have hL : homogeneousPairLaw 2 criticalPalmConstant (A ∩ {q | q.1.1 ∈ J}) =
      ∫⁻ y, P763.pairWeight y.1 * (A ∩ {q | q.1.1 ∈ J}).indicator 1 (P763.pairOut y) ∂P763.pairs := by
    rw [homogeneous_eq, ← lintegral_indicator_one mB, lintegral_map (measurable_one.indicator mB) P763.measurable_pairOut,
      lintegral_withDensity_eq_lintegral_mul _ mw mO]
    rfl
  have mT : Measurable fun y : (DiskState × DiskState) × ℝ =>
      P763.pairWeight y.1 * (A ∩ {q | q.1.1 ∈ J}).indicator 1 (P763.pairOut y) := mw.mul mO
  have hP := P494.pair_disks hJ hJ0 hf (F := fun q => A.indicator 1 q * separationWeight q.1.2) (mI.mul measurable_sep)
  rw [hR, hL, hP, P763.pairs, lintegral_prod _ mT.aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' mT).aemeasurable]
  refine lintegral_congr fun e₁ => lintegral_congr fun e₂ => ?_
  have hw : P494.weight J (diskArea e₁ + diskArea e₂) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [indicator_apply]; split_ifs <;> simp
  rw [← lintegral_const_mul' _ _ hw]
  exact lintegral_congr fun φ => (weight_eq J A e₁ e₂ φ).symm

theorem separated_pos : ∀ᵐ q ∂separatedQuantumPairLaw 2 criticalPalmConstant, q.1.1 ∈ Ioi (0 : ℝ) := by
  rw [separated_eq]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have := P189.palm_sigma criticalPalmConstant
  have m : MeasurableSet {q : QuantumPair | q.1.1 ∈ Ioi (0 : ℝ)} := measurable_fst.fst measurableSet_Ioi
  rw [P494.pair_eq]
  refine (Measure.ae_compProd_iff m).2 ?_
  rw [palmParameterLaw, ae_withDensity_iff P494.measurable_palm]
  refine ae_of_all _ fun p hp => ae_of_all _ fun _ => ?_
  by_contra h
  exact hp (by rw [palmDensity]; exact ite_eq_right fun h' => h h'.1)

theorem homogeneous_pos : ∀ᵐ q ∂homogeneousPairLaw 2 criticalPalmConstant, q.1.1 ∈ Ioi (0 : ℝ) := by
  have m : MeasurableSet {q : QuantumPair | q.1.1 ∈ Ioi (0 : ℝ)} := measurable_fst.fst measurableSet_Ioi
  have mw : Measurable fun y : (DiskState × DiskState) × ℝ => P763.pairWeight y.1 := P763.measurable_pairWeight.comp measurable_fst
  rw [homogeneous_eq, ae_map_iff P763.measurable_pairOut.aemeasurable m, ae_withDensity_iff mw]
  refine ae_of_all _ fun y hy => ?_
  have ha := P763.area_nonneg y.1.1
  have hb := P763.area_nonneg y.1.2
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · have a0 : diskArea y.1.1 = 0 := by linarith
    exact absurd (by simp [P763.pairWeight, unitPairWeight, a0]) hy
  · exact Real.rpow_pos_of_pos hs _

theorem scaling : homogeneousPairLaw 2 criticalPalmConstant = separatedQuantumPairLaw 2 criticalPalmConstant := by
  have hU : ⋃ n, {q : QuantumPair | q.1.1 ∈ win n} = {q | q.1.1 ∈ Ioi (0 : ℝ)} := by
    rw [← win_union]; ext q; simp
  have h := Measure.restrict_iUnion_congr.2 fun n => window_eq (J := win n) measurableSet_Icc (win_pos n) (win_finite n)
  rw [hU] at h
  rwa [Measure.restrict_eq_self_of_ae_mem (s := {q : QuantumPair | q.1.1 ∈ Ioi (0 : ℝ)}) homogeneous_pos,
    Measure.restrict_eq_self_of_ae_mem (s := {q : QuantumPair | q.1.1 ∈ Ioi (0 : ℝ)}) separated_pos] at h

/-- The first goal, by name. -/
theorem PairScaling_of : CriticalFK.K22.PairScaling := scaling

#print axioms PairScaling_of
end CriticalFK.P2283
