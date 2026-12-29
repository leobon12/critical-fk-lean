import CriticalFK.P161PeelWord

/-! The peeling word measures and the weighted reference walk agree. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators Classical
namespace CriticalFK.P161
open F10 F14 S08

lemma forget_measurable (n : ℕ) :
    Measurable (fun (u : Fin n → Step) (i : Fin n) => forgetStep (u i)) := by
  have h : Measurable forgetStep := Measurable.of_discrete
  refine Measurable.of_eval fun i => ?_
  exact h.comp (measurable_pi_apply i)

lemma increment_apply (b : SideLengths) (n : ℕ) (w : Fin n → RawMove) :
    peelingIncrementLaw b n {w} =
      ∑' u : List Step, if u.map forgetStep = List.ofFn w then peelWordMass b u else 0 := by
  have hs := forget_measurable n (measurableSet_singleton w)
  rw [peelingIncrementLaw, Measure.map_apply (forget_measurable n) (measurableSet_singleton w),
    peelWordLaw, Measure.sum_apply _ hs]
  have hsupp : Function.support (fun u : List Step =>
      if u.map forgetStep = List.ofFn w then peelWordMass b u else 0) ⊆
      Set.range (List.ofFn : (Fin n → Step) → List Step) := by
    intro u hu
    have h : u.map forgetStep = List.ofFn w := by
      by_contra h; exact hu (ite_eq_right h)
    have hl : u.length = n := by simpa using congrArg List.length h
    subst hl
    exact ⟨u.get, List.ofFn_get u⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  refine tsum_congr fun u => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, List.map_ofFn]
  by_cases h : forgetStep ∘ u = w
  · rw [ite_eq_left (by rw [h]), indicator_of_mem (by exact h), Pi.one_apply, mul_one]
  · rw [ite_eq_right (fun h' => h (List.ofFn_injective h')), indicator_of_notMem (by exact h),
      mul_zero]

/-- The exact finite path identity. -/
theorem increment_singleton (hr : S03.E3_3) (b : SideLengths) (n : ℕ) (w : Fin n → RawMove) :
    peelingIncrementLaw b n {w} =
      (∏ i, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (w i))) *
        wordLikelihood S03.f b w := by
  rw [increment_apply, word_sum hr, List.map_ofFn, List.prod_ofFn]
  rfl

lemma rawMove_singleton (a : RawMove) : rawMoveLaw S03.cStar S03.f S03.gTilde {a} =
    ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) := by
  rw [rawMoveLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp
  · intro c hc; simp [hc]

lemma rawMove_probability (hr : S03.E3_3) :
    IsProbabilityMeasure (rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  refine ⟨?_⟩
  rw [rawMoveLaw, Measure.sum_apply _ MeasurableSet.univ, ← move_sum hr]
  exact tsum_congr fun a => by simp

theorem increment_eq_weighted (hr : S03.E3_3) (b : SideLengths) (n : ℕ) :
    peelingIncrementLaw b n = weightedWordLaw S03.cStar S03.f S03.gTilde b n := by
  have := rawMove_probability hr
  refine Measure.ext_of_singleton fun w => ?_
  rw [increment_singleton hr, weightedWordLaw, withDensity_apply _ (measurableSet_singleton w),
    lintegral_singleton, rawWordLaw, Measure.pi_singleton, mul_comm]
  simp_rw [rawMove_singleton]

lemma range_two_sides (F : ℕ → ℝ≥0∞) (L R : ℕ) (hF : ∀ i ≤ L + R, F (L + R - i) = F i) :
    (∑ i ∈ Finset.range (L - 1), F i) + ∑ i ∈ Finset.range (R - 1), F i ≤
      ∑ i ∈ Finset.range (L + R + 1), F i := by
  rw [show L + R + 1 = L + (R + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun x => F (L + x)) (R + 1)]
  refine add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) ?_
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (show R - 1 ≤ R + 1 by omega))).trans
    (Finset.sum_le_sum fun i hi => ?_)
  have := Finset.mem_range.mp hi
  rw [← hF i (by omega)]
  apply le_of_eq; congr 1; omega

lemma ratio_nu (hr : S03.E3_3) (a b : ℕ) :
    ENNReal.ofReal (S03.f a / S03.f b) = nu a * (nu b)⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (f_pos hr b), ENNReal.div_eq_inv_mul, mul_comm]; rfl

lemma cont_bridge (hr : S03.E3_3) (b : SideLengths) (a : Side) (j : ℕ) :
    cont b (fun _ => 1) (moveStep (a, -(j : ℤ) - 2)) =
      if j + 2 ≤ b.get a then nu (b.perimeter - 2 - j) * (nu b.perimeter)⁻¹ else 0 := by
  have hm : moveStep (a, -(j : ℤ) - 2) = .bridge a j := by
    rw [moveStep, ite_eq_left (by dsimp only; omega)]; congr 1; dsimp only; omega
  rw [hm]
  unfold cont
  simp only [lengthStep]
  by_cases h : j + 2 ≤ b.get a
  · simp only [h, ite_true, mul_one]
    rw [ratio_nu hr]
    congr 2
    cases a <;> simp only [SideLengths.get, SideLengths.set, SideLengths.perimeter] at h ⊢ <;> omega
  · simp [h]

lemma cont_ring_le (hr : S03.E3_3) (b : SideLengths) (a : Side) (k : ℕ) :
    cont b (fun _ => 1) (moveStep (a, (k : ℤ) - 1)) ≤
      nu (b.perimeter + k - 1) * (nu b.perimeter)⁻¹ := by
  have hm : moveStep (a, (k : ℤ) - 1) = .face a (List.replicate (k + 1) 0) := by
    rw [moveStep, ite_eq_right (by dsimp only; omega)]; congr 2; dsimp only; omega
  rw [hm]
  unfold cont
  simp only [lengthStep, List.length_replicate]
  by_cases h : 0 < k + 1 ∧ 2 ≤ b.get a + (k + 1)
  · simp only [h, and_self, ite_true, mul_one]
    rw [ratio_nu hr]
    apply le_of_eq; congr 2
    cases a <;> simp only [SideLengths.get, SideLengths.set, SideLengths.perimeter] at h ⊢ <;> omega
  · rw [ite_eq_right h]; exact zero_le

/-- The step kernel in terms of the forgotten moves. -/
lemma stepLaw_univ (hr : S03.E3_3) (b : SideLengths) : peelStepLaw b univ =
    ∑' a : RawMove, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) *
      cont b (fun _ => 1) (moveStep a) := by
  rw [peelStepLaw, Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ s : Step, (peelStepMass b s • Measure.dirac s) univ =
      ∑' a : RawMove, if forgetStep s = a then stepTerm b (fun _ => 1) s else 0 := by
    intro s
    rw [tsum_eq_single (forgetStep s) (fun a ha => ite_eq_right (Ne.symm ha)), ite_eq_left rfl,
      ← stepMass_eq hr, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    unfold peelStepMass
    cases lengthStep b s <;> simp
  rw [tsum_congr h, ENNReal.tsum_comm]
  exact tsum_congr fun a => step_sum hr b _ a

lemma bridge_part (hr : S03.E3_3) (b : SideLengths) (a : Side) :
    (∑' j : ℕ, 1 / 8 * nu j * cont b (fun _ => 1) (moveStep (a, -(j : ℤ) - 2))) =
      1 / 8 * (∑ j ∈ Finset.range (b.get a - 1), nu j * nu (b.perimeter - 2 - j)) *
        (nu b.perimeter)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range (b.get a - 1))]
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [cont_bridge hr, ite_eq_left (by have := Finset.mem_range.mp hj; omega)]; ring
  · intro j hj
    rw [cont_bridge hr, ite_eq_right (by rw [Finset.mem_range] at hj; omega), mul_zero]

lemma ring_part (hr : S03.E3_3) (b : SideLengths) (a : Side) :
    (∑' k : ℕ, 1 / 8 * runMass (k + 1) * cont b (fun _ => 1) (moveStep (a, (k : ℤ) - 1))) ≤
      1 / 8 * (∑' k : ℕ, runMass (k + 1) * nu (b.perimeter + k - 1)) * (nu b.perimeter)⁻¹ := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  calc _ ≤ 1 / 8 * runMass (k + 1) * (nu (b.perimeter + k - 1) * (nu b.perimeter)⁻¹) :=
        mul_le_mul_right (cont_ring_le hr b a k) _
    _ = _ := by ring

lemma nu_recursion (hr : S03.E3_3) (b : SideLengths) : nu b.perimeter =
    1 / 8 * (∑ i ∈ Finset.range (b.left + b.right + 1), nu i * nu (b.perimeter - 2 - i)) +
      1 / 4 * ∑' k : ℕ, runMass (k + 1) * nu (b.perimeter + k - 1) := by
  conv_lhs => rw [← nu_fixed hr]
  rw [diskStep, ite_eq_right (by unfold SideLengths.perimeter; omega)]
  congr 2
  refine tsum_congr fun k => ?_
  rw [runMass_eq hr, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [coe_nbKernel]

/-- One step loses mass only by stopping before the target. -/
theorem stepLaw_le_one (hr : S03.E3_3) (b : SideLengths) : peelStepLaw b univ ≤ 1 := by
  rw [stepLaw_univ hr, ENNReal.tsum_prod', tsum_side, tsum_int, tsum_int]
  simp only [moveWeight, side_bridge_E, side_face_E hr, bridge_part hr]
  set Y := ∑' k : ℕ, runMass (k + 1) * nu (b.perimeter + k - 1) with hY
  set F : ℕ → ℝ≥0∞ := fun j => nu j * nu (b.perimeter - 2 - j) with hF
  have hS : b.perimeter - 2 = b.left + b.right := by unfold SideLengths.perimeter; omega
  have h1 : (∑ i ∈ Finset.range (b.left - 1), F i) + ∑ i ∈ Finset.range (b.right - 1), F i ≤
      ∑ i ∈ Finset.range (b.left + b.right + 1), F i := by
    refine range_two_sides F _ _ fun i hi => ?_
    simp only [hF, hS]
    rw [show b.left + b.right - (b.left + b.right - i) = i by omega, mul_comm]
  have hquarter : (1 / 8 : ℝ≥0∞) + 1 / 8 = 1 / 4 := by
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1 / 8 : ℝ≥0) + 1 / 8 = 1 / 4 by norm_num)
  have hn0 : nu b.perimeter ≠ 0 := (ENNReal.ofReal_pos.mpr (f_pos hr _)).ne'
  have hnt : nu b.perimeter ≠ ⊤ := ENNReal.ofReal_ne_top
  calc _ ≤ (1 / 8 * (∑ i ∈ Finset.range (b.left - 1), F i) * (nu b.perimeter)⁻¹ +
          1 / 8 * Y * (nu b.perimeter)⁻¹) +
        (1 / 8 * (∑ i ∈ Finset.range (b.right - 1), F i) * (nu b.perimeter)⁻¹ +
          1 / 8 * Y * (nu b.perimeter)⁻¹) := by
        exact add_le_add (add_le_add le_rfl (ring_part hr b .left))
          (add_le_add le_rfl (ring_part hr b .right))
    _ = (1 / 8 * ((∑ i ∈ Finset.range (b.left - 1), F i) +
          ∑ i ∈ Finset.range (b.right - 1), F i) + (1 / 8 + 1 / 8) * Y) * (nu b.perimeter)⁻¹ := by ring
    _ ≤ nu b.perimeter * (nu b.perimeter)⁻¹ := by
        refine mul_le_mul_left ?_ _
        conv_rhs => rw [nu_recursion hr]
        rw [hquarter]
        exact add_le_add (mul_le_mul_right h1 _) le_rfl
    _ = 1 := ENNReal.mul_inv_cancel hn0 hnt

end CriticalFK.P161
