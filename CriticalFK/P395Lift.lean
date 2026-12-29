import CriticalFK.S20StatementsEntropy

/-! P395: `E10_1` and `U10_3_liftEntropy` (pp.181–182): the density of the lift with
respect to counting measure and with respect to uniform candidate addresses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory CriticalFK.S20
open scoped ENNReal Topology
namespace CriticalFK.P395

section Uniform
variable {A : Type*} [MeasurableSpace A]

instance uniformOn_finite (s : Finset A) : IsFiniteMeasure (S20.uniformOn s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [S20.uniformOn, Finset.sum_empty, smul_zero]; infer_instance
  · refine ⟨?_⟩
    simp only [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by simpa using hs)) (by simp)

theorem uniformOn_prob {s : Finset A} (hs : s.Nonempty) : IsProbabilityMeasure (S20.uniformOn s) := by
  refine ⟨?_⟩
  simp only [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
    Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hs.ne_empty) (by simp)

instance tupleUniform_finite (s : Finset A) (d : ℕ) : IsFiniteMeasure (tupleUniform s d) := by
  unfold tupleUniform; infer_instance

theorem tupleUniform_prob {s : Finset A} (hs : s.Nonempty) (d : ℕ) :
    IsProbabilityMeasure (tupleUniform s d) := by
  have := uniformOn_prob hs
  unfold tupleUniform; infer_instance

open Classical in
/-- The counting density of an ordered sample with replacement. -/
def tupleDensity (s : Finset A) (d : ℕ) (a : Fin d → A) : ℝ≥0∞ :=
  if ∀ i, a i ∈ s then ((s.card : ℝ≥0∞) ^ d)⁻¹ else 0

variable [Countable A] [MeasurableSingletonClass A]

theorem tupleUniform_eq (s : Finset A) (d : ℕ) :
    tupleUniform s d = Measure.count.withDensity (tupleDensity s d) := by
  classical
  refine Measure.ext_of_singleton fun a => ?_
  rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul]
  have h1 : ∀ b, S20.uniformOn s {b} = if b ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
    intro b
    simp [S20.uniformOn, Measure.finsetSum_apply, Set.indicator_apply]
  rw [tupleUniform, Measure.pi_singleton]
  simp only [h1, tupleDensity]
  split_ifs with h
  · simp [h, ENNReal.inv_pow]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Uniform

section Lift
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [Countable A] [MeasurableSingletonClass A]
  {P : Measure X} {E : Set X} {bad : X → Finset A} {d : ℕ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Every function of the finite set of bad addresses is measurable. -/
theorem measurable_comp_bad {β : Type*} [MeasurableSpace β]
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (F : Finset A → β) :
    Measurable fun x => F (bad x) := by
  let _ : MeasurableSpace (Finset A) := ⊤
  have h : Measurable bad := by
    refine measurable_to_countable' fun s => ?_
    have : bad ⁻¹' {s} = ⋂ a, {x | a ∈ bad x ↔ a ∈ s} := by
      ext x; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun a => ?_
    by_cases ha : a ∈ s
    · simpa [ha] using hbad a
    · have h2 : {x | a ∈ bad x ↔ a ∈ s} = {x | a ∈ bad x}ᶜ := by ext x; simp [ha]
      rw [h2]; exact (hbad a).compl
  exact measurable_from_top.comp h

theorem measurableSet_support (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) :
    MeasurableSet {z : X × (Fin d → A) | z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1} := by
  have h : {z : X × (Fin d → A) | z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1} =
      Prod.fst ⁻¹' E ∩ ⋂ i, ⋃ a, ({z : X × (Fin d → A) | z.2 i = a} ∩ Prod.fst ⁻¹' {x | a ∈ bad x}) := by
    ext z; simp
  rw [h]
  refine (measurable_fst hE).inter (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun a => ?_)
  have hm : Measurable fun z : X × (Fin d → A) => z.2 i := by fun_prop
  exact (hm (measurableSet_singleton a)).inter (measurable_fst (hbad a))

theorem measurable_liftDensity (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) : Measurable (liftDensity P E bad d) := by
  classical
  unfold liftDensity
  exact Measurable.ite (measurableSet_support hE hbad)
    ((measurable_comp_bad hbad fun s => (P E * (s.card : ℝ≥0∞) ^ d)⁻¹).comp measurable_fst)
    measurable_const

omit [MeasurableSingletonClass A] in
theorem measurable_lift_kernel (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) :
    Measurable fun x => (tupleUniform (bad x) d).map (fun a => (x, a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let κ : Kernel X (Fin d → A) :=
    ⟨fun x => tupleUniform (bad x) d, measurable_comp_bad hbad fun s => tupleUniform s d⟩
  have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs
    (fun x => tupleUniform_finite (bad x) d)
  have e : (fun x => (tupleUniform (bad x) d).map (fun a => (x, a)) s) =
      fun x => κ x (Prod.mk x ⁻¹' s) :=
    funext fun x => Measure.map_apply measurable_prodMk_left hs
  rw [e]
  exact h

theorem lift_eq_withDensity [IsProbabilityMeasure P] (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hPE : P E ≠ 0) :
    badAddressLift P E bad d =
      (P.prod Measure.count).withDensity (liftDensity P E bad d) := by
  classical
  have hdm := measurable_liftDensity (P := P) (d := d) hE hbad
  refine Measure.ext fun s hs => ?_
  rw [badAddressLift, Measure.bind_apply hs (measurable_lift_kernel hbad).aemeasurable,
    conditioned, lintegral_smul_measure, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hdm.indicator hs).aemeasurable, ← lintegral_indicator hE, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hPE)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · have ht : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    rw [indicator_of_mem hx, Measure.map_apply measurable_prodMk_left hs, tupleUniform_eq,
      withDensity_apply _ ht, ← lintegral_indicator ht,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hPE)]
    refine lintegral_congr fun a => ?_
    by_cases ha : (x, a) ∈ s
    · rw [indicator_of_mem (show a ∈ Prod.mk x ⁻¹' s from ha), indicator_of_mem ha]
      by_cases hb : ∀ i, a i ∈ bad x
      · simp only [tupleDensity, liftDensity, hx, hb, implies_true, and_self, ite_true]
        rw [ENNReal.mul_inv (Or.inl hPE) (Or.inl (measure_ne_top _ _))]
      · simp [tupleDensity, liftDensity, hb]
    · rw [indicator_of_notMem (show a ∉ Prod.mk x ⁻¹' s from ha), indicator_of_notMem ha, mul_zero]
  · rw [indicator_of_notMem hx, mul_zero]
    symm
    rw [lintegral_eq_zero_iff' (Measurable.of_discrete).aemeasurable]
    refine Eventually.of_forall fun a => ?_
    simp [Set.indicator_apply, liftDensity, hx]

theorem lift_prob [IsProbabilityMeasure P] (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hne : ∀ x ∈ E, (bad x).Nonempty)
    (hPE : P E ≠ 0) : IsProbabilityMeasure (badAddressLift P E bad d) := by
  refine ⟨?_⟩
  rw [badAddressLift, Measure.bind_apply .univ (measurable_lift_kernel hbad).aemeasurable,
    conditioned, lintegral_smul_measure, smul_eq_mul]
  have h : ∀ x ∈ E, (tupleUniform (bad x) d).map (fun a => (x, a)) univ = 1 := fun x hx => by
    have := tupleUniform_prob (hne x hx) d
    rw [Measure.map_apply measurable_prodMk_left .univ, preimage_univ, measure_univ]
  rw [setLIntegral_congr_fun hE h, setLIntegral_one]
  exact ENNReal.inv_mul_cancel hPE (measure_ne_top _ _)

theorem lift_support [IsProbabilityMeasure P] (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hPE : P E ≠ 0) :
    ∀ᵐ z ∂badAddressLift P E bad d, z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1 := by
  classical
  rw [lift_eq_withDensity hE hbad hPE, ae_withDensity_iff (measurable_liftDensity hE hbad)]
  refine Eventually.of_forall fun z hz => ?_
  by_contra h
  exact hz (by unfold liftDensity; exact ite_eq_right h)

end Lift

theorem E10_1_of : CriticalFK.S20.E10_1 := by
  classical
  intro X A _ _ _ _ P _ E bad candidates d h t hE hbad _ _ ht hPE hcard
  have hPE0 : P E ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hPE)
  have hne : ∀ x ∈ E, (bad x).Nonempty := fun x hx => Finset.card_pos.1 (by
    exact_mod_cast (Real.exp_pos t).trans (hcard x hx))
  refine ⟨lift_prob hE hbad hne hPE0, measurable_liftDensity hE hbad,
    lift_eq_withDensity hE hbad hPE0, fun z => ?_, lift_support hE hbad hPE0⟩
  unfold liftDensity
  split_ifs with hz
  · have h1 : ENNReal.ofReal (Real.exp t) ≤ ((bad z.1).card : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hcard _ hz.1).le
    calc (P E * ((bad z.1).card : ℝ≥0∞) ^ d)⁻¹
        ≤ (ENNReal.ofReal (Real.exp (-h)) * ENNReal.ofReal (Real.exp t) ^ d)⁻¹ :=
          ENNReal.inv_le_inv.2 (mul_le_mul' hPE (pow_le_pow_left₀ (zero_le) h1 d))
      _ = ENNReal.ofReal (Real.exp (h - d * t)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_add,
            ← Real.exp_neg]
          congr 2; ring
  · exact zero_le

end CriticalFK.P395
