import CriticalFK.P511Topology

/-! Finite interval averaging, including empty intervals and zero-mass lifts. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1266

lemma uniform_mass_le_one {A : Type*} [MeasurableSpace A] (s : Finset A) :
    S20.uniformOn s univ ≤ 1 := by
  simp only [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply,
    measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

lemma tuple_mass_le_one {A : Type*} [MeasurableSpace A] (s : Finset A) (d : ℕ) :
    S20.tupleUniform s d univ ≤ 1 := by
  rw [S20.tupleUniform, Measure.pi_univ]
  exact Finset.prod_le_one fun _ _ => uniform_mass_le_one s

lemma lift_mass_le_one {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]
    (P : Measure X) (E : Set X) (bad : X → Finset A) (d : ℕ)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) :
    S20.badAddressLift P E bad d univ ≤ 1 := by
  rw [S20.badAddressLift,
    Measure.bind_apply .univ (P395.measurable_lift_kernel hbad).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : X, 1 ∂S20.conditioned P E := by
      apply lintegral_mono
      intro x
      change (S20.tupleUniform (bad x) d).map (Prod.mk x) univ ≤ 1
      rw [Measure.map_apply measurable_prodMk_left .univ, preimage_univ]
      exact tuple_mass_le_one _ _
    _ ≤ 1 := by
      simpa [S20.conditioned, Measure.smul_apply, smul_eq_mul] using
        ENNReal.inv_mul_le_one (P E)

lemma integral_uniform (s : Finset ℤ) (g : ℤ → ℝ) :
    (∫ l, g l ∂S20.uniformOn s) = (s.card : ℝ)⁻¹ * ∑ l ∈ s, g l := by
  rw [S20.uniformOn, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp

lemma sum_shift_sub (a b : ℤ) (hab : a ≤ b) (g : ℤ → ℝ) :
    (∑ l ∈ Finset.Icc a b, g (l + 1)) - ∑ l ∈ Finset.Icc a b, g l =
      g (b + 1) - g a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : a ≤ b + 1)]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    linarith

lemma uniform_shift_bound (a b : ℤ) (g : ℤ → ℝ) (C : ℝ)
    (hg : ∀ l, ‖g l‖ ≤ C) :
    ‖(∫ l, g (l + 1) ∂S20.uniformOn (Finset.Icc a b)) -
      ∫ l, g l ∂S20.uniformOn (Finset.Icc a b)‖ ≤
        (2 * C) * ((Finset.Icc a b).card : ℝ)⁻¹ := by
  rw [integral_uniform, integral_uniform, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((Finset.Icc a b).card : ℝ)⁻¹)]
  by_cases hab : a ≤ b
  · rw [sum_shift_sub a b hab]
    calc
      _ ≤ ((Finset.Icc a b).card : ℝ)⁻¹ * (2 * C) := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith [hg (b + 1), hg a])
      _ = _ := mul_comm _ _
  · simp [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab)]

lemma integral_prod_uniform {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (s : Finset ℤ) (F : X × ℤ → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ z, F z ∂P.prod (S20.uniformOn s)) =
      ∫ l, (∫ x, F (x,l) ∂P) ∂S20.uniformOn s := by
  exact integral_prod_symm F
    (Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC))

lemma prod_uniform_shift_bound {X : Type*} [MeasurableSpace X]
    (P : Measure X) (hP : P univ ≤ 1) (a b : ℤ) (F : X × ℤ → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖F z‖ ≤ C) :
    ‖(∫ z, F (z.1,z.2 + 1) ∂P.prod (S20.uniformOn (Finset.Icc a b))) -
      ∫ z, F z ∂P.prod (S20.uniformOn (Finset.Icc a b))‖ ≤
        (2 * C) * ((Finset.Icc a b).card : ℝ)⁻¹ := by
  haveI : IsFiniteMeasure P := ⟨hP.trans_lt (by simp)⟩
  have hs : Measurable (fun z : X × ℤ => (z.1,z.2 + 1)) :=
    measurable_fst.prodMk (measurable_snd.add_const 1)
  rw [integral_prod_uniform P _ (fun z => F (z.1,z.2 + 1)) (hF.comp hs)
      C (fun z => hbound _),
    integral_prod_uniform P _ F hF C hbound]
  apply uniform_shift_bound a b (fun l => ∫ x, F (x,l) ∂P) C
  intro l
  calc
    _ ≤ C * P.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => hbound (x,l))
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (by simpa [measureReal_def] using ENNReal.toReal_mono (by simp) hP) hC
    _ = C := mul_one _

end CriticalFK.P1266
