import CriticalFK.S15StatementsGerms

/-! P341: U8.4 (pp. 144–145), the variance theorem. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P341

/-! ### Variance -/

/-- If the integral over every rectangle vanishes, the function vanishes a.e. -/
theorem ae_zero_of_rect {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsFiniteMeasure μ] (f : α × β → ℝ) (hf : Integrable f μ)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫ p in A ×ˢ B, f p ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have h0 : ∫ p, f p ∂μ = 0 := by
    have := h univ univ MeasurableSet.univ MeasurableSet.univ
    rwa [univ_prod_univ, setIntegral_univ] at this
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    exact h A B hA hB
  | compl t ht ih =>
    have := integral_add_compl ht hf
    rw [ih (measure_lt_top _ _), h0] at this
    simpa using this
  | iUnion g hd hg ih =>
    rw [integral_iUnion hg hd hf.integrableOn]
    simp [ih _ (measure_lt_top _ _)]

/-- The covariance of the residuals vanishes. -/
theorem cov_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : MeasurableSpace Ω) (hF : F ≤ mΩ) (Y₁ Y₂ m₁ m₂ : Ω → ℝ) (M : ℝ)
    (hY₁ : Measurable[mΩ] Y₁) (hY₂ : Measurable[mΩ] Y₂)
    (hm₁ : Measurable[mΩ] m₁) (hm₂ : Measurable[mΩ] m₂)
    (bY₁ : ∀ ω, |Y₁ ω| ≤ M) (bY₂ : ∀ ω, |Y₂ ω| ≤ M)
    (bm₁ : ∀ ω, |m₁ ω| ≤ M) (bm₂ : ∀ ω, |m₂ ω| ≤ M)
    (h₁ : m₁ =ᵐ[P] P[Y₁ | F]) (h₂ : m₂ =ᵐ[P] P[Y₂ | F])
    (h : P[fun ω => Y₁ ω * Y₂ ω | F] =ᵐ[P] fun ω => m₁ ω * m₂ ω) :
    ∫ ω, (Y₁ ω - m₁ ω) * (Y₂ ω - m₂ ω) ∂P = 0 := by
  have bdd : ∀ f g : Ω → ℝ, Measurable[mΩ] f → Measurable[mΩ] g → (∀ ω, |f ω| ≤ M) →
      (∀ ω, |g ω| ≤ M) → Integrable (fun ω => f ω * g ω) P := by
    intro f g hf hg bf bg
    refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable (M * M)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bf ω) (bg ω) (abs_nonneg _) ((abs_nonneg _).trans (bf ω))
  have bdd1 : ∀ f : Ω → ℝ, Measurable[mΩ] f → (∀ ω, |f ω| ≤ M) → Integrable f P :=
    fun f hf bf => Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall bf)
  -- pulling out the conditional mean
  have pull : ∀ X mX n Y : Ω → ℝ, Measurable[mΩ] X → Measurable[mΩ] n → (∀ ω, |X ω| ≤ M) →
      (∀ ω, |n ω| ≤ M) → mX =ᵐ[P] P[X | F] → n =ᵐ[P] P[Y | F] →
      ∫ ω, X ω * n ω ∂P = ∫ ω, mX ω * n ω ∂P := by
    intro X mX n Y hX hn bX bn e1 e2
    have hi : Integrable (X * P[Y | F]) P := by
      refine (bdd X n hX hn bX bn).congr ?_
      filter_upwards [e2] with ω hω
      simp [hω]
    have hp := condExp_mul_of_stronglyMeasurable_right (m := F) (μ := P)
      (stronglyMeasurable_condExp (f := Y)) hi (bdd1 X hX bX)
    calc ∫ ω, X ω * n ω ∂P = ∫ ω, (X * P[Y | F]) ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [e2] with ω hω
          simp [hω]
      _ = ∫ ω, (P[X * P[Y | F] | F]) ω ∂P := (integral_condExp hF).symm
      _ = ∫ ω, mX ω * n ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hp, e1, e2] with ω h1 h2 h3
          rw [h1, Pi.mul_apply, h2, h3]
  have e12 : ∫ ω, Y₁ ω * Y₂ ω ∂P = ∫ ω, m₁ ω * m₂ ω ∂P := by
    rw [← integral_condExp hF]
    exact integral_congr_ae h
  have ea := pull Y₁ m₁ m₂ Y₂ hY₁ hm₂ bY₁ bm₂ h₁ h₂
  have eb := pull Y₂ m₂ m₁ Y₁ hY₂ hm₁ bY₂ bm₁ h₂ h₁
  have i1 := bdd Y₁ Y₂ hY₁ hY₂ bY₁ bY₂
  have i2 := bdd Y₁ m₂ hY₁ hm₂ bY₁ bm₂
  have i3 := bdd Y₂ m₁ hY₂ hm₁ bY₂ bm₁
  have i4 := bdd m₁ m₂ hm₁ hm₂ bm₁ bm₂
  have e : ∀ ω, (Y₁ ω - m₁ ω) * (Y₂ ω - m₂ ω)
      = Y₁ ω * Y₂ ω - Y₁ ω * m₂ ω - Y₂ ω * m₁ ω + m₁ ω * m₂ ω := fun ω => by ring
  have ec : ∫ ω, m₂ ω * m₁ ω ∂P = ∫ ω, m₁ ω * m₂ ω ∂P := by simp only [mul_comm]
  simp only [e]
  rw [integral_add (f := fun ω => Y₁ ω * Y₂ ω - Y₁ ω * m₂ ω - Y₂ ω * m₁ ω)
      ((i1.sub i2).sub i3) i4,
    integral_sub (f := fun ω => Y₁ ω * Y₂ ω - Y₁ ω * m₂ ω) (i1.sub i2) i3, integral_sub i1 i2,
    e12, ea, eb, ec]
  ring

/-- A bounded jointly measurable residual with vanishing covariances is zero. -/
theorem residual_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    [IsFiniteMeasure P] (ν : Measure E) [IsFiniteMeasure ν] (Z : Ω → E → ℝ)
    (hZ : Measurable (Function.uncurry Z)) (M : ℝ) (bZ : ∀ ω x, |Z ω x| ≤ M)
    (h : ∀ᵐ p ∂ν.prod ν, ∫ ω, Z ω p.1 * Z ω p.2 ∂P = 0) :
    Function.uncurry Z =ᵐ[P.prod ν] 0 := by
  have hint : Integrable (Function.uncurry Z) (P.prod ν) :=
    Integrable.of_bound hZ.aestronglyMeasurable M (Eventually.of_forall fun p => bZ p.1 p.2)
  refine ae_zero_of_rect _ _ hint fun A B hA hB => ?_
  let I : Ω → ℝ := fun ω => ∫ x in B, Z ω x ∂ν
  have hImeas : StronglyMeasurable I :=
    hZ.stronglyMeasurable.integral_prod_right (ν := ν.restrict B)
  -- the mean square of the integral over `B`
  have hT : Integrable (fun q : Ω × (E × E) => Z q.1 q.2.1 * Z q.1 q.2.2)
      (P.prod ((ν.restrict B).prod (ν.restrict B))) := by
    have m1 : Measurable fun q : Ω × (E × E) => Z q.1 q.2.1 :=
      hZ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have m2 : Measurable fun q : Ω × (E × E) => Z q.1 q.2.2 :=
      hZ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    refine Integrable.of_bound (m1.mul m2).aestronglyMeasurable (M * M)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bZ _ _) (bZ _ _) (abs_nonneg _) ((abs_nonneg _).trans (bZ q.1 q.2.1))
  have hsq : ∫ ω, I ω * I ω ∂P = 0 := by
    have e1 : ∀ ω, I ω * I ω
        = ∫ p, Z ω p.1 * Z ω p.2 ∂((ν.restrict B).prod (ν.restrict B)) := fun ω =>
      (integral_prod_mul (μ := ν.restrict B) (ν := ν.restrict B) (Z ω) (Z ω)).symm
    simp only [e1]
    rw [integral_integral_swap hT]
    refine integral_eq_zero_of_ae ?_
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae h
  have hI2 : Integrable (fun ω => I ω * I ω) P := by
    refine (hT.integral_prod_left).congr (Eventually.of_forall fun ω => ?_)
    exact integral_prod_mul (μ := ν.restrict B) (ν := ν.restrict B) (Z ω) (Z ω)
  have hI0 : I =ᵐ[P] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (I ω)) hI2).1 hsq
    filter_upwards [this] with ω hω
    exact mul_self_eq_zero.1 hω
  rw [setIntegral_prod _ hint.integrableOn]
  change ∫ ω in A, I ω ∂P = 0
  exact integral_eq_zero_of_ae (ae_restrict_of_ae hI0)

/-- The variance theorem; the conditioning field stands before the ambient one, so that the
ambient one is the instance. -/
theorem variance {Ω : Type*} (F : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Set ℂ) (Y m : Ω → ℂ → ℝ) (hF : F ≤ mΩ)
    (hb : Bornology.IsBounded V) (hY : Measurable (Function.uncurry Y))
    (hYb : ∃ M : ℝ, ∀ ω x, |Y ω x| ≤ M) (hS : S15.SpatialConditionalMean P F V Y m) :
    ∀ᵐ p ∂P.prod (volume.restrict V), Y p.1 p.2 = m p.1 p.2 := by
  obtain ⟨M₁, hM₁⟩ := hYb
  obtain ⟨hm, ⟨M₂, hM₂⟩, h1, h2⟩ := hS
  let M := max M₁ M₂
  have bY : ∀ ω x, |Y ω x| ≤ M := fun ω x => (hM₁ ω x).trans (le_max_left _ _)
  have bm : ∀ ω x, |m ω x| ≤ M := fun ω x => (hM₂ ω x).trans (le_max_right _ _)
  have : IsFiniteMeasure (volume.restrict V : Measure ℂ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set ν : Measure ℂ := volume.restrict V with hν
  have hne : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2 := by
    have hd : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.ae_prod_iff_ae_ae hd]
    exact Eventually.of_forall fun x => (Measure.ae_ne ν x).mono fun y hy => hy.symm
  have hcov : ∀ᵐ p ∂ν.prod ν,
      ∫ ω, (Y ω p.1 - m ω p.1) * (Y ω p.2 - m ω p.2) ∂P = 0 := by
    filter_upwards [hne, h2, Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with p hp h hx hy
    have s : ∀ (f : Ω → ℂ → ℝ), Measurable (Function.uncurry f) → ∀ x,
        Measurable fun ω => f ω x := fun f hf x => hf.comp measurable_prodMk_right
    exact cov_zero P F hF _ _ _ _ M (s Y hY _) (s Y hY _) (s m hm _) (s m hm _)
      (fun ω => bY ω _) (fun ω => bY ω _) (fun ω => bm ω _) (fun ω => bm ω _) hx hy (h hp)
  have hz := residual_zero P ν (fun ω x => Y ω x - m ω x) (hY.sub hm) (M + M)
    (fun ω x => (abs_sub _ _).trans (add_le_add (bY ω x) (bm ω x))) hcov
  filter_upwards [hz] with p hp
  exact sub_eq_zero.1 hp

theorem U8_4_variance_of : CriticalFK.S15.U8_4_variance :=
  fun Ω mΩ P hP F V Y m hF _ hb hY hYb hS =>
    @variance Ω F mΩ P hP V Y m hF hb hY hYb hS

end CriticalFK.P341
