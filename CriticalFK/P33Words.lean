import CriticalFK.P33Symbol
import Mathlib.MeasureTheory.Integral.Pi

/-! Step laws, word laws and their characteristic functions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

local instance fintypeSide : Fintype F14.Side := ⟨{.left, .right}, fun s => by cases s <;> simp⟩

lemma sum_side {M : Type*} [AddCommMonoid M] (f : F14.Side → M) : ∑ s, f s = f .left + f .right := by
  change ∑ s ∈ ({.left, .right} : Finset F14.Side), f s = _
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]

lemma LogTail.tsum_ofReal (h : LogTail w) : ∑' d : ℤ, ENNReal.ofReal (w d) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h.nonneg h.total.summable, h.total.tsum_eq]

lemma LogTail.isProbabilityMeasure_move (h : LogTail w) : IsProbabilityMeasure (moveLaw w) := by
  refine ⟨?_⟩
  unfold moveLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_prod' (f := fun a : F14.Side × ℤ => ENNReal.ofReal (w a.2)), tsum_fintype, sum_side]
  simp only [h.tsum_ofReal]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma LogTail.isProbabilityMeasure_signed (h : LogTail w) : IsProbabilityMeasure (signedLaw w) := by
  refine ⟨?_⟩
  unfold signedLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by have := h.nonneg d; positivity)
    (h.total.summable.mul_left 2), tsum_mul_left, h.total.tsum_eq]
  norm_num

lemma LogTail.isProbabilityMeasure_word (h : LogTail w) (n : ℕ) : IsProbabilityMeasure (wordLaw w n) := by
  have := h.isProbabilityMeasure_move
  unfold wordLaw; infer_instance

lemma signedLaw_singleton (d : ℤ) : signedLaw w {d} = ENNReal.ofReal (2 * w d) := by
  unfold signedLaw
  rw [Measure.sum_smul_dirac_singleton]

lemma moveLaw_singleton (a : S08.RawMove) : moveLaw w {a} = ENNReal.ofReal (w a.2) := by
  unfold moveLaw
  rw [Measure.sum_smul_dirac_singleton]

lemma LogTail.char_signed (h : LogTail w) (θ : ℝ) :
    ∫ d, ph (θ * d) ∂signedLaw w = 2 * symb w θ := by
  have := h.isProbabilityMeasure_signed
  rw [integral_countable (Integrable.of_bound (C := 1)
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun d => by simp))]
  unfold symb
  rw [← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [measureReal_def, signedLaw_singleton, ENNReal.toReal_ofReal (by have := h.nonneg d; positivity),
    Complex.real_smul]
  push_cast; ring

lemma LogTail.char_move (h : LogTail w) (θ : ℝ × ℝ) :
    ∫ a, ph (θ.1 * (S08.rawVector a).1 + θ.2 * (S08.rawVector a).2) ∂moveLaw w =
      symb w θ.1 + symb w θ.2 := by
  have := h.isProbabilityMeasure_move
  have hint : Integrable (fun a : S08.RawMove =>
      ph (θ.1 * (S08.rawVector a).1 + θ.2 * (S08.rawVector a).2)) (moveLaw w) :=
    Integrable.of_bound (C := 1)
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun d => by simp)
  have hs : Summable (fun a : F14.Side × ℤ => (moveLaw w).real {a} •
      ph (θ.1 * (S08.rawVector a).1 + θ.2 * (S08.rawVector a).2)) := by
    refine Summable.of_norm_bounded (g := fun a : F14.Side × ℤ => w a.2) ?_ fun a => ?_
    · exact (summable_prod_of_nonneg (fun a => h.nonneg a.2)).2
        ⟨fun _ => h.total.summable, (hasSum_fintype _).summable⟩
    · rw [measureReal_def, moveLaw_singleton, ENNReal.toReal_ofReal (h.nonneg _), norm_smul,
        norm_ph, mul_one, Real.norm_of_nonneg (h.nonneg _)]
  rw [integral_countable hint]
  change ∑' a : F14.Side × ℤ, _ = _
  rw [hs.tsum_prod' (fun s => hs.comp_injective (Prod.mk_right_injective s)), tsum_fintype, sum_side]
  unfold symb
  congr 1 <;> refine tsum_congr fun d => ?_ <;>
    rw [measureReal_def, moveLaw_singleton, ENNReal.toReal_ofReal (h.nonneg _), Complex.real_smul] <;>
    simp [S08.rawVector]

lemma ph_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ph (∑ i ∈ s, f i) = ∏ i ∈ s, ph (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ph_add, ih]

lemma integerEndpoint_fst {n : ℕ} (v : Fin n → S08.RawMove) :
    ((S12.integerEndpoint v).1 : ℝ) = ∑ i, (S08.rawVector (v i)).1 := by
  unfold S12.integerEndpoint
  rw [Prod.fst_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases v i with ⟨s, d⟩; cases s <;> simp [S08.rawVector]

lemma integerEndpoint_snd {n : ℕ} (v : Fin n → S08.RawMove) :
    ((S12.integerEndpoint v).2 : ℝ) = ∑ i, (S08.rawVector (v i)).2 := by
  unfold S12.integerEndpoint
  rw [Prod.snd_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases v i with ⟨s, d⟩; cases s <;> simp [S08.rawVector]

theorem LogTail.char_word (h : LogTail w) (n : ℕ) (θ : ℝ × ℝ) :
    ∫ v, ph (θ.1 * (S12.integerEndpoint v).1 + θ.2 * (S12.integerEndpoint v).2) ∂wordLaw w n =
      (symb w θ.1 + symb w θ.2) ^ n := by
  have := h.isProbabilityMeasure_move
  rw [← h.char_move θ]
  have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := moveLaw w)
    (fun a : S08.RawMove => ph (θ.1 * (S08.rawVector a).1 + θ.2 * (S08.rawVector a).2))
  rw [Fintype.card_fin] at this
  rw [← this]
  unfold wordLaw
  congr 1; funext v
  rw [← ph_sum, integerEndpoint_fst, integerEndpoint_snd, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_add_distrib]

theorem LogTail.char_signed_word (h : LogTail w) (n : ℕ) (θ : ℝ) :
    ∫ v : Fin n → ℤ, ph (θ * (∑ i, v i : ℤ)) ∂Measure.pi (fun _ => signedLaw w) =
      (2 * symb w θ) ^ n := by
  have := h.isProbabilityMeasure_signed
  rw [← h.char_signed θ]
  have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := signedLaw w) (fun a : ℤ => ph (θ * a))
  rw [Fintype.card_fin] at this
  rw [← this]
  congr 1; funext v
  rw [← ph_sum]; push_cast; rw [Finset.mul_sum]

/-- Fourier transform of the Cauchy law with scale `π t / 2`. -/
def target (t u : ℝ) : ℂ := Complex.exp (-(((Real.pi * t / 2 : ℝ) : ℂ) * |u|))

/-- The rescaled characteristic function of the walk, cut off outside the torus. -/
def box2 (w : ℤ → ℝ) (P : ℝ) (n : ℕ) (u : ℝ × ℝ) : ℂ :=
  (torus ×ˢ torus).indicator (fun θ : ℝ × ℝ => (symb w θ.1 + symb w θ.2) ^ n) (P⁻¹ • u)

def box1 (w : ℤ → ℝ) (P : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  torus.indicator (fun θ : ℝ => (2 * symb w θ) ^ n) (P⁻¹ • u)

def gap2 (w : ℤ → ℝ) (P : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ℝ × ℝ, ‖box2 w P n u - target t u.1 * target t u.2‖

def gap1 (w : ℤ → ℝ) (P : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, ‖box1 w P n u - target (2 * t) u‖

lemma norm_target (t u : ℝ) : ‖target t u‖ = Real.exp (-(Real.pi * t / 2 * |u|)) := by
  unfold target; rw [Complex.norm_exp]; congr 1; simp

lemma continuous_target (t : ℝ) : Continuous (target t) := by unfold target; fun_prop

lemma measurable_box2 (hw : Continuous (symb w)) (P : ℝ) (n : ℕ) : Measurable (box2 w P n) := by
  unfold box2
  refine Measurable.comp (g := (torus ×ˢ torus).indicator _) ?_ (measurable_const_smul P⁻¹)
  refine Measurable.indicator ?_ (measurableSet_Icc.prod measurableSet_Icc)
  exact (((hw.comp continuous_fst).add (hw.comp continuous_snd)).pow n).measurable

lemma measurable_box1 (hw : Continuous (symb w)) (P : ℝ) (n : ℕ) : Measurable (box1 w P n) := by
  unfold box1
  refine Measurable.comp (g := torus.indicator _) ?_ (measurable_const_smul P⁻¹)
  exact ((continuous_const.mul hw).pow n).measurable.indicator measurableSet_Icc

end CriticalFK.P33
