import CriticalFK.P02Definitions
import IGBlueprint.Lib.N25_2FieldBasics
import SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale.Smoothing

/-! Exact all-height versions. These algebraic/measurable lemmas do not assume
critical topology and do not select an essential value or integrate a distance. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02
open SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale

variable {U : Window}

theorem shift_eq_localShift (h : Fld U) (c : ℝ) : shift h c = localShift U h c := by
  apply DFunLike.ext
  intro φ
  change h φ + regular U (fun _ => c) φ = _
  rw [IGBlueprint.Lib.N25_2.regular_apply
    ((locallyIntegrable_const c).locallyIntegrableOn _), integral_const_mul,
    localShift_apply]
  ring

theorem shift_apply (h : Fld U) (c : ℝ) (φ : Test U) :
    shift h c φ = h φ + c * ∫ z : ℂ, φ z := by
  rw [shift_eq_localShift, localShift_apply, mul_comm]

theorem measurable_shift : Measurable (fun p : Fld U × ℝ => shift p.1 p.2) := by
  simpa only [shift_eq_localShift] using measurable_localShift U

/-- A concrete representative modulo constants, using any chosen unit test. -/
def centered (ρ : Test U) (h : Fld U) : Fld U := shift h (-h ρ)

theorem centered_apply (ρ : Test U) (h : Fld U) (φ : Test U) :
    centered ρ h φ = h φ - h ρ * ∫ z : ℂ, φ z := by
  rw [centered, shift_apply]
  ring

theorem measurable_centered (ρ : Test U) : Measurable (centered ρ) :=
  measurable_shift.comp (measurable_id.prodMk (LQGMetric.measurable_distOn_apply ρ).neg)

theorem centered_shift (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (h : Fld U) (c : ℝ) : centered ρ (shift h c) = centered ρ h := by
  apply DFunLike.ext
  intro φ
  simp only [centered_apply, shift_apply, hρ]
  ring

theorem shift_centered (ρ : Test U) (h : Fld U) : shift (centered ρ h) (h ρ) = h := by
  apply DFunLike.ext
  intro φ
  rw [shift_apply, centered_apply]
  ring

theorem centered_restrictTo (ρ : Test U) (h : LQGMetric.DistC) :
    centered ρ (LQGMetric.restrictTo U h) =
      LQGMetric.restrictTo U (LQGMetric.addConst h (-(LQGMetric.restrictTo U h) ρ)) := by
  exact (shift_eq_localShift _ _).trans (localShift_restrictTo _ _ _)

/-- The output here has the product sigma algebra, before the topology theorem
upgrades it to a continuous distance code. F is evaluated only at zero mean. -/
def homogeneousKernel (ξ : ℝ) (ρ : Test U) (F : Fld U → U × U → ℝ≥0∞)
    (h : Fld U) (p : U × U) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ξ * h ρ)) * F (centered ρ h) p

theorem measurable_homogeneousKernel (ξ : ℝ) (ρ : Test U)
    (F : Fld U → U × U → ℝ≥0∞) (hF : Measurable F) :
    Measurable (homogeneousKernel ξ ρ F) := by
  apply Measurable.of_eval
  intro p
  exact ((Real.measurable_exp.comp
    (measurable_const.mul (LQGMetric.measurable_distOn_apply ρ))).ennreal_ofReal).mul
      (((measurable_pi_apply p).comp hF).comp (measurable_centered ρ))

theorem homogeneousKernel_shift (ξ : ℝ) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (F : Fld U → U × U → ℝ≥0∞) (h : Fld U) (c : ℝ) (p : U × U) :
    homogeneousKernel ξ ρ F (shift h c) p =
      ENNReal.ofReal (Real.exp (ξ * c)) * homogeneousKernel ξ ρ F h p := by
  simp only [homogeneousKernel, centered_shift ρ hρ, shift_apply, hρ, mul_one,
    mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

/-- Every measurable event invariant under adding constants transfers through
absolute continuity of the normalized law. Actual constants can be singular
and can depend arbitrarily on the normalized field. -/
theorem transfer_centered_event (ρ : Test U) {Ω Ω₀ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] (P : Measure Ω) (P₀ : Measure Ω₀)
    (h : Ω → Fld U) (g : Ω₀ → Fld U) (hh : Measurable h) (hg : Measurable g)
    (hac : P.map (centered ρ ∘ h) ≪ P₀.map (centered ρ ∘ g))
    (E : Set (Fld U)) (hE : MeasurableSet E)
    (hinv : ∀ η c, shift η c ∈ E ↔ η ∈ E) (he : ∀ᵐ ω ∂P₀, g ω ∈ E) :
    ∀ᵐ ω ∂P, h ω ∈ E := by
  have he₀ : ∀ᵐ ω ∂P₀, centered ρ (g ω) ∈ E := by
    filter_upwards [he] with ω hω
    exact (hinv (g ω) (-(g ω) ρ)).2 hω
  have he₁ : ∀ᵐ η ∂P₀.map (centered ρ ∘ g), η ∈ E :=
    (ae_map_iff ((measurable_centered ρ).comp hg).aemeasurable hE).2 he₀
  have he₂ := hac.ae_le he₁
  have he₃ := (ae_map_iff ((measurable_centered ρ).comp hh).aemeasurable hE).1 he₂
  filter_upwards [he₃] with ω hω
  exact (hinv (h ω) (-(h ω) ρ)).1 hω

end CriticalFK.P02
