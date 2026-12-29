import CriticalFK.P1180Tests
import CriticalFK.P1155Char

/-! P1208: a weight `ξ` is FRESH in the direction `θ` if, against it, the field has the Gaussian
law of the zero boundary field in this direction, for ALL tests. A record with Green conditional
variance gives such weights. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

abbrev Dir := zsSub ((⊤ : Window) : Set ℂ)

/-- The factor which one direction contributes. -/
def fac (θ : Dir) (t : ℝ) (χ : PlaneTest) : ℂ :=
  (Real.exp (-(t ^ 2 * gradEnergy θ.1 / 2) - t * ∫ z, χ z * θ.1 z) : ℝ)

def Fresh (M : Measure Ω) (K : Ω → PlaneField) (θ : Dir) (ξ : Ω → ℂ) : Prop :=
  ∀ (t : ℝ) (χ : PlaneTest), ∫ ω, ξ ω * cis (K ω (χ + t • lap θ)) ∂M =
    fac θ t χ * ∫ ω, ξ ω * cis (K ω χ) ∂M

theorem green_add_lap {A : Window} (hA : ZBAdmissible A) {θ : Dir}
    (hθ : tsupport θ.1 ⊆ points A) (t : ℝ) (χ : PlaneTest) :
    greenCov (points A) (χ + t • lap θ : PlaneTest) (χ + t • lap θ : PlaneTest) =
      greenCov (points A) χ χ + 2 * t * (∫ z, χ z * θ.1 z) + t ^ 2 * gradEnergy θ.1 := by
  let f : zsSub (points A) := ⟨θ.1, θ.2.1, θ.2.2.1, hθ⟩
  have hl : rv A (lap θ) = gd θ := rv_lap hA f
  have h1 : rv A (χ + t • lap θ) = rv A χ + t • gd θ := by rw [rv_add hA, rv_smul hA, hl]
  have h2 : ⟪rv A χ, gd θ⟫_ℝ = ∫ z, χ z * θ.1 z := inner_rv_gd hA χ f
  have n1 : ‖rv A (χ + t • lap θ)‖ ^ 2 =
      greenCov (points A) (χ + t • lap θ : PlaneTest) (χ + t • lap θ : PlaneTest) := norm_rv_sq hA _
  have n2 : ‖rv A χ‖ ^ 2 = greenCov (points A) χ χ := norm_rv_sq hA χ
  rw [← n1, h1, norm_add_sq_real, n2, inner_smul_right, h2, norm_smul,
    mul_pow, norm_gd_sq, Real.norm_eq_abs, sq_abs]
  ring

theorem tsupport_lap_sub {A : Window} {θ : Dir} (hθ : tsupport θ.1 ⊆ points A) :
    tsupport (lap θ : ℂ → ℝ) ⊆ points A := (tsupport_lap θ).trans hθ

theorem charGaussian_shift (m v a e t : ℝ) :
    charGaussian m (v + 2 * t * a + t ^ 2 * e) =
      (Real.exp (-(t ^ 2 * e / 2) - t * a) : ℝ) * charGaussian m v := by
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **One record gives fresh weights.** -/
theorem fresh_of_record {M : Measure Ω} [IsFiniteMeasure M] {h g : Ω → PlaneField}
    {O : Ω → Window} {c : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hcond : ∀ φ : PlaneTest, ∫ ω in E, cis (h ω φ) ∂M =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂M)
    {θ : Dir} (hO : ∀ᵐ ω ∂M, ω ∈ E → ZBAdmissible (O ω) ∧ tsupport θ.1 ⊆ points (O ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (O ω) → g ω φ = c ω * mass φ) :
    Fresh M h θ (E.indicator fun _ => 1) := by
  intro t χ
  have key : ∀ φ : PlaneTest, ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (h ω φ) ∂M =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂M := fun φ => by
    rw [← hcond φ, ← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [key, key, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_iff' hE).2 ?_)
  filter_upwards [hO] with ω hω hωE
  obtain ⟨hA, hs, hg⟩ := hω hωE
  have hm : mass (lap θ) = 0 := mass_lap θ
  have h0 : g ω (lap θ) = 0 := by rw [hg _ (tsupport_lap_sub hs), hm, mul_zero]
  have h1 : g ω (χ + t • lap θ) = g ω χ := by rw [map_add, map_smul, h0, smul_zero, add_zero]
  show charGaussian (g ω (χ + t • lap θ)) _ = _
  rw [h1, green_add_lap hA hs]
  exact charGaussian_shift _ _ _ _ _

end CriticalFK.P1208
