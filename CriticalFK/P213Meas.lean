import CriticalFK.S10DefsEnergy
import QuantumZipper.Proofs.Complex.JSArea

/-! P213: the area of the image of a fixed open set under a random conformal map is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint

/-- A measurable version of the square of the derivative. -/
def dq {Ω : Type} (f : Ω → ℂ → ℂ) (p : Ω × ℂ) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ‖((n : ℂ) + 1) * (f p.1 (p.2 + 1 / ((n : ℂ) + 1)) - f p.1 p.2)‖ₑ ^ 2) atTop

theorem measurable_dq {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (hf : Measurable fun p : Ω × ℂ => f p.1 p.2) :
    Measurable (dq f) := by
  refine Measurable.liminf fun n => ?_
  have h1 : Measurable fun p : Ω × ℂ => f p.1 (p.2 + 1 / ((n : ℂ) + 1)) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  exact ((measurable_const.mul (h1.sub hf)).enorm).pow_const 2

theorem dq_eq {Ω : Type} {f : Ω → ℂ → ℂ} {ω : Ω} {z : ℂ} (h : DifferentiableAt ℂ (f ω) z) :
    dq f (ω, z) = ‖deriv (f ω) z‖ₑ ^ 2 := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at this
      exact this.congr fun n => by simp
    · have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      simpa using this
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h.hasDerivAt).comp h1
  have h3 : Tendsto (fun n : ℕ => ‖((n : ℂ) + 1) * (f ω (z + 1 / ((n : ℂ) + 1)) - f ω z)‖ₑ ^ 2) atTop
      (𝓝 (‖deriv (f ω) z‖ₑ ^ 2)) := by
    refine ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_enorm.tendsto _).comp (h2.congr fun n => ?_))
    simp [smul_eq_mul]
  exact h3.liminf_eq

theorem measurable_area {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (hf : Measurable fun p : Ω × ℂ => f p.1 p.2)
    (hd : ∀ ω, DifferentiableOn ℂ (f ω) D) (hi : ∀ ω, InjOn (f ω) D) {Q : Set ℂ} (hQ : IsOpen Q) (hQD : Q ⊆ D) :
    Measurable fun ω => volume (f ω '' Q) := by
  have e : (fun ω => volume (f ω '' Q)) = fun ω => ∫⁻ z in Q, dq f (ω, z) := by
    funext ω
    rw [QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hQ ((hd ω).mono hQD) ((hi ω).mono hQD)]
    exact setLIntegral_congr_fun hQ.measurableSet fun z hz => (dq_eq (((hd ω).mono hQD).differentiableAt (hQ.mem_nhds hz))).symm
  rw [e]
  exact (measurable_dq hf).lintegral_prod_right'

end CriticalFK.P213
