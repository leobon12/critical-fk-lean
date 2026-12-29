import CriticalFK.F02LocalBounds
import CriticalFK.F02LocalRayData
import CriticalFK.F02LocalInnerData
import CriticalFK.F02RescaledContourIdentities
import CriticalFK.F02DominatedIntegrals
import CriticalFK.F02ExponentialRemainder
import CriticalFK.F02ScaleAsymptotics
import CriticalFK.F02HankelDeformation

/-! An admissible fixed contour and the local estimate on its shrinking parts.
All fields are extracted from the hypotheses of the transfer theorem. -/

noncomputable section
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology Interval
namespace CriticalFK.F02

structure TransferData (f : ℂ → ℂ) (R θ α β : ℝ) where
  hR : 1 < R
  hθ : 0 < θ
  ψ : ℝ
  hψ : θ < ψ
  hψ' : ψ < Real.pi / 2
  a : ℝ
  ha : 0 < a
  haSmall : a ≤ Real.exp (-1)
  C : ℝ
  hC : 0 ≤ C
  houter : ‖1 + polarPoint a ψ‖ < R
  analytic : DifferentiableOn ℂ f (deltaDomain R θ)
  bound : ∀ z ∈ deltaDomain R θ, ‖1-z‖ ≤ a → ‖f z‖ ≤ C * ‖singularModel α β z‖

theorem exists_transferData {f : ℂ → ℂ} {R θ α β : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : f =O[atSingularity R θ] singularModel α β) :
    Nonempty (TransferData f R θ α β) := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := exists_local_model_bound h
  obtain ⟨ψ, a, hψ, hψ', ha, haδ, hae, ho⟩ := exists_hankel_parameters hR hθ hθ' hδ
  exact ⟨⟨hR, hθ, ψ, hψ, hψ', a, ha, hae.le, C, hC.le, ho, hf,
    fun z hz hr => hb z hz (hr.trans_lt haδ)⟩⟩

namespace TransferData
variable {f : ℂ → ℂ} {R θ α β : ℝ} (d : TransferData f R θ α β)

theorem eventually_radius : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 / (n : ℝ) < d.a := by
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds d.ha)] with n hn hr
  exact ⟨hn, hr⟩

theorem cos_pos : 0 < Real.cos d.ψ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [d.hθ, d.hψ, Real.pi_pos], d.hψ'⟩

def outerTerm (n : ℕ) : ℂ :=
  let A := 1 + polarPoint d.a d.ψ
  arcIntegral (fun z => f z / z ^ (n+1)) 0 (Real.log ‖A‖) (arg A) (2*Real.pi-arg A)

def rayTerm (φ : ℝ) (n : ℕ) : ℂ :=
  rayIntegral (fun z => f z / z ^ (n+1)) 1 (Real.log (1/n)) (Real.log d.a) φ

def innerTerm (n : ℕ) : ℂ :=
  arcIntegral (fun z => f z / z ^ (n+1)) 1 (Real.log (1/n)) d.ψ (2*Real.pi-d.ψ)

theorem coefficient_eq : ∀ᶠ n in atTop,
    coefficient f n = (2*Real.pi*I)⁻¹ *
      (d.outerTerm n - d.rayTerm (2*Real.pi-d.ψ) n - d.innerTerm n + d.rayTerm d.ψ n) := by
  filter_upwards [d.eventually_radius] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact coefficient_hankel_deformation d.hR d.hθ d.hψ d.hψ' d.ha
    (one_div_pos.mpr hn0) hn.2
    ((div_lt_one hn0).mpr (by exact_mod_cast (show 1 < n by omega))) d.houter d.analytic n

theorem ray_normalized {φ : ℝ} (hφ : φ = d.ψ ∨ φ = 2*Real.pi-d.ψ) :
    ∀ᶠ n in atTop, d.rayTerm φ n / (coefficientScale α β n : ℂ) =
      ∫ t in (1 : ℝ)..(n : ℝ)*d.a,
        rescaledRayIntegrand f α β n (exp ((φ : ℂ)*I)) t := by
  filter_upwards [d.eventually_radius] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply rayIntegral_normalized (by omega) d.ha
  exact ray_kernel_continuous_radius d.hθ d.hψ d.hψ'
    (by positivity : 0 < 1 / (n : ℝ)) hn.2.le d.houter hφ d.analytic n

theorem inner_normalized : ∀ᶠ n in atTop,
    d.innerTerm n / (coefficientScale α β n : ℂ) =
      I * ∫ t in d.ψ..(2*Real.pi-d.ψ),
        rescaledInnerIntegrand f α β n (exp ((t : ℂ)*I)) := by
  filter_upwards [d.eventually_radius] with n hn
  exact inner_arc_normalized f α β (by omega) _ _

end TransferData
end CriticalFK.F02
