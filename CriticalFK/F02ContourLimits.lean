import CriticalFK.F02ContourBounds
import CriticalFK.F02HankelLimit

/-! The limiting Hankel functional. Dominated convergence is applied on
the actual rays, with their moving upper endpoints, and on the indentation. -/

noncomputable section
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology Interval
namespace CriticalFK.F02

def rayFunctional (g : ℂ → ℂ) (φ : ℝ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), exp ((φ : ℂ)*I) * g (polarPoint t φ) * exp (-polarPoint t φ)

def innerFunctional (g : ℂ → ℂ) (ψ : ℝ) : ℂ :=
  I * ∫ t in ψ..(2*Real.pi-ψ), exp ((t : ℂ)*I) *
    g (exp ((t : ℂ)*I)) * exp (-exp ((t : ℂ)*I))

def hankelFunctional (g : ℂ → ℂ) (ψ : ℝ) : ℂ :=
  (2*Real.pi*I)⁻¹ * (-rayFunctional g (2*Real.pi-ψ) - innerFunctional g ψ + rayFunctional g ψ)

def HasRescaledLimit (f : ℂ → ℂ) (α β ψ : ℝ) (g : ℂ → ℂ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ φ ∈ Icc ψ (2*Real.pi-ψ),
    Tendsto (fun n => rescaledValue f α β n (polarPoint r φ)) atTop (𝓝 (g (polarPoint r φ)))

theorem rescaled_ray_integrand_limit {f g : ℂ → ℂ} {α β φ t : ℝ}
    (h : Tendsto (fun n => rescaledValue f α β n (polarPoint t φ))
      atTop (𝓝 (g (polarPoint t φ)))) :
    Tendsto (fun n => rescaledRayIntegrand f α β n (exp ((φ : ℂ)*I)) t)
      atTop (𝓝 (exp ((φ : ℂ)*I)*g (polarPoint t φ)*exp (-polarPoint t φ))) := by
  have hk := hankel_scaled_kernel_limit (polarPoint t φ)
  convert! (h.const_mul (exp ((φ : ℂ)*I))).mul hk using 1
  funext n
  dsimp only [rescaledRayIntegrand, polarPoint]
  push_cast
  congr 2
  ring

theorem rescaled_inner_integrand_limit {f g : ℂ → ℂ} {α β : ℝ} {u : ℂ}
    (h : Tendsto (fun n => rescaledValue f α β n u) atTop (𝓝 (g u))) :
    Tendsto (fun n => rescaledInnerIntegrand f α β n u) atTop (𝓝 (u*g u*exp (-u))) :=
  (h.const_mul u).mul (hankel_scaled_kernel_limit u)

namespace TransferData
variable {f g : ℂ → ℂ} {R θ α β : ℝ} (d : TransferData f R θ α β)

theorem ray_normalized_limit {φ : ℝ} (hφ : φ = d.ψ ∨ φ = 2*Real.pi-d.ψ)
    (hlim : HasRescaledLimit f α β d.ψ g) :
    Tendsto (fun n => d.rayTerm φ n / (coefficientScale α β n : ℂ))
      atTop (𝓝 (rayFunctional g φ)) := by
  have hb : Tendsto (fun n : ℕ => (n : ℝ)*d.a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const d.ha
  have ht := tendsto_intervalIntegral_atTop_of_dominated (F := fun n =>
    rescaledRayIntegrand f α β n (exp ((φ : ℂ)*I)))
    (g := fun t => exp ((φ : ℂ)*I)*g (polarPoint t φ)*exp (-polarPoint t φ))
    (bound := d.envelope) hb
  apply (ht ?_ d.envelope_integrable (fun t ht => d.envelope_nonneg ht) ?_ ?_).congr'
    (Filter.EventuallyEq.symm (d.ray_normalized hφ))
  · filter_upwards [d.eventually_radius] with n hn
    exact ((rescaled_ray_continuousOn d.hθ d.hψ d.hψ' d.houter hφ d.analytic
      (by omega) hn.2.le).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [d.eventually_radius] with n hn
    intro t ht
    exact local_rescaled_ray_bound d.hθ d.hψ d.hψ' d.haSmall d.hC d.houter hφ
      d.bound (by omega) ⟨ht.1.le, ht.2⟩
  · intro t ht
    apply rescaled_ray_integrand_limit
    apply hlim t ht.le
    rcases hφ with rfl | rfl <;> constructor <;> linarith [d.hψ', Real.pi_pos]

theorem inner_normalized_limit (hlim : HasRescaledLimit f α β d.ψ g) :
    Tendsto (fun n => d.innerTerm n / (coefficientScale α β n : ℂ))
      atTop (𝓝 (innerFunctional g d.ψ)) := by
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ))
    (F := fun n t => rescaledInnerIntegrand f α β n (exp ((t : ℂ)*I)))
    (f := fun t => exp ((t : ℂ)*I)*g (exp ((t : ℂ)*I))*exp (-exp ((t : ℂ)*I)))
    (a := d.ψ) (b := 2*Real.pi-d.ψ) (μ := volume)
    (fun _ => d.C*(1+Real.pi)^|β| * Real.exp 4)
  have hlimit := ht ?_ ?_ intervalIntegrable_const ?_
  apply (hlimit.const_mul I).congr' (Filter.EventuallyEq.symm d.inner_normalized)
  · filter_upwards [d.eventually_radius] with n hn
    exact ((rescaled_inner_continuousOn d.hθ d.hψ d.hψ' d.houter d.analytic
      (by omega) hn.2.le).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [d.eventually_radius] with n hn
    apply Filter.Eventually.of_forall
    intro t ht
    exact local_rescaled_inner_bound d.hθ d.hψ d.hψ' d.haSmall d.hC d.houter
      d.bound hn.1 hn.2.le (uIoc_subset_uIcc ht)
  · apply Filter.Eventually.of_forall
    intro t ht
    apply rescaled_inner_integrand_limit
    have hm := uIoc_subset_uIcc ht
    rw [uIcc_of_le (show d.ψ ≤ 2*Real.pi-d.ψ by linarith [d.hψ', Real.pi_pos])] at hm
    simpa only [polarPoint, ofReal_one, one_mul] using hlim 1 le_rfl t hm

theorem coefficient_normalized_limit (hlim : HasRescaledLimit f α β d.ψ g) :
    Tendsto (fun n => coefficient f n / (coefficientScale α β n : ℂ))
      atTop (𝓝 (hankelFunctional g d.ψ)) := by
  have hh := (((d.outer_normalized_limit.sub (d.ray_normalized_limit (Or.inr rfl) hlim)).sub
    (d.inner_normalized_limit hlim)).add (d.ray_normalized_limit (Or.inl rfl) hlim)).const_mul
    ((2*Real.pi*I)⁻¹)
  simp only [zero_sub] at hh
  apply hh.congr'
  filter_upwards [d.coefficient_eq] with n hn
  rw [hn]
  ring

end TransferData
end CriticalFK.F02
