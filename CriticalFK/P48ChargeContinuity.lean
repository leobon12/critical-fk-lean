import CriticalFK.P48PullbackContinuity
import CriticalFK.P48RegularMap

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical OnePoint
namespace CriticalFK.P48
open ST2 S01 P10

local instance chargeHMinusOneNormedAddCommGroup : NormedAddCommGroup HMinusOne := inferInstance
local instance chargeHMinusOneNormedSpace : NormedSpace ℝ HMinusOne := inferInstance

theorem charge_tendsto (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (hf : ∀ n, SmoothPositiveDiffeomorphism (f n)) (hg : SmoothPositiveDiffeomorphism g)
    (hfg : SmoothDiffeomorphismConvergence f g) (q : ℕ → ℝ) (q₀ : ℝ)
    (hqq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => sphereRegular (fun x => q n / 2 * Real.log (roundJacobian (f n) x)))
      atTop (𝓝 (sphereRegular (fun x => q₀ / 2 * Real.log (roundJacobian g x)))) := by
  let F := sequenceHomeo f g
  have hF : SmoothMapFamily (fun a => F a) := by
    rw [show (fun a => (F a : Sphere → Sphere)) = sequenceMap (fun n => f n) g from
      sequenceHomeo_map f g]
    exact sequenceMap_family (fun n => (hf n).1) hg.1 hfg.1
  have hpos (a : OnePoint ℕ) (x : Sphere) : 0 < roundJacobian (F a) x := by
    induction a using OnePoint.rec with
    | infty => exact hg.2.2 x
    | coe n => exact (hf n).2.2 x
  let Q : OnePoint ℕ → ℝ := fun a => a.elim q₀ q
  have hQ : Continuous Q := (OnePoint.continuous_iff_from_nat _).mpr hqq
  have hc : Continuous (fun p : OnePoint ℕ × Sphere =>
      Q p.1 / 2 * Real.log (roundJacobian (F p.1) p.2)) :=
    ((hQ.comp continuous_fst).div_const 2).mul
      (hF.jacobian_continuous.log (fun p => ne_of_gt (hpos p.1 p.2)))
  exact (OnePoint.continuous_iff_from_nat _).mp
    (sphereRegular_continuous_family (fun a x =>
      Q a / 2 * Real.log (roundJacobian (F a) x)) hc)

theorem chargedPullback_tendsto (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (hf : ∀ n, SmoothPositiveDiffeomorphism (f n)) (hg : SmoothPositiveDiffeomorphism g)
    (hfg : SmoothDiffeomorphismConvergence f g) (H : ℕ → HMinusOne) (K : HMinusOne)
    (hHK : Tendsto H atTop (𝓝 K)) (q : ℕ → ℝ) (q₀ : ℝ)
    (hqq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => chargedPullback (q n) (f n) (H n)) atTop (𝓝 (chargedPullback q₀ g K)) :=
  (scalarPullback_tendsto f g hf hg hfg H K hHK).add (charge_tendsto f g hf hg hfg q q₀ hqq)

end CriticalFK.P48
