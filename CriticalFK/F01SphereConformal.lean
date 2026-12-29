import CriticalFK.F01SphereCoordinates

/-! Holomorphic spherical maps in arbitrary Möbius coordinates. -/
noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01

theorem pointNear_coordNear (p q : Sph) (hq : chartSwitch p q ≠ pole) :
    pointNear p (coordNear p q) = q := by
  rw [pointNear_eq_switch, coordNear_switch, MoT.S16C7.pt_value hq]
  exact chartSwitch_involutive p q

theorem differentiable_mobius_coordinates {f : Sph → Sph} {z : Sph}
    (hc : ContinuousAt f z) (hd : HolomorphicAt f z)
    (M N : Sph ≃ₜ Sph) (hM : IsMobius M) (hN : IsMobius N)
    {w : ℂ} (hw : M.symm (pt w) = z) (hfin : N (f z) ≠ pole) :
    DifferentiableAt ℂ (fun u => value (N (f (M.symm (pt u))))) w := by
  have hpoint : ContinuousAt (fun u => f (pointNear z u)) (coordNear z z) := by
    apply ContinuousAt.comp (f := pointNear z) _ (pointNear_continuous z).continuousAt
    simpa only [pointNear_self] using hc
  have hdpoint : DifferentiableAt ℂ
      (fun u => coordNear (f (pointNear z (coordNear z z))) (f (pointNear z u))) (coordNear z z) := by
    rw [pointNear_self]
    exact hd
  have hpost := differentiable_coordNear_postcomp hpoint hdpoint N hN
  have hout : DifferentiableAt ℂ (fun u => value (N (f (pointNear z u)))) (coordNear z z) := by
    rw [pointNear_self] at hpost
    simpa only [coordNear, if_neg hfin] using hpost
  let K := M.symm.trans (chartSwitch z)
  have hK : IsMobius K := mobius_comp (f := M.symm) (g := chartSwitch z)
    (mobius_symm hM) (chartSwitch_mobius z)
  have hKfin : K (pt w) ≠ pole := by
    change chartSwitch z (M.symm (pt w)) ≠ pole
    rw [hw]
    exact chartSwitch_self_finite z
  have hinner := mobius_differentiable_value hK hKfin
  have hbase : value (K (pt w)) = coordNear z z := by
    change value (chartSwitch z (M.symm (pt w))) = _
    rw [hw, coordNear_switch]
  have hout' : DifferentiableAt ℂ (fun u => value (N (f (pointNear z u)))) (value (K (pt w))) := by
    rwa [hbase]
  apply (hout'.comp w hinner).congr_of_eventuallyEq
  have hnear : ∀ᶠ u in 𝓝 w, K (pt u) ≠ pole :=
    (K.continuous.comp OnePoint.continuous_coe).continuousAt.eventually_ne hKfin
  filter_upwards [hnear] with u hu
  change value (N (f (M.symm (pt u)))) = value (N (f (pointNear z (value (K (pt u))))))
  change value (N (f (M.symm (pt u)))) =
    value (N (f (pointNear z (value (chartSwitch z (M.symm (pt u)))))))
  rw [← coordNear_switch]
  exact congrArg (fun p => value (N (f p)))
    (pointNear_coordNear z (M.symm (pt u)) hu).symm

end CriticalFK.F01
