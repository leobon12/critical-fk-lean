import CriticalFK.F01Comparison

/-! Holomorphic coordinate changes and postcomposition by Möbius maps. -/

noncomputable section
open Filter Topology
open IGBlueprint (Sph pt pole value invert)
open IGBlueprint.Lib.SphereTopology
open QLE.StatementC

namespace CriticalFK.F01

theorem invert_mobius : IsMobius invert := by
  refine ⟨QLE.StatementC.Check.poleMat 0, fun p => ?_⟩
  rw [QLE.StatementC.Check.poleMat_smul]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
      change invert (pt z) = toPole 0 (pt z)
      simpa using (toPole_apply_pt 0 z).symm

open scoped Classical in
def chartSwitch (p : Sph) : Sph ≃ₜ Sph :=
  if p = pole then invertHomeo else Homeomorph.refl Sph

theorem chartSwitch_mobius (p : Sph) : IsMobius (chartSwitch p) := by
  unfold chartSwitch
  split_ifs
  · exact invert_mobius
  · exact mobius_id

theorem chartSwitch_involutive (p : Sph) : Function.Involutive (chartSwitch p) := by
  intro q
  unfold chartSwitch
  split_ifs
  · exact invert_invert q
  · rfl

theorem chartSwitch_self_finite (p : Sph) : chartSwitch p p ≠ pole := by
  by_cases h : p = pole
  · subst p
    rw [chartSwitch, if_pos rfl]
    exact OnePoint.coe_ne_infty (0 : ℂ)
  · simpa [chartSwitch, h] using h

theorem coordNear_switch (p q : Sph) : coordNear p q = value (chartSwitch p q) := by
  by_cases h : p = pole <;> simp [coordNear, chartSwitch, h, invertHomeo]

theorem coordNear_self_pt (p : Sph) : pt (coordNear p p) = chartSwitch p p := by
  rw [coordNear_switch]
  exact MoT.S16C7.pt_value (chartSwitch_self_finite p)

theorem mobius_differentiable_value {M : Sph → Sph} (hM : IsMobius M) {z : ℂ}
    (hz : M (pt z) ≠ pole) : DifferentiableAt ℂ (fun w => value (M (pt w))) z := by
  obtain ⟨a, ha⟩ := hM
  have hd : a 1 0 * z + a 1 1 ≠ 0 := by
    intro h
    apply hz
    rw [ha]
    change a • (z : OnePoint ℂ) = pole
    rw [OnePoint.smul_some_eq_ite, if_pos h]
    rfl
  have hder : DifferentiableAt ℂ
      (fun w : ℂ => (a 0 0 * w + a 0 1) / (a 1 0 * w + a 1 1)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => a 0 0 * w + a 0 1) z).div
      (by fun_prop) hd
  refine hder.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun w : ℂ => a 1 0 * w + a 1 1) z := by fun_prop
  filter_upwards [hcont.eventually_ne hd] with w hw
  rw [ha]
  change value (a • (w : OnePoint ℂ)) = _
  rw [OnePoint.smul_some_eq_ite, if_neg hw]
  rfl

theorem differentiable_coordNear_postcomp {f : ℂ → Sph} {z : ℂ}
    (hc : ContinuousAt f z)
    (hd : DifferentiableAt ℂ (fun w => coordNear (f z) (f w)) z)
    (M : Sph ≃ₜ Sph) (hM : IsMobius M) :
    DifferentiableAt ℂ (fun w => coordNear (M (f z)) (M (f w))) z := by
  let A := chartSwitch (f z)
  let B := chartSwitch (M (f z))
  let N := (A.trans M).trans B
  have hN : IsMobius N := mobius_comp (f := A.trans M) (g := B)
    (mobius_comp (f := A) (g := M) (chartSwitch_mobius _) hM) (chartSwitch_mobius _)
  have hNz : N (pt (coordNear (f z) (f z))) = B (M (f z)) := by
    change B (M (A (pt (coordNear (f z) (f z))))) = _
    rw [coordNear_self_pt]
    rw [chartSwitch_involutive]
  have hfin : N (pt (coordNear (f z) (f z))) ≠ pole := by
    rw [hNz]
    exact chartSwitch_self_finite _
  have hder := (mobius_differentiable_value hN hfin).comp z hd
  refine hder.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ w in 𝓝 z, A (f w) ≠ pole :=
    (A.continuous.continuousAt.comp hc).eventually_ne (chartSwitch_self_finite _)
  filter_upwards [hnear] with w hw
  change coordNear (M (f z)) (M (f w)) = value (N (pt (coordNear (f z) (f w))))
  rw [coordNear_switch, coordNear_switch]
  have hp : pt (value (A (f w))) = A (f w) := MoT.S16C7.pt_value hw
  change value (B (M (f w))) = value (B (M (A (pt (value (A (f w)))))))
  rw [hp]
  rw [chartSwitch_involutive]

namespace SidePairing
variable {n : ℕ} {P : SidePairing n}

theorem IsUniformization.postcomp {f : P.Space ≃ₜ Sph} (hf : P.IsUniformization f)
    (M : Sph ≃ₜ Sph) (hM : IsMobius M) : P.IsUniformization (f.trans M) := by
  intro e he z hz
  exact differentiable_coordNear_postcomp
    (f.continuous.continuousAt.comp
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)))
    (hf e he z hz) M hM

end SidePairing
end CriticalFK.F01
