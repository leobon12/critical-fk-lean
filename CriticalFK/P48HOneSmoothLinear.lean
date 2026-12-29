import CriticalFK.P48SphereSmooth
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def smoothSphereFunctions : Submodule ℝ (Sphere → ℝ) where
  carrier := {g | SmoothSphereFunction g}
  zero_mem' := smoothSphereFunction_const 0
  add_mem' := smoothSphereFunction_add
  smul_mem' := smoothSphereFunction_smul

theorem sphereHOne_coe {g : Sphere → ℝ} (hg : SmoothSphereFunction g) :
    (sphereHOne g : JetSpace) = sphereFunctionJetLp g := by
  rw [sphereHOne, dite_eq_left (smoothSphereFunction_jet_mem_hOne g hg)]

theorem sphereHOne_add {g h : Sphere → ℝ}
    (hg : SmoothSphereFunction g) (hh : SmoothSphereFunction h) :
    sphereHOne (g + h) = sphereHOne g + sphereHOne h := by
  apply Subtype.ext
  simp only [Submodule.coe_add, sphereHOne_coe hg, sphereHOne_coe hh,
    sphereHOne_coe (smoothSphereFunction_add hg hh)]
  apply Lp.ext
  filter_upwards [sphereFunctionJetLp_coe (g + h) (smoothSphereFunction_add hg hh),
    sphereFunctionJetLp_coe g hg, sphereFunctionJetLp_coe h hh,
    Lp.coeFn_add (sphereFunctionJetLp g) (sphereFunctionJetLp h)] with z hgh hg' hh' hadd
  rw [hgh, hadd]
  simp only [Pi.add_apply, hg', hh']
  have hD := fderiv_fun_add ((hg.2 false).differentiable (by simp) z)
    ((hh.2 false).differentiable (by simp) z)
  change fderiv ℝ (fun w => g (pt w) + h (pt w)) z =
    fderiv ℝ (fun w => g (pt w)) z + fderiv ℝ (fun w => h (pt w)) z at hD
  ext i
  fin_cases i <;> simp [sphereFunctionJet, hD, mul_add, PiLp.add_apply]

theorem sphereHOne_smul (c : ℝ) {g : Sphere → ℝ} (hg : SmoothSphereFunction g) :
    sphereHOne (c • g) = c • sphereHOne g := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, sphereHOne_coe hg,
    sphereHOne_coe (smoothSphereFunction_smul c hg)]
  apply Lp.ext
  filter_upwards [sphereFunctionJetLp_coe (c • g) (smoothSphereFunction_smul c hg),
    sphereFunctionJetLp_coe g hg, Lp.coeFn_smul c (sphereFunctionJetLp g)] with z hcg hg' hsmul
  rw [hcg, hsmul]
  simp only [Pi.smul_apply, hg']
  have hD := fderiv_const_smul ((hg.2 false).differentiable (by simp) z) c
  change fderiv ℝ (fun w => c * g (pt w)) z = c • fderiv ℝ (fun w => g (pt w)) z at hD
  ext i
  fin_cases i <;> simp [sphereFunctionJet, hD, PiLp.smul_apply, mul_left_comm]

def smoothHOneLinear : smoothSphereFunctions →ₗ[ℝ] HOne where
  toFun := fun g => sphereHOne g
  map_add' := fun g h => sphereHOne_add g.property h.property
  map_smul' := fun c g => sphereHOne_smul c g.property

theorem smoothHOneLinear_dense : DenseRange smoothHOneLinear := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  let π : JetSpace →L[ℝ] HOne := hOneSubmodule.orthogonalProjectionOnto
  let N := smoothHOneLinear.range.topologicalClosure
  have hN : IsClosed (N : Set HOne) := Submodule.isClosed_topologicalClosure _
  have hsub : Submodule.span ℝ (range jetLp) ≤ N.comap π.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    change π (hOneTest φ : JetSpace) ∈ N
    simp only [π, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    apply Submodule.le_topologicalClosure
    exact ⟨⟨sphereTest φ, sphereTest_smooth φ⟩, sphereHOne_sphereTest φ⟩
  intro u
  have hmem : π (u : JetSpace) ∈ N :=
    closure_minimal hsub (hN.preimage π.continuous) u.property
  change u ∈ N
  simpa [π] using hmem

def smoothTestTransportLinear (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f) :
    smoothSphereFunctions →ₗ[ℝ] HOne where
  toFun := fun g => sphereHOne (fun x => g.val (f.symm x) * roundJacobian f.symm x)
  map_add' := by
    intro g h
    have he : (fun x => (g + h).val (f.symm x) * roundJacobian f.symm x) =
        (fun x => g.val (f.symm x) * roundJacobian f.symm x) +
          (fun x => h.val (f.symm x) * roundJacobian f.symm x) := by funext x; exact add_mul _ _ _
    rw [he]
    exact sphereHOne_add (smooth_test_transport f hf g.property) (smooth_test_transport f hf h.property)
  map_smul' := by
    intro c g
    have he : (fun x => (c • g).val (f.symm x) * roundJacobian f.symm x) =
        c • (fun x => g.val (f.symm x) * roundJacobian f.symm x) := by funext x; exact mul_assoc _ _ _
    rw [he]
    exact sphereHOne_smul c (smooth_test_transport f hf g.property)

theorem exists_testTransport_of_bound (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f)
    (hb : ∃ C : ℝ, ∀ g : Sphere → ℝ, SmoothSphereFunction g →
      ‖sphereHOne (fun x => g (f.symm x) * roundJacobian f.symm x)‖ ≤ C * ‖sphereHOne g‖) :
    ∃ T : HOne →L[ℝ] HOne, TestTransportSpec f T := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  refine ⟨(smoothTestTransportLinear f hf).extendOfNorm smoothHOneLinear, ?_⟩
  intro g hg
  exact LinearMap.extendOfNorm_eq smoothHOneLinear_dense
    (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun g => hC g g.property⟩)
    (⟨g, hg⟩ : smoothSphereFunctions)

end CriticalFK.P48
