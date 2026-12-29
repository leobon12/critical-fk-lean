import CriticalFK.P48SphereRegular
import QuantumZipper.Proofs.GFF.K3.Polar

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def planeDerivative (v : ℂ) : PlaneTest →L[ℝ] PlaneTest := TestFunction.lineDerivCLM ℝ v

theorem planeDerivative_apply (v z : ℂ) (φ : PlaneTest) :
    planeDerivative v φ z = fderiv ℝ (φ : ℂ → ℝ) z v := by
  rw [planeDerivative, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

def planeLaplacian (φ : PlaneTest) : PlaneTest :=
  planeDerivative 1 (planeDerivative 1 φ) + planeDerivative Complex.I (planeDerivative Complex.I φ)

theorem hOneTest_inner (φ ψ : PlaneTest) :
    inner ℝ (hOneTest φ) (hOneTest ψ) =
      ∫ z, ground z * φ z * ψ z +
        fderiv ℝ (φ : ℂ → ℝ) z 1 * fderiv ℝ (ψ : ℂ → ℝ) z 1 +
        fderiv ℝ (φ : ℂ → ℝ) z Complex.I * fderiv ℝ (ψ : ℂ → ℝ) z Complex.I := by
  change inner ℝ (jetLp φ) (jetLp ψ) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jetLp_coe φ, jetLp_coe ψ] with z hφ hψ
  rw [hφ, hψ]
  change (∑ i : Fin 3, inner ℝ (roundJet φ z i) (roundJet ψ z i)) = _
  simp only [roundJet, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, RCLike.inner_apply, add_zero, conj_trivial]
  linear_combination φ z * ψ z * Real.sq_sqrt (ground_pos z).le

theorem inner_test_regular (φ : PlaneTest) :
    innerSL ℝ (hOneTest φ) = sphereRegular (sphereTest (φ - dividedTest (planeLaplacian φ))) := by
  apply hOne_clm_ext
  intro ψ
  rw [← sphereHOne_sphereTest ψ, sphereRegular_apply
    (sphereTest_continuous _) (sphereTest_smooth ψ), sphereHOne_sphereTest, innerSL_apply_apply,
    hOneTest_inner]
  have hi (v : ℂ) : Integrable (fun z => fderiv ℝ (φ : ℂ → ℝ) z v *
      fderiv ℝ (ψ : ℂ → ℝ) z v) := by
    have he : (fun z => fderiv ℝ (φ : ℂ → ℝ) z v * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        fun z => planeDerivative v φ z * planeDerivative v ψ z := by
      simp only [planeDerivative_apply]
    rw [he]
    exact ((planeDerivative v φ).continuous.mul (planeDerivative v ψ).continuous).integrable_of_hasCompactSupport
      (planeDerivative v φ).hasCompactSupport.mul_right
  have hm : Integrable (fun z => ground z * φ z * ψ z) :=
    ((ground_continuous.mul φ.continuous).mul ψ.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_left.mul_right)
  have hl (v : ℂ) : Integrable (fun z => ψ z * planeDerivative v (planeDerivative v φ) z) :=
    (ψ.continuous.mul (planeDerivative v (planeDerivative v φ)).continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_right
  have hb (v : ℂ) := QuantumZipper.K3.integral_mul_fderiv_fderiv_eq_neg
    (ψ.contDiff.of_le (by simp)) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport v
  have hD (v : ℂ) : (fun z => planeDerivative v (planeDerivative v φ) z) =
      fun z => fderiv ℝ (fun y => fderiv ℝ (φ : ℂ → ℝ) y v) z v := by
    have he : (planeDerivative v φ : ℂ → ℝ) = fun y => fderiv ℝ (φ : ℂ → ℝ) y v :=
      funext fun y => planeDerivative_apply v y φ
    simp only [planeDerivative_apply, he]
  have he : (fun z => ground z * sphereTest (φ - dividedTest (planeLaplacian φ)) (pt z) *
      sphereTest ψ (pt z)) = fun z => ground z * φ z * ψ z -
        (ψ z * planeDerivative 1 (planeDerivative 1 φ) z +
          ψ z * planeDerivative Complex.I (planeDerivative Complex.I φ) z) := by
    funext z
    change ground z * (φ z - dividedTest (planeLaplacian φ) z) * ψ z = _
    rw [dividedTest_apply]
    change ground z * (φ z -
      (planeDerivative 1 (planeDerivative 1 φ) z +
        planeDerivative Complex.I (planeDerivative Complex.I φ) z) / ground z) * ψ z = _
    field_simp [ne_of_gt (ground_pos z)]
    <;> ring
  have hma : Integrable (fun z => ground z * φ z * ψ z +
      fderiv ℝ (φ : ℂ → ℝ) z 1 * fderiv ℝ (ψ : ℂ → ℝ) z 1) := hm.add (hi 1)
  have hla : Integrable (fun z => ψ z * planeDerivative 1 (planeDerivative 1 φ) z +
      ψ z * planeDerivative Complex.I (planeDerivative Complex.I φ) z) := (hl 1).add (hl Complex.I)
  rw [he, integral_add hma (hi Complex.I), integral_add hm (hi 1),
    integral_sub hm hla, integral_add (hl 1) (hl Complex.I)]
  simp_rw [show ∀ v z, planeDerivative v (planeDerivative v φ) z =
    fderiv ℝ (fun y => fderiv ℝ (φ : ℂ → ℝ) y v) z v from fun v z => congrFun (hD v) z, hb]
  have hc (v : ℂ) : (fun z => fderiv ℝ (ψ : ℂ → ℝ) z v * fderiv ℝ (φ : ℂ → ℝ) z v) =
      fun z => fderiv ℝ (φ : ℂ → ℝ) z v * fderiv ℝ (ψ : ℂ → ℝ) z v := by funext z; ring
  simp_rw [hc]
  ring

theorem hOneTest_dense : DenseRange hOneTest := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  let π : JetSpace →L[ℝ] HOne := hOneSubmodule.orthogonalProjectionOnto
  let N := hOneTestCLM.range.topologicalClosure
  have hN : IsClosed (N : Set HOne) := Submodule.isClosed_topologicalClosure _
  have hsub : Submodule.span ℝ (range jetLp) ≤ N.comap π.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    change π (hOneTest φ : JetSpace) ∈ N
    simp only [π, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    apply Submodule.le_topologicalClosure
    exact ⟨φ, hOneTestCLM_apply φ⟩
  intro u
  have hmem : π (u : JetSpace) ∈ N :=
    closure_minimal hsub (hN.preimage π.continuous) u.property
  have h : u ∈ N := by simpa [π] using hmem
  change u ∈ closure (range fun φ => hOneTestCLM φ) at h
  simpa only [hOneTestCLM_apply] using h

theorem smoothRegular_dense : Dense (sphereRegular '' {g | SmoothSphereFunction g}) := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  have hd := (InnerProductSpace.toDual ℝ HOne).surjective.denseRange.comp
    hOneTest_dense (InnerProductSpace.toDual ℝ HOne).continuous
  apply hd.mono
  rintro _ ⟨φ, rfl⟩
  exact ⟨sphereTest (φ - dividedTest (planeLaplacian φ)), sphereTest_smooth _,
    (inner_test_regular φ).symm⟩

end CriticalFK.P48
