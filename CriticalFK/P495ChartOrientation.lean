import CriticalFK.P495SidesTopology
import CriticalFK.P495LocalOrientation
import CriticalFK.P495MobiusOrientation
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! P495: actual holomorphic cut charts have positive sphere extensions. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P495
open ST3 S08

/-- Positivity depends only on the chart near one interior point. -/
theorem conformal_germ_positive (H M : Sphere ≃ₜ Sphere) (hM : ST2.IsMobius M)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1, H (OnePoint.some z) = M (OnePoint.some (φ z))) :
    PositiveSphere H := by
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have ha : deriv φ 0 ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hzero
  let T := P38.affineSphere 1 (-φ 0) one_ne_zero
  let N := M.symm.trans T
  let G := (P38.affineSphere (deriv φ 0) (φ 0) ha).trans M
  have hN (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      N (H (OnePoint.some z)) = OnePoint.some (φ z - φ 0) := by
    change T (M.symm (H (OnePoint.some z))) = _
    rw [he z hz, M.symm_apply_apply]
    simp [T, sub_eq_add_neg]
  have h0 : N (H (OnePoint.some 0)) = OnePoint.some (0 : ℂ) := by rw [hN 0 hzero]; simp
  have hder : HasDerivAt (fun z : ℂ => P192.planeValue (N (H (OnePoint.some z)))) (deriv φ 0) 0 := by
    have hh := (hd.differentiableAt (isOpen_ball.mem_nhds hzero)).hasDerivAt.sub_const (φ 0)
    apply hh.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [hN z hz]
    rfl
  have hG (z : ℂ) : N (G (OnePoint.some z)) = OnePoint.some (deriv φ 0 * z) := by
    change T (M.symm (M (P38.affineSphere (deriv φ 0) (φ 0) ha (OnePoint.some z)))) = _
    rw [M.symm_apply_apply]
    simp [T]
  exact ContinuousMap.Homotopic.trans
    ((affine_positive (deriv φ 0) (φ 0) ha).trans (mobius_positive hM))
    (homotopic_of_local_derivative H G N ha h0 hder hG).symm

theorem InteriorCut_extension_positive {γ : ℝ} {x : PalmPoint} {b : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x b d e)
    (he : Function.Injective e) (hs : x.2.1.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ x.2.1.trace) :
    ∃ H : Sphere ≃ₜ Sphere, PositiveSphere H ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension e z) ∧
      H '' (OnePoint.some '' sphere (0 : ℂ) 1) = x.2.1.trace ∧
      H '' (OnePoint.some '' ball (0 : ℂ) 1) = sideDomain x.2.1 b := by
  obtain ⟨H, hH, hr, hd⟩ := InteriorCut_extension h he hs hi
  refine ⟨H, ?_, hH, hr, hd⟩
  obtain ⟨M, φ, hM, hφ, hφi, -, hφe, -⟩ := h
  exact conformal_germ_positive H M hM hφ hφi fun z hz =>
    (hH z (ball_subset_closedBall hz)).trans (hφe z hz)

theorem PositivePlacement.post {x : S09.FiniteSample} {G : S09.Source x ≃ₜ Sphere}
    (hG : S09.PositivePlacement x G) {H : Sphere ≃ₜ Sphere} (hH : PositiveSphere H) :
    S09.PositivePlacement x (G.trans H) := by
  obtain ⟨f, hf, h⟩ := hG
  exact ⟨f, hf, hH.comp h⟩

#print axioms InteriorCut_extension_positive
#print axioms PositivePlacement.post
end CriticalFK.P495
