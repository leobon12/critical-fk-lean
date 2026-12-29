import CriticalFK.P1002Outline
import CriticalFK.P1002Loops

/-! P1002: after identifying all conditional loop marginals on one full
field set, three independent calculations finish P888.Gap3. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1002
open S49 ST3 P719

/-- Transport the proved loop_fibers law through the field-dependent
normalization. Use Reads.dil, P467.const_dp and P467.nrm_eq. The inherited
root_geometry event permits ViewVersion.good, and P609.pull_eq replaces
raw pullbacks by chart actions. Swap the loop and area integrals, use
P607.centered_half and halfAM = area on P610.GF. Crucially loop_fibers
holds for every mark on one full field set. -/
def Gap1 : Prop := ∀ R : Reader, Reads R →
  ∀ V : MDuo → Core, P888.ViewVersion R V →
  ∀ F : Core → ℝ≥0∞, Measurable F → ∀ᵐ h ∂S41.D2,
    (∫⁻ ψ, P610.areaMean (fun p => F (V p)) (P467.nrm h, ψ)
      ∂(S41.heights 0 0).law) = diskTest F (P467.nrm h)

/-- Identify the field-only conditional integral. Apply P610.mean_identify
(P610Kernel) to diskTest composed with fst; P607.halfTest_dil gives the
required invariance after restricting to GF. On marked_GF use
P607.rootedTest_half, P468.critical_rooted_integral (P468RootIntegral),
and P607.root_integral_disc (P607Marks). Integrate the independent nest
factor to obtain coreLaw. -/
def Gap2 : Prop := ∀ F : Core → ℝ≥0∞, Measurable F →
  ∀ᵐ q ∂P467.rho 2,
    (∫⁻ h, diskTest F (P467.nrm h) ∂P467.kb 2 q) =
      ∫⁻ y, F y ∂coreLaw (q.1 + q.2)

/-- Upgrade scalar identities to equality of the area-marked measures.
Use a positive
weight equal to S49.gauge on finite-area fields and 1 otherwise;
P616.core_finite and P601.E1_gauge_of make its core integral finite.
Apply finite_fibers (P1002Fibers), on the full set of finite weighted
masses, then cancel the weight and evaluate every test. -/
def Gap3 : Prop := ∀ V : MDuo → Core, Measurable V →
  (∀ v : ℝ, ∀ F : Core → ℝ≥0∞, Measurable F → ∀ᵐ q ∂P467.rho 2,
    (∫⁻ x, P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x)
      ∂P467.kd 2 (S41.heights v v) q) =
        ∫⁻ y, F y ∂coreLaw (q.1 + q.2)) → P888.KernelLaw V

theorem Gap3_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) :
    CriticalFK.P888.Gap3 := outline g1 g2 g3

end CriticalFK.P1002
#print axioms CriticalFK.P1002.Gap3_plan
