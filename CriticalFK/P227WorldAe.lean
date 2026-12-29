import CriticalFK.P227Big
import CriticalFK.P227Atlas
import CriticalFK.P227ExteriorAe
import CriticalFK.P231Fields

/-! P227: almost every sample has all facts of `World`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {K : Set ℂ} {U : Window}

theorem world_ae (I : Inp) {d : DepthReader} (hd : IsGraphDepth d) {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) (Z : Wins K U)
    {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) {Q : Measure ComparisonSample} [IsProbabilityMeasure Q] (hQ : FreshEndpointCoupling P Q)
    (hc : ∀ᵐ w ∂Q, Cpl d w Z.V' U) : ∀ᵐ w ∂Q, ∃ O, World d w Z A O := by
  filter_upwards [ae_base hQ (p := fun b => ∃ O, Base d b U A O) (base_ae I.p11 I.a I.b I.h I.f hd hP A), slot_ae I hP hQ, sampled_ae I hP hQ Z.le',
    sampled_ae I hP hQ (le_refl U), hc, ae_base hQ (P231.ae_sameField I.b I.h hP), miss_pole I hP hQ, exterior_ae I.li I.cr hP hQ (pt '' K) Z.V, ae_base hQ (lens_ae I hP)]
    with w h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨O, h1⟩ := h1
  exact ⟨O, h1, h2, h3, h4, h5, h6, fun s n s' n' hp hp' h => h9 s n s' n' hp hp' Z.V' Z.le' h, h7, h8⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.world_ae
