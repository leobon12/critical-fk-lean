import CriticalFK.P47Tilt
import CriticalFK.P47Normalization
import CriticalFK.P08L24

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

/-- Lemma 2.5. Local critical chaos convergence and the uniform lateral
fractional moment suffice; the coupling, tail and tilt lemmas are proved inputs. -/
theorem L2_5_of_local_moment (hE : CriticalFK.S01.E2_1) (hL : CriticalFK.S01.L2_4) :
    CriticalFK.S01.L2_5 := by
  have hT := P44.U2_3_Tail_of hL
  have hcrit := critical_positiveFinite hE hT
  have hcomp := shape_compactified hE hT
  have hpos : NearTwo (fun γ => ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) := by
    obtain ⟨γ₀, hγ₀, H⟩ := subcritical_finite hT
    exact ⟨γ₀, hγ₀, fun γ hγ => (H γ hγ).1⟩
  have hmom := uniform_total_moment hL
  have htotal := total_convergence hcomp.1
  have htilt := tilt_convergence P44.U2_3_Tilt_of hpos hcrit htotal hmom
  refine ⟨measurable_lateralCritical, ?_, hcomp.1, hcomp.2, hpos, hmom,
    htotal, htilt.1, htilt.2.1, htilt.2.2⟩
  filter_upwards [criticalCylinder_good hE P44.U2_2_Coupling_of, hcrit] with ω hg hp
  exact ⟨hg.1, hg.2, hp, no_end_atoms hg.2.1⟩

/-- Lemma 2.5 from the single earlier near-critical chaos statement. -/
theorem L2_5_of (hE : CriticalFK.S01.E2_1) : CriticalFK.S01.L2_5 :=
  L2_5_of_local_moment hE (P08.L2_4_of hE)

end CriticalFK.P47
