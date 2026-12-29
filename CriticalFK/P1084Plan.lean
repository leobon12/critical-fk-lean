import CriticalFK.P1084Counting

/-! Independent analytic steps, with an assembly to the original P1024 gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1084
open S10 P203

/-- Condition at each active disk node, retaining the exterior test and the
entire counted wall. Use P203.fibre_signedSamples_product
(P203SignedConditional), P202.fibre_char (P202Fibre), and the full-record
locality hypotheses. The nodeShift removes exactly the physical midpoint.
Sum the node identities using the second moment in DiskWindow; tests fit in
the ambient disk eventually. -/
def Gap1 : Prop := Sources → ∀ p : Bool, ∀ B : Set S10.Wall,
  DiskWindow p B → ∀ φ ψ : PlaneTest, Supports B φ ψ →
    ∀ᶠ R in atTop, jointDefect p R B φ ψ = innerDefect p R B φ ψ

/-- Reroot the counted loop using a countable partition determined by its
shape, placing the original pole in the fresh cell. Retain the bounded-side
Gaussian weight, which depends only on the wall, and the supplied common lift.
Apply BoundaryComparison,
CrosscutExclusion and RerootingTopology, with DiskStabilization, to identify
this exterior record with a fresh disk record. P203.fibre_signedSamples_product
then gives its character; the second moment controls exceptional samples. -/
def Gap2 : Prop := Sources → ∀ (p : Bool) (Q : Measure WallSample),
  SphereGeometry p Q → LocalDiskLimit p Q → CountingControl p Q →
  (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) →
  ∀ B : Set S10.Wall,
  DiskWindow p B → ∀ φ ψ : PlaneTest, Supports B φ ψ →
    Tendsto (fun R => innerDefect p R B φ ψ) atTop (𝓝 0)

/-- Transfer the joint-character defect to the local sphere law. Construct
a measurable normalised local character; P209.lift_local (P209LiftLoc)
identifies it with the supplied simultaneous lift. Use LocalDiskLimit and
the second moments for uniform integrability. P1084.diskPalm_apply and
P1024.wallCampbell_marginal_apply identify the count weights; both window
masses are already finite by P1084Counting. No Gaussian identity is used
in this step. -/
def Gap3 : Prop := Sources → ∀ (p : Bool) (Q : Measure WallSample),
  SphereGeometry p Q → LocalDiskLimit p Q → CountingControl p Q →
  (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) →
  ∀ B : Set S10.Wall, DiskWindow p B → ∀ φ ψ : PlaneTest, Supports B φ ψ →
    AEStronglyMeasurable (sphereJoint φ ψ)
      ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) ∧
    Tendsto (fun R => jointDefect p R B φ ψ) atTop (𝓝 (sphereDefect Q B φ ψ))

theorem diskIdentity_of (h1 : Gap1) (h : Sources) (p : Bool)
    (h2 : ∀ B : Set S10.Wall, DiskWindow p B → ∀ φ ψ : PlaneTest, Supports B φ ψ →
      Tendsto (fun R => innerDefect p R B φ ψ) atTop (𝓝 0)) :
    DiskIdentity p := by
  intro B hB φ ψ hs
  apply (h2 B hB φ ψ hs).congr'
  filter_upwards [h1 h p B hB φ ψ hs] with R hR using hR.symm

theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    CriticalFK.P1024.Gap2 := by
  intro hF hM hD hR hj hb hx ht hs p Q hg hl hc hli
  let h : Sources := ⟨hF, hM, hD, hR, hj, hb, hx, ht, hs⟩
  apply sideGaussian_of_windows hg hc
  intro B hB φ ψ hsupport
  obtain ⟨hm, htendsto⟩ := h3 h p Q hg hl hc hli B hB φ ψ hsupport
  exact ⟨hm, tendsto_nhds_unique htendsto
    (diskIdentity_of h1 h p (h2 h p Q hg hl hc hli) B hB φ ψ hsupport)⟩

#print axioms Gap2_plan

end CriticalFK.P1084
