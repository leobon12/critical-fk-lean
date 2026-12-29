import CriticalFK.P1080Palm
import CriticalFK.P1080Comparison

/-! The two remaining probability arguments. All deterministic, lattice,
nonemptiness, and arbitrary-predicate null transfers are already proved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

/-- Disintegrate the whole-loop Campbell measure using
P206.exists_record_kernel. Adapt P206.full_side_kernel_restrictions to
an arbitrary preliminary Q. Disintegrate PalmFresh on the same kernel,
using the countable field code and a monotone-class argument for the
complete palmPast record; retain both sides and all generations together. -/
def Gap1 : Prop :=
  S43.U6_1a → ∀ (p : Bool) (Q : Measure WallSample),
    PreliminaryCoupling p Q → FullSphereGibbs Q → RootedPalmGibbs Q

/-- Glue the two SINGLE-root kernels over the original field kernel.
On finite whole-loop windows retain earlier layers, exteriors, and failure
flags; construct AdmissiblePair before any boundary comparison. Use bounded
local densities and disk stabilization to complete unconditional disk laws,
then P38AllRadii and P206Product to exhaust into mutually null-dominating
success laws. RootMatch must match entire sides and every active child. -/
def Gap2 : Prop :=
  S43.U6_1a → S43.WholePlane → JointLocality → X6.Coalesce → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    RootedPalmGibbs Q → RootedPalmGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ i j s t, ComparisonCover p (auxiliaryLaw.compProd (K.prod L)) i j s t

/-- The exact requested proposition, conditional on the two independent
open probability lemmas. -/
theorem Gap1_plan (hC : S02.CLE4SphereLaw) (h1 : Gap1) (h2 : Gap2) :
    P1014.Gap1 := by
  apply Gap1_outline hC
  intro hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  letI := hK
  letI := hL
  have hq := h1 hF p Q hQ hgQ
  have hr := h1 hF p R hR hgR
  have hforward : ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
      QuantitativePairStar x.1.rep x.2.1 x.2.2 := by
    apply quantitativePairStar_of_slots
    intro i j s t
    exact (h2 hF hW hj hw hd p Q R hQ hR hq hr K L hK hL heK heL i j s t).ae_star hb
  have hreverse : ∀ᵐ x ∂auxiliaryLaw.compProd (L.prod K),
      QuantitativePairStar x.1.rep x.2.1 x.2.2 := by
    apply quantitativePairStar_of_slots
    intro i j s t
    exact (h2 hF hW hj hw hd p R Q hR hQ hr hq L K hL hK heL heK i j s t).ae_star hb
  exact hforward.and (ae_product_swap hreverse)

end CriticalFK.P1080
