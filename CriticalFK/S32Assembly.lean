import CriticalFK.S32StatementsCircles
import CriticalFK.S32StatementsLimits
import CriticalFK.S32StatementsTransfer
import CriticalFK.S04Statements2

/-! Logical assembly of the repaired obligations into the exact frozen target.
All hypotheses below are named closed S32 propositions. No analytic obligation
is asserted proved by this assembly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.S32

theorem diskCandidate_of (hE : E1_Existence) (z r : ℝ) (hr : 0 < r) :
    DiskCandidate z r (diskChaos z r) := by
  have h := hE z r hr
  simpa only [diskChaos, dite_eq_left h] using h.choose_spec

/-- R0 is the specification of the canonical S04 version. -/
theorem boundaryCritical_spec_of (hR : R0_ReferenceSelection)
    (U : Window) (I : Set ℝ) (hI : FlatEdge U I) :
    S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I)
      (S04.boundaryCritical U I) :=
  hR U I hI

/-- AE equality of limits is enough for the raw S04 convergence predicate. -/
theorem inProbability_congr_right {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter T} {X : T → Ω → ℝ} {Y Z : Ω → ℝ}
    (h : S04.InProbability P l X Y) (he : Y =ᵐ[P] Z) :
    S04.InProbability P l X Z := by
  intro η hη
  apply (h η hη).congr'
  exact Filter.Eventually.of_forall fun t => measure_congr (by
    filter_upwards [he] with ω hω
    simp only [hω])

/-- Equality at each sufficiently near parameter suffices; there need not be
one exceptional event valid at uncountably many parameters. -/
theorem localMeasureProbability_congr_left {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter T} {I : Set ℝ}
    {X Y : T → Ω → Measure ℝ} {N : Ω → Measure ℝ}
    (h : S04.LocalMeasureProbability P I l X N)
    (he : ∀ᶠ t in l, X t =ᵐ[P] Y t) :
    S04.LocalMeasureProbability P I l Y N := by
  intro f hf hc hs η hη
  apply (h f hf hc hs η hη).congr'
  filter_upwards [he] with t ht
  apply measure_congr
  filter_upwards [ht] with ω hω
  simp only [hω]

/-- U4.2-local-chaos, all FOUR clauses, with the original S04 choices and units.
from: R0_ReferenceSelection, R0_SelectorIdentification, R1_SignedRadius,
R2_LocalProperties, R2_InteriorTransfer, R3_SubcriticalWeyl,
R3_ContinuousWeights. C–F feed those named bridges as documented in their types. -/
theorem U4_2_local_chaos_of
    (hR : R0_ReferenceSelection) (hS : R0_SelectorIdentification)
    (hT : R1_SignedRadius) (hF : R2_LocalProperties)
    (hA : R2_InteriorTransfer) (hW : R3_SubcriticalWeyl)
    (hM : R3_ContinuousWeights) : CriticalFK.S04.U4_2_local_chaos := by
  refine ⟨?_, hA, ?_, ?_⟩
  · intro U I hI
    have hspec := boundaryCritical_spec_of hR U I hI
    exact ⟨hspec, hF U I hI (S04.boundaryCritical U I) hspec⟩
  · intro x r hr f hf hc hs
    have hlim := ((hT x r hr).2 f hf hc hs).2.2.1
    apply inProbability_congr_right hlim
    filter_upwards [hS x r hr] with Z hZ
    exact congrArg (fun μ : Measure ℝ => ∫ y, f y ∂μ) hZ.symm
  · intro Ω mΩ P hP U I H u v hI hH hLoc hu hv hcont hconv
    have : IsProbabilityMeasure P := hP
    have hlim := hM Ω mΩ P hP U I H u v (S04.boundaryCritical U I)
      hI hH hLoc (boundaryCritical_spec_of hR U I hI) hu hv hcont hconv
    apply localMeasureProbability_congr_left hlim
    have hγ : ∀ᶠ γ : ℝ in 𝓝[<] (2 : ℝ), γ ∈ Ioo (0 : ℝ) 2 :=
      Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hγ] with γ hγ
    have hw := ae_of_ae_map hH.aemeasurable ((hW U I hI γ hγ).2 (P.map H)
      (by infer_instance) hLoc)
    filter_upwards [hw, hcont] with ω hw hc
    exact (hw (u γ ω) (hc.2 γ hγ)).symm

end CriticalFK.S32
