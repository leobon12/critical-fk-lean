import CriticalFK.S16DefsDistortion
import CriticalFK.S16DefsReaders
import CriticalFK.S16DefsSamplers
import CriticalFK.S16DefsGaussianSamplers
import CriticalFK.S16DefsConformal
import CriticalFK.S16DefsLocalReaders
import CriticalFK.S16DefsSurvey
import CriticalFK.S16DefsLocality
import CriticalFK.S16StatementsConformal
import CriticalFK.S16StatementsRing
import CriticalFK.S16StatementsTransfer
import CriticalFK.S16StatementsReconstruction
import CriticalFK.S16StatementsSampling
import CriticalFK.S16StatementsLocality
import CriticalFK.S16StatementsGaussian
import CriticalFK.S16StatementsBoundary
import CriticalFK.S16DefinitionFacts
import CriticalFK.S16DefinitionChecks
import CriticalFK.S16DefinitionChecksExtra

/-! S16 entry point. These assembly proofs use the named proposition contracts
by logic alone. They do not assert that these propositions hold.
U8.7b is separately discharged by the already proved P04 theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.S16

/-- Printed C8.4: apply one common variational bound to every fixed test. -/
theorem C8_4_of (hVariational : DensityVariationalBound) : C8_4 := by
  intro f h
  constructor
  · intro δ hδ
    obtain ⟨a, E, ha, hE, hfin, hn⟩ := h.1 δ hδ
    obtain ⟨c, hc, hΓ⟩ := hVariational a E ha hE hfin
    refine ⟨c, hc, ?_⟩
    filter_upwards [hn] with n hn
    exact hΓ _ hn
  · intro χ hχ K hK q hq
    obtain ⟨a, E, ha, hE, hfin, hn⟩ := h.2 χ hχ K hK q hq
    obtain ⟨c, hc, hΓ⟩ := hVariational a E ha hE hfin
    refine ⟨c, hc, ?_⟩
    intro x r hr hxr
    filter_upwards [hn x r hr hxr] with n hn
    exact hΓ _ hn

/-- Printed P8.5: limit identification plus all joint observation transfers. -/
theorem P8_5_of (hIdentify : U8_5d) (hTransfer : U8_5e) : P8_5 := by
  refine ⟨?_, hTransfer.2⟩
  intro Ω _ P _ f a b hInput
  filter_upwards [hIdentify.2 Ω P f a b hInput] with ω hω
  exact ⟨hω.1, hω.2, hTransfer.1 (f ω) (prescribedNormalization (b ω)) hω.1⟩

/-- Printed L8.6: global real reconstruction and periodic signed-wall reader. -/
theorem L8_6_of (hGlobal : U8_6d) : L8_6 :=
  ⟨hGlobal.2.1, hGlobal.2.2⟩

/-- Printed P8.7: identify the full sampler, remove it, and retain products. -/
theorem P8_7_of (hLimit : U8_7c) (hIndep : U8_7b)
    (hProduct : ProductRemoval) : P8_7 := by
  intro Ω F Y A mΩ sΩ mF tF pF bF mY tY pY bY nY mA tA pA bA nA
    P hP fields profiles aux μ k q hq separated hF hZ hA hStable hProd
  have hs := hLimit.2.2 Ω F (ℕ → Y) A P fields profiles aux μ k q hF hZ hA hStable
  have hi := hIndep Ω F (ℕ → Y) A P fields profiles aux hF hZ hA q hq hs
  exact ⟨hi.2, hProduct Ω F Y A P fields profiles aux separated hF hZ hA hi.2 hProd⟩

/-- Printed L8.8, for the owner's fixed true profile extraction E. -/
theorem L8_8_of {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}
    (E : FieldKernelExperiment Ω W) (hWhole : WholeLoopKernelLocality E)
    (hSmooth : SmoothKernelComparison E) (hConstant : ConstantBufferComparison E) :
    L8_8 E := ⟨hWhole,hSmooth,hConstant⟩

/-- Printed P8.9, including Hilbert-space shifts and the finite-recipe bounds. -/
theorem P8_9_of (hClass : FullShiftAssembly) (hGaussian : U8_9c) : P8_9 :=
  ⟨hClass,hGaussian.2.1⟩

/-- Boundary definition: the owner event formulation and the infimal-path form. -/
theorem D9_1_of (hOwner : S17.D9_1) (hInfimum : UpperInfimalEquivalence) : D9_1 :=
  ⟨hOwner,hInfimum⟩

/-- The independently proved general conditional-sampling principle. -/
theorem U8_7b_proved : U8_7b := by
  intro Ω F Z A mΩ sΩ mF mZ sZ nZ mA sA nA P hP fields profiles aux hF hZ hA q hq hs
  let _ := hq
  exact CriticalFK.P04.sampler_conditional_independence P fields profiles aux hF hZ hA q hs

end CriticalFK.S16
