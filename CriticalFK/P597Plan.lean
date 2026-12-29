import CriticalFK.P597Assembly
import CriticalFK.P597Patch

/-! Independent obligations for the actual two-scale comparison. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P597
open I01

/-- Expand the three normalized countable samplers in I01DefsReference and
S13DefsFiniteReference. Their supports are independent of positive P; empty
fibers have the same cemetery at both sizes. The atomic likelihood therefore
changes the full raw law, and independent seeds cancel. Prove Borel readouts
before mapping. Use S14.RawReferenceUnitDensity and P322Density. -/
def Gap1 : Prop :=
  ∀ d : ReferenceProblem, d.Valid →
    (∀ j, IsProbabilityMeasure (referencePairLaw d.c d.b (d.P j) (d.F j d.c d.b))) ∧
    (∀ j, IsFiniteMeasure (weightProjection (d.lift j))) ∧
    ∀ᶠ j in atTop, d.reunit j = weightProjection (d.lift j)

/-- Expand rawLikelihood into positive-count factors and the conditional
Gaussian-normalizer ratio. Use S13.U7_4_gaussian (P310Main), the exact retained
lattice and the chunk-discrepancy tightness. On compact valid parameter tubes
the likelihood converges uniformly to a positive continuous parameter function;
exhaust the tubes to get joint weak convergence with arbitrary Borel readings.
This asserts no uniform-integrability estimate. -/
def Gap2 : Prop :=
  S13.U7_4_gaussian → ∀ d : ReferenceProblem, d.Valid →
    ∃ w : BlockParameter → ℝ, Measurable w ∧
      (∀ᵐ s ∂d.old.fst, 0 < w s) ∧
      S03.WeakLimit d.lift (d.old.map fun z => (z,w z.1))

/-- Prove uniform integrability of the atomic likelihood independently of the
readers. Under the new raw law, bound the complement of positive compact count,
endpoint and discrepancy tubes; on each tube both Gaussian normalizers have
uniform positive bounds. Use S13.U7_4_gaussian and the normalized count tails,
not a second-moment bound (large ratios need not have one). -/
def Gap3 : Prop :=
  S13.U7_4_gaussian → ∀ d : ReferenceProblem, d.Valid → TailControl d.lift

/-- Truncate the lifted likelihood, use P306.weightedTest, then remove the
truncation using TailControl; the constant test gives total mass one. Transport
the resulting weak limit from old units to new units using the exact raw
readout identities, P314Scales/P322Ratios and GMCTilings.CadlagPath's
tendsto_iff_forall_timeChange. This part uses no Gaussian estimate. -/
def Gap4 : Prop :=
  ∀ d : ReferenceProblem, d.Valid → ∀ w : BlockParameter → ℝ, Measurable w →
    (∀ᵐ s ∂d.old.fst, 0 < w s) → IsProbabilityMeasure d.old →
    (∀ j, IsFiniteMeasure (weightProjection (d.lift j))) →
    (∀ᶠ j in atTop, d.reunit j = weightProjection (d.lift j)) →
    S03.WeakLimit d.lift (d.old.map fun z => (z,w z.1)) → TailControl d.lift →
    (∫⁻ s, ENNReal.ofReal (w s) ∂d.old.fst) = 1 ∧
      d.new = (d.old.withDensity (fun z => ENNReal.ofReal (w z.1))).map
        (fun z => (convertParameter d.r z.1,convertPayload d.r z.2))

/-- Construct a finite measure with exactly the protecting-signature null sets
(for exact sizes only charts with a reservoir count, as in L7.20).
Use a positive summable mixture over countably many charts, blocks and bounded
mark restrictions, normalizing each finite measure. Prove measurability of
blockPlaces and null measurability of BlockProtects by countable rational tests;
entry measurability is supplied by E7_2_embedded_actual. Kernel equality sets
are measurable on the standard Borel profile space. -/
def Gap5 : Prop :=
  E7_2_embedded_actual →
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsFiniteMeasure x.primary.law] (Φ : UnitReading) (T : CostUnits) (L : BlockLimits Ω),
    IsProfileReading Φ → IsSurfaceBlocks κ x T (stageReaders Φ T) L →
    ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∃ μ : Measure LocalSignature, IsFiniteMeasure μ ∧ SignatureControl κ x T L g K μ

/-- Compare the two actual posterior laws only on their common signature class.
Disintegrate each reference law after revealing entry modes and continuation
trees (F08.reveal_disintegration); a positive density of BlockParameter cancels
there too. Identify the actual versions using E7_2_embedded_actual and stable
SurfaceBlockLimits, then push through ReadsProfiles and its covariance. Match
equal local types using SameLocal. No pointwise version selection here. -/
def Gap6 : Prop :=
  E7_2_embedded_actual →
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits) (L : BlockLimits Ω)
    (N : BlockLimits Ω') (r : ℝ) (hr : 0 < r), IsProfileReading Φ →
    IsSurfaceBlocks κ x T (stageReaders Φ T) L →
    IsSurfaceBlocks κ' y T (stageReaders Φ T) N →
    (∀ c : FiniteChartCode, c.Separable → ∀ b,
      S13.L7_21_reference (L.reference c b) (N.reference c b)
        (parameterEquiv r hr) (payloadEquiv r hr)) →
    ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∀ μ ν : Measure LocalSignature, IsFiniteMeasure μ → IsFiniteMeasure ν →
    SignatureControl κ x T L g K μ → SignatureControl κ' y T N g K ν →
    ∀ Q Q' : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Q → IsMarkovKernel Q' →
    ProfileRep κ x T L g K Q → ProfileRep κ' y T N g K Q' →
    OverlapCompatible μ ν (signatureEquiv r hr) Q Q'

theorem L7_21_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (hg : S13.U7_4_gaussian) : I01.L7_21_actual := by
  intro P P' r hr hP hP' hratio F hF c hc b old new hold hnew
  let d : ReferenceProblem := ⟨P,P',r,F,c,b,old,new⟩
  have hd : d.Valid := ⟨hr,hP,hP',hratio,hF,hc,hold,hnew⟩
  obtain ⟨hp,hfin,hexact⟩ := h1 d hd
  obtain ⟨w,hw,hpos,hjoint⟩ := h2 hg d hd
  have hprob : IsProbabilityMeasure old := probability_of_weak hp hold
  obtain ⟨hmass,heq⟩ := h4 d hd w hw hpos hprob hfin hexact hjoint (h3 hg d hd)
  refine ⟨parameterEquiv r hr,payloadEquiv r hr,fun _ => rfl,fun _ => rfl,?_⟩
  exact S13.L7_21_of old new _ _ P314.L7_21_scales_of
    (reference_of_normalized old new r hr hprob w hw hpos hmass heq) P314.L7_21_kernels_of

theorem L7_21_kernels_actual_plan (h21 : I01.L7_21_actual)
    (h20 : I01.L7_20_kernels_actual) (he : I01.E7_2_embedded_actual)
    (h5 : Gap5) (h6 : Gap6) : I01.L7_21_kernels_actual := by
  intro κ κ' Ω Ω' _ _ x y _ _ Φ T L N r hΦ hx hy hr hratio g hg K hK
  have hrefs : ∀ c : FiniteChartCode, c.Separable → ∀ b,
      S13.L7_21_reference (L.reference c b) (N.reference c b)
        (parameterEquiv r hr) (payloadEquiv r hr) := by
    intro c hc b
    obtain ⟨s,u,hs,hu,h⟩ := h21 x.primary.scale y.primary.scale r hr
      (surface_scale_tendsto κ x hx.1) (surface_scale_tendsto κ' y hy.1) hratio
      (stageReaders Φ T) hx.2.2.2.1 c hc b (L.reference c b) (N.reference c b)
      (hx.2.2.2.2.1 c b).2 (hy.2.2.2.2.1 c b).2
    have es : s = parameterEquiv r hr := MeasurableEquiv.ext (funext hs)
    have eu : u = payloadEquiv r hr := MeasurableEquiv.ext (funext hu)
    simpa only [es,eu] using h.2.1
  obtain ⟨Q,hQ,hQall⟩ := h20 Φ hΦ g hg K hK L.reference
  obtain ⟨Q',hQ',hQall'⟩ := h20 Φ hΦ g hg K hK N.reference
  have hrep : ProfileRep κ x T L g K Q := hQall κ Ω x T L hx rfl
  have hrep' : ProfileRep κ' y T N g K Q' := hQall' κ' Ω' y T N hy rfl
  obtain ⟨μ,hμ,hctrl⟩ := h5 he κ Ω x Φ T L hΦ hx g hg K hK
  obtain ⟨ν,hν,hctrl'⟩ := h5 he κ' Ω' y Φ T N hΦ hy g hg K hK
  have hover := h6 he κ κ' Ω Ω' x y Φ T L N r hr hΦ hx hy hrefs
    g hg K hK μ ν hμ hν hctrl hctrl' Q Q' hQ hQ' hrep hrep'
  let := hμ
  let := hν
  let := hQ
  let := hQ'
  obtain ⟨Z,Z',hZ,hZ',hequiv,hae,hae'⟩ :=
    patch_versions μ ν (signatureEquiv r hr) Q Q' hover
  exact ⟨Z,Z',hZ,hZ',hequiv,hctrl.2 Q Z hQ hZ hae hrep,
    hctrl'.2 Q' Z' hQ' hZ' hae' hrep'⟩

end CriticalFK.P597
