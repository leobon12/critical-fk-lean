import CriticalFK.P1171Plan
import CriticalFK.P1208Base
import IGBlueprint.Lib.N37_4FinTipHar

/-! A direct route through compactly supported Dirichlet directions. The window is
kept fixed throughout; in particular a side containing the pole needs no chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1308
open S10 P801 P1171

/-- The normalized negative Laplacian, as a test of its original window. -/
abbrev lap (U : Window) := Lib.N37_4Fin.lapT U

/-- The deterministic Gaussian factor for adding a Dirichlet direction. -/
def factor {U : Window} (θ χ : Test U) (a : ℝ) : ℂ :=
  (Real.exp (-(a ^ 2 * LQGMetric.gradEnergy θ / 2) -
    a * ∫ z, χ z * θ z) : ℝ)

/-- The character identity on one event, including tests crossing its free boundary. -/
def DirectionOn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (h : Ω → Fld U) (θ : Test U) (A : Set Ω) : Prop :=
  ∀ (a : ℝ) (χ : Test U),
    (∫ ω in A, cis (h ω (χ + a • lap U θ)) ∂P) =
      factor θ χ a * ∫ ω in A, cis (h ω χ) ∂P

/-- Only the compact avoidance events of the stable family are tested. -/
def AvoidanceDirections {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (h : Ω → Fld U) (E : Ω → Window) : Prop :=
  ∀ n, closure (points (stab n)) ⊆ points U → ∀ θ : Test U,
    tsupport θ ⊆ points (stab n) → DirectionOn P U h θ (below (stab n) E)

/-- All events read from the random window are tested on the region where a direction survives. -/
def RecordedDirections {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (h : Ω → Fld U) (E : Ω → Window) : Prop :=
  ∀ (θ : Test U) (A : Set Ω),
    MeasurableSet[MeasurableSpace.comap E inferInstance] A →
    (∀ ω ∈ A, tsupport θ ⊆ points (E ω)) → DirectionOn P U h θ A

/-- Approximation in the ambient Green seminorm by an interior Laplacian and an exterior test. -/
def StableApproximation (U D : Window) : Prop :=
  ∀ (χ : Test U) (ε : ℝ), 0 < ε → ∃ u a : Test U,
    tsupport u ⊆ points D ∧ Disjoint (tsupport a) (points D) ∧
    greenCov (points U) (χ - (lap U u + a)) (χ - (lap U u + a)) ≤ ε

/-- Deterministic density for stable windows. Follow the orthogonal-complement proof of
`P1155.dense` in P1155Dense.lean, replacing its finite exceptional boundary condition by
`N25_1.proper_cutoff_orth_mem_supported` and `N25_1.norm_sq_proj_supportedEnergy`
(N25_1MarkovGrid.lean). Stability identifies the decreasing outer energy space with the
inner one by convergence of projection norms. Orthogonality to interior Laplacians then
kills the remaining vector. Work inside the admissible ambient energy space. -/
def Gap1 : Prop :=
  ∀ (U D : Window), ZBAdmissible U → StableWindow D →
    Bornology.IsBounded (points D) → closure (points D) ⊆ points U →
    StableApproximation U D

/-- Fixed-window probabilistic step. First obtain the direction identity for tests of the
form `lap U u + a`, where `u` is supported inside and `a` outside the stable window.
The harmonic mean annihilates both interior Laplacians (`P1155.lap_harm`); insert the
exterior character using `P1155.pull` (P1155Char.lean). Pass to arbitrary ambient tests
using the supplied approximation and the GFF second moment, centering by `c` before
passing to the limit. Use `P1208.green_add_lap` for the factor. -/
def Gap2 : Prop :=
  ∀ (U : Window), ZBAdmissible U →
    (∀ n, closure (points (stab n)) ⊆ points U → StableApproximation U (stab n)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) (h : Ω → Fld U) (E : Ω → Window),
    Measurable h → P.map h = gffLaw U (fun _ => c) → Measurable E →
    (∀ᵐ ω ∂P, E ω ≤ U) → FreshAt P U h E → AvoidanceDirections P U h E

/-- Marking the avoidance identities. For fixed direction and character integrate their
bounded defect. Compact containment events generate the Borel sigma algebra of `Window`.
Use `exists_stab` to shrink stable neighbourhoods to each compact containing the direction
support; compact-containment events form a pi-system. Then use a monotone-class argument to pass to all `E`-events on which the direction is supported. The fixed
support is compact, so no uncountable almost-sure intersection occurs. See `P1150Stable`,
`P1208Joint.zero_sup`, and `MoT.S05M2.meas_sub`. -/
def Gap3 : Prop :=
  ∀ (U : Window) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld U) (E : Ω → Window),
    Measurable h → Measurable E → (∀ᵐ ω ∂P, E ω ≤ U) →
    AvoidanceDirections P U h E → RecordedDirections P U h E

/-- Reconstruct the full distributional mean from fresh directions, on an arbitrary fixed
admissible window. This is the `Test U` version of `P1208.FreshOn.exists_mean`, whose current
interface uses plane tests. Use the countable local generators of `N37_4FinTipHar`, approximate
the Green projection by normalized Laplacians, and use `N21_2.kernelMean U` for the resulting
conditional Gaussian kernel. No harmonicity or shape of the random window is needed here. -/
def Gap4 : Prop :=
  ∀ (U : Window), ZBAdmissible U → ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (E : Ω → Window),
    Measurable h → Measurable E → (∀ᵐ ω ∂P, E ω ≤ U) →
    RecordedDirections P U h E →
    ∃ (𝒦 : MeasurableSpace Ω) (g : Ω → Fld U), FullRecord (mΩ := mΩ) 𝒦 P U h g E

/-- Identify the mean of any full record using the smaller record of `E`. On each event
where a fixed test survives, compare the two conditional characteristic functions at all
real multiples, cancel the positive `E`-measurable Gaussian factor, and use uniqueness of
characters to force the mean to equal the prescribed constant. Then use countable local
test generators and continuity to obtain simultaneous equality for every surviving test.
See `P1150Weight.weight`, `P1208Harm.zero_of_chars`, `N37_4FinTipHar`. -/
def Gap5 : Prop :=
  ∀ (U : Window), ZBAdmissible U → ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h g : Ω → Fld U) (E : Ω → Window)
    (e : ℝ) (𝒦 : MeasurableSpace Ω), FullRecord (mΩ := mΩ) 𝒦 P U h g E →
    @MeanAt Ω mΩ P U h E e →
    ∀ᵐ ω ∂P, ∀ φ : Test U, tsupport φ ⊆ points (E ω) → g ω φ = ∫ z, e * φ z

/-- Assembly for exactly the requested statement. -/
theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) : P1171.Gap5 := by
  intro V t hV _ Ω mΩ _ P _ c e h E hh hl hE hsh hf hm
  have hU : ZBAdmissible (sideWindow V t) := P209.sideWindow_adm hV t
  have hs : ∀ᵐ ω ∂P, E ω ≤ sideWindow V t := hsh.mono fun _ hx => shape_le hV hx
  have hdense : ∀ n, closure (points (stab n)) ⊆ points (sideWindow V t) →
      StableApproximation (sideWindow V t) (stab n) := fun n hn =>
    h1 _ _ hU (stab_stable n).1 (stab_stable n).2 hn
  have ha := h2 _ hU hdense Ω P c h E hh hl hE hs hf
  have hd := h3 _ Ω P h E hh hE hs ha
  obtain ⟨𝒦, g, hr⟩ := h4 _ hU Ω P h E hh hE hs hd
  exact ⟨𝒦, g, hr, h5 _ hU Ω (mΩ := mΩ) P h g E e 𝒦 hr hm⟩

#print axioms Gap5_plan
end CriticalFK.P1308
