import CriticalFK.S45Defs
import CriticalFK.S41DefsWeld

/-!
# S45, statements: part U1 (packet HU1), the local welding theorem

Glue: `S45Glue.lean`. The statements of parts U2, U3 are in `S45StatementsCurve.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.S45

/-- **Theorem 1.2** (U1). From: `U1_mean`, `U1_lines` (glue `U1_of`). -/
def U1 : Prop := ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), Setup Ω c S → DifferentiableOn ℂ S Ω

/-! ## Steps -/

/-- Step 0 (topology of arcs). On a compact `K`: the component of `c` through a point goes to a distance `r`; and an
excursion in a small disk has at most two end points on the circle. From: nothing (Lebesgue number, intervals of `ℝ`). -/
def ArcsReach : Prop := ∀ Ω c : Set ℂ, IsOpen Ω → Arcs Ω c → ∀ K ⊆ Ω, IsCompact K →
  (∃ r > (0 : ℝ), ∀ x ∈ c ∩ K, ¬ connectedComponentIn (c ∩ Ω) x ⊆ ball x r) ∧
  ∃ R₀ > (0 : ℝ), ∀ z ∈ K, ∀ R ∈ Ioo 0 R₀, ∀ p ∈ c ∩ ball z R, (closure (piece c z R p) ∩ sphere z R).encard ≤ 2

/-- Step A (Lemma 3.6 of the source). The image of a disk `B(z,ε)` which meets `c` is at most `C` times as large as the
image of one of the excursions near it. Uses H1 for `c`, Beurling on both sides. From: `ArcsReach`. -/
def U1_diam : Prop := ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), Setup Ω c S → ∀ K ⊆ Ω, IsCompact K →
  ∀ β β' : ℝ, 0 < β → β < β' → β' < 1 → ∃ C : ℝ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ K, (c ∩ ball z ε).Nonempty →
    ∃ e ∈ strands c z (ε ^ β') (ε ^ β), diam (S '' ball z ε) ≤ C * diam (S '' e)

/-- Step B, for ONE good set (it is used for the image of `c`): a family of disjoint connected subsets of `c ∩ K`, each of
diameter at least `D`, has at most `C D^(-p)` members, with some `p < 2`. (Cover `c ∩ K` by `D^(-p)` disks of radius
`D^(1+s)`, `(1+s) d ≤ p`; by H1 boundedly many excursions in a disk of radius `< D/2` come close to its centre; of three disjoint
connected subsets which meet one excursion the middle one lies inside it.) From: nothing. -/
def U1_count : Prop := ∀ Ω c : Set ℂ, IsOpen Ω → Arcs Ω c → H1on Ω c → BoxDim Ω c → ∀ K ⊆ Ω, IsCompact K →
  ∃ p ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ D ∈ Ioo 0 D₀, ∀ 𝒜 : Finset (Set ℂ),
    (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ c ∩ K ∧ D ≤ diam a) → (𝒜 : Set (Set ℂ)).PairwiseDisjoint id →
      (𝒜.card : ℝ) ≤ C * D ^ (-p)

/-- The mean of the diameters near `c`, divided by `ε`, tends to zero on `K`. -/
def MeanSmall (c : Set ℂ) (S : ℂ → ℂ) (K : Set ℂ) : Prop :=
  Tendsto (fun ε : ℝ => (ENNReal.ofReal ε)⁻¹ * ∫⁻ z in {z ∈ K | (c ∩ ball z ε).Nonempty}, ediam (S '' ball z ε))
    (𝓝[>] 0) (𝓝 0)

/-- Step C (Proposition 3.2 of the source). From: `U1_diam`, `U1_count` (applied to the image of `c`), sum over the dyadic sizes
of the images; the disks with an image of size at most `ε` contribute at most `ε · area(ε-neighbourhood of c) = o(ε)`. -/
def U1_mean : Prop := U1_diam → U1_count → ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), Setup Ω c S → ∀ K ⊆ Ω, IsCompact K →
  MeanSmall c S K

/-- Step D (absolute continuity on almost all lines, Morera; end of Section 3 of the source). From: nothing. -/
def U1_lines : Prop := ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), IsOpen Ω → ContinuousOn S Ω → InjOn S Ω → IsOpen (Ω \ c) →
  DifferentiableOn ℂ S (Ω \ c) → volume (c ∩ Ω) = 0 → (∀ K ⊆ Ω, IsCompact K → MeanSmall c S K) → DifferentiableOn ℂ S Ω

/-! ## Good sets: locality, subarcs, conformal images -/

/-- Goodness is local, passes to open subsets, and depends on `c ∩ Ω` only. From: nothing. -/
def GoodLocal : Prop := ∀ Ω c c' : Set ℂ, IsOpen Ω → c ∩ Ω = c' ∩ Ω →
  (Good Ω c ↔ ∀ x ∈ Ω, ∃ U ⊆ Ω, IsOpen U ∧ x ∈ U ∧ Good U c')

/-- Subarcs: a part `a` of `c` which is closed in `Ω` and whose rest is closed in `Ω` (remove the end points of the subarc
from `Ω` first: `GoodLocal`). From: nothing. -/
def GoodPart : Prop := ∀ Ω c a : Set ℂ, IsOpen Ω → a ⊆ c → IsOpen (Ω \ a) → IsOpen (Ω \ (c \ a)) → Good Ω c → Good Ω a

/-- Conformal images. From: nothing (distortion on compacts). -/
def GoodImage : Prop := ∀ (Ω c : Set ℂ) (f : ℂ → ℂ), IsOpen Ω → DifferentiableOn ℂ f Ω → InjOn f Ω → Good Ω c →
  Good (f '' Ω) (f '' (c ∩ Ω))

/-- The trace of a simple chord of the half-plane is a family of arcs in `H`. From: nothing. -/
def ArcsChord : Prop := ∀ c : Curve, c.Simple → halfChord c → Arcs H c.finiteTrace

/-! ## The form for U4 -/

/-- Two good chords are a removable pair: `CriticalFK.S41.PairRem`, which replaces `MoT.Anc.LocRemHomeo` in
`MoT.S12E2.paste_chart`. From: `U1`, `ArcsChord`, `GoodLocal`, `GoodPart`. Two points besides `U1`: `S` carries an arc of `c` onto
an OPEN part of the arc `c'`; and `S` may take values off `H` (there `S` is holomorphic off `c`, real values are removed
through the inverse map, which is holomorphic off a line). -/
def U1_pair : Prop := ∀ c c' : Curve, c.Simple → halfChord c → c'.Simple → halfChord c' →
  Good H c.finiteTrace → Good H c'.finiteTrace → S41.PairRem H c.finiteTrace c'.finiteTrace

end CriticalFK.S45
