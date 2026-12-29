import CriticalFK.S45DefsCurve
import CriticalFK.S45Statements
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# S45, old notions and statements which are NOT needed any more

H2 and what led to it. Nothing on the way to `S45.U1`, `S45.U1_pair`, `S45.GoodChord` uses them; they are kept so that the
finished proofs P293, P294 (`U1_mean_of`), P303, P304 compile. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.S45

/-- Seen from `y`, off `c` and inside `B(p,δ)`, the excursion through `p` has harmonic measure at least `m`:
`u` is a witness on the open set `D`. -/
def Sees (c : Set ℂ) (p : ℂ) (δ : ℝ) (B : Set ℂ) (m : ℝ) : Prop :=
  ∃ (D : Set ℂ) (u : ℂ → ℝ), IsOpen D ∧ B ⊆ D ∧ D ⊆ ball p δ \ c ∧ InnerProductSpace.HarmonicOnNhd u D ∧
    (∀ x ∈ D, 0 ≤ u x ∧ u x ≤ 1) ∧
    (∀ x ∈ frontier D, x ∉ closure (piece c p δ p) → Tendsto u (𝓝[D] x) (𝓝 0)) ∧ ∀ y ∈ B, m ≤ u y

/-- **H2**, weak local form: near every excursion of size `δ` there is a free ball of radius `δ^α` which sees the
excursion with harmonic measure `δ^θ`; every `α > 1`, every `θ > 0`. -/
def H2on (Ω c : Set ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ α > (1 : ℝ), ∀ θ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ p ∈ c ∩ K,
    ∃ y, Sees c p δ (ball y (δ ^ α)) (δ ^ θ)

/-! ## The strong form of H2 -/

/-- Porosity: every disk `B(w,δ^γ)` contains a free disk of radius `δ^α`, `1 < γ < α` (Lemma 4.5 of the source). -/
def Porous (Ω c : Set ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ γ α : ℝ, 1 < γ → γ < α → ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ w ∈ K,
    ∃ y, ball y (δ ^ α) ⊆ ball w (δ ^ γ) \ c

/-- Every excursion of size `δ` has a place to which no other excursion comes closer than `δ^ξ`, `ξ > 1`. -/
def Apart (Ω c : Set ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ ξ > (1 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ p ∈ c ∩ K,
    ∃ w ∈ c ∩ ball p (δ / 2), c ∩ ball w (δ ^ ξ) ⊆ piece c p δ p

/-- (The free ball close to the curve is found by moving the free ball of `porous`
towards `w`, which is a point of `c`.) -/
structure SH2on (Ω c : Set ℂ) : Prop where
  apart : Apart Ω c
  porous : Porous Ω c

/-! ## SH2 -/

/-- **Two-sided Markov property**: given a piece at the start and a piece at the end, the middle part is the chord in the
remaining domain, for a legal word with the uniform boundary estimate. From: strong Markov property at both ends
(`P272.BoundaryPast`, its proof) and `IGBlueprint.Lib.N7_1All.reversal_four` (reversal for EVERY legal word at 4). -/
def MiddlePast : Prop := ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ l r : ℝ, S47.Weight l → S47.Weight r →
  ∀ S T : PrefixStop, S.Valid → T.Valid →
    Conditional ((adjLaw 4 l r).restrict (twoLive S T)) (fun c => (S.cut c, T.cut c.rev)) (middle S T)
      (fun q ν => ∃ U f w, IsComp (half \ (q.1.trace ∪ q.2.trace)) U ∧ ChordChart f U q.1.finish q.2.finish ∧ w.legal ∧
        HasLawOn (chordal 4 w) (fun d => d.map f) ν ∧ CapBound C k (chordal 4 w))

/-- **Porosity.** From: `S47.Interior`, `ReturnPast`, `H1Chord` (successive conditioning over a fixed number of points,
with the count of forced returns as in `Tortuous`; no Green's function). -/
def PorousChord : Prop := ∀ l r : ℝ, S47.Weight l → S47.Weight r → ∀ᵐ c ∂adjLaw 4 l r, Porous H c.finiteTrace

/-- **Apartness.** From: `MiddlePast`, `FreeStrands`, `PorousChord`, `H1Chord`. The most
doubtful statement of part U; its proof is a sketch. -/
def ApartChord : Prop := ∀ l r : ℝ, S47.Weight l → S47.Weight r → ∀ᵐ c ∂adjLaw 4 l r, Apart H c.finiteTrace

/-- **SH2 gives H2** (deterministic; Beurling). From: `ArcsReach`. -/
def H2ofSH2 : Prop := ∀ Ω c : Set ℂ, IsOpen Ω → Arcs Ω c → SH2on Ω c → H2on Ω c

/-! ## The old steps of `U1` -/

/-- Step B (Lemma 3.4 of the source). The image of a somewhat larger disk contains a ball of radius `(diam S(e))^α` close to
the image of `c`, for every excursion `e` in `B(z,ε^β)` whose image is not smaller than `ε^m`. Uses H2 for the image,
Beurling (far form) for `c`. From: `ArcsReach`. -/
def U1_ball : Prop := ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), Setup Ω c S → H2on (S '' Ω) (S '' (c ∩ Ω)) →
  ∀ K ⊆ Ω, IsCompact K →
  ∀ ρ β α m : ℝ, 0 < ρ → ρ < β → β < 1 → 1 < α → 0 < m → ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ K,
    ∀ q ∈ c ∩ ball z (ε ^ β), ε ^ m ≤ diam (S '' piece c z (ε ^ β) q) →
      ∃ y, ball y (diam (S '' piece c z (ε ^ β) q) ^ α) ⊆ S '' ball z (ε ^ ρ) ∧
        infDist y (S '' (c ∩ closedBall z (ε ^ ρ))) ≤ diam (S '' piece c z (ε ^ β) q)

/-- The old Step C, from H2 for the image. -/
def U1_meanH2 : Prop := U1_diam → U1_ball → ∀ (Ω c : Set ℂ) (S : ℂ → ℂ), Setup Ω c S → H2on (S '' Ω) (S '' (c ∩ Ω)) →
  ∀ K ⊆ Ω, IsCompact K → MeanSmall c S K

end CriticalFK.S45
