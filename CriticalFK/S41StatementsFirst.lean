import CriticalFK.S41DefsLaws

/-! S41, statements 2: the first cut, packets Q1, Q4, Q5, Q6 of H05 (section 1). `w = (κ-2)/2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## Q1: below 4 -/

/-- **Q1, thin calculus** (H05, 1(a)): the chain of cut disks up to a uniform local time is `c ∫ dT D_w(·,T) ⊗ D_w(T,·)`. The two chains
are read at the last common point of the two ranges of trunk lengths (stable subordinators of index `2/κ`).
from: `MoT.Full.item1_2_every` (W₁ = W₂ = w), `MoT.Sk15.n15_B1` (equal lengths), `MoT.S04C2B.n4_C2b`, `MoT.thinRaw_eq_disk`, Q3_chain. -/
def Q1 : Prop := ∀ γ, NearBelow γ →
  AEMeasurable (fun r => (sector γ 0 r, sector γ 1 r)) (disksUpTo γ) ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
    ∀ F : Chain (Bead γ) × Chain (Bead γ) → ℝ≥0∞, Measurable F →
      ∫⁻ r, F (sector γ 0 r, sector γ 1 r) ∂disksUpTo γ =
        c * weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left)
          fun r r' => F (plainBeads γ r, plainBeads γ r')

/-- **Q1, one disk**: all pieces are listed, the lengths on the two sides of every arc of the trunk agree, areas and outer
lengths are the ambient ones.
from: `MoT.Sk15.n15_B1`, `MoT.Full.item1_2` (AllPieces), `MoT.S13V.time_eq`, `MoT.Sk15.ae_geom`, units of S01, S04; the disk is a bead of the
chain (`MoT.S13S1.ae_beads`). -/
def Q1_match : Prop := ∀ γ, NearBelow γ → ∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), GoodCut γ p

/-! ## Q4: one bead dominates -/

/-- **Q4** (H05, 1(b)). `a = rate γ 2 = 4/κ - 1 → 0`. On a square of lengths `a^{-2}` × (cut chain up to a local time) is one cut disk, up
to `δ` in total variation; the rest of the chain is short.
from: Q3_lengths, Q3_limit (Lévy density of the perimeter `(2/γ) x^{-1-a} E[..] dx`, constant → 1), `MoT.SrfPoisson` (Campbell). -/
def Q4_one : Prop := ∀ α β : ℝ, 0 < α → α < β → ∀ δ : ℝ, 0 < δ → ∃ γ₀ < 2, ∀ γ, γ₀ < γ → NearBelow γ →
  let k := ENNReal.ofReal (rate γ 2 ^ (-2 : ℝ))
  let A := {r : RawChain (Dec hWin 1) | chainLens γ (fields r) ∈ square α β}
  k * disksUpTo γ (A ∩ {r | ENNReal.ofReal δ < restLen γ (fields r)}) ≤ ENNReal.ofReal δ ∧
  ∀ F : Dec hWin 1 → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
    Within (k * ∫⁻ r in A, F (mainBead γ r) ∂disksUpTo γ)
      (∫⁻ p in {p : Cut | sideLens γ p.1 ∈ square α β}, F (p.1, fun _ => p.2) ∂(beadLaw γ 2).prod (trunkLaw γ)) δ

/-- **Q4, no mass at trunk length 0 or ∞**, uniformly up to and with κ = 4. (At 4 the mass is `O(T dT)` near 0 and `O(T^{-4} dT)` near ∞.)
from: Q3_lengths, Q3_limit (moment 3/4), Q3_chain (scaling). -/
def Q4_tail : Prop := ∀ α β : ℝ, 0 < α → α < β → ∀ ε : ℝ, 0 < ε → ∃ γ₀ < 2, ∃ δ > 0, ∀ γ, γ₀ < γ → Near γ →
  ∫⁻ T in Ioi 0 \ Icc δ δ⁻¹,
    chainBy γ (chainWeight γ) .right T {r | (chainLen γ .left r).toReal ∈ Icc α β} *
      chainBy γ (chainWeight γ) .left T {r | (chainLen γ .right r).toReal ∈ Icc α β} ≤ ENNReal.ofReal ε

/-! ## Q5: the curves -/

/-- **Q5, convergence of the trunk** with all its pieces and their marks.
from: `IGBlueprint` traces for legal words; Bessel processes of dimension `1 + 2(ρ+2)/κ → 3/2` (both boundaries are touched); P62, P88
(Carathéodory convergence). -/
def Q5_curves : Prop := ∀ γ : ℕ → ℝ, (∀ n, NearBelow (γ n)) → Tendsto γ atTop (𝓝 2) →
  PieceConvergence (fun n => trunkLaw (γ n)) (trunkLaw 2)

/-- What is needed of the shape of a line: a simple thin chord; for every field the ordered lists of pieces exist and contain all
components of the complement. -/
def GoodShape (c : Curve) : Prop :=
  c.Simple ∧ halfChord c ∧ S15O1.IsThin hWin c.finiteTrace ∧ volume c.realTrace = 0 ∧
    ∀ h : HField, (∃ d, IsCut 2 (Cut.raw (h, c)) d) ∧ ∀ d, IsCut 2 (Cut.raw (h, c)) d → AllPieces (Cut.raw (h, c)) d

/-- **Q5, geometry at κ = 4** of the four chords and of the line in the chart of `y'`. `MoT.S12G.ChordGeom` says in particular: on a side
with force 0 one piece, on a side with force -1 infinitely many, contacts in order.
from: `MoT.S12G.chord_geometry` (stated for `k < 4`; its inputs `N7_1.legal_adj`, `N14_2.ordinary_polar` allow `k = 4`),
`MoT.S15O1.ae_thin_chord` (k ≤ 4), `MoT.Sk15.join_15_text_pieces`. -/
def Q5_geometry : Prop :=
  (∀ ρL ρR : ℝ, Force ρL → Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR,
    S12G.ChordGeom 4 (fun s => s.select ρL ρR) c ∧ GoodShape c) ∧
  (∀ᵐ c ∂viewLaw, GoodShape c ∧ Disjoint c.trace (realPt '' Ico (-1) 0)) ∧
  IsProbabilityMeasure viewLaw ∧ ∀ ρL ρR : ℝ, Force ρL → Force ρR → IsProbabilityMeasure (adjLaw 4 ρL ρR)

/-- **Q5, the lines are level lines** of ψ, and given the line, ψ in the pieces is independent with the data `pieceData`: values 0, ±2λ
outside, ∓λ on the line (H05, sections 1, 2).
from: `IGBlueprint.Steps.law/line`, `IGBlueprint.PocketFields` for `k = 4`, `InteractingSLE.WangWu` (Defs.lean:396, isLocalSet_line). -/
def Q5_line : Prop := ∀ ρL ρR : ℝ, Force ρL → Force ρR →
  (lineData ρL ρR).valid ∧ HasLawOn (lineData ρL ρR).law ((lineData ρL ρR).line 4 0 0) (adjLaw 4 ρL ρR) ∧
  Conditional (lineData ρL ρR).law ((lineData ρL ρR).line 4 0 0) id (PieceFields ρL ρR)

/-! ## Q6: the limit -/

/-- **Q6, convergence of the pieces of one disk**, tested by the two outer lengths and the Laplace functionals of both ordered lists.
At κ = 4 the length of a piece is read inside the piece.
from: Q5_curves, Q3_limit, Q3_compare, Q3_chain_limit (the limit of the boundary measures is the one of the limit field), `S06.E4_1`, `S06.L4_9`,
`S04.L4_5`; independence of field and trunk. -/
def Q6_pieces : Prop := ∀ γ : ℕ → ℝ, (∀ n, NearBelow (γ n)) → Tendsto γ atTop (𝓝 2) → ∀ (φ χ : Window1) (g g' : BeadTest),
  let I := fun η : ℝ => ∫ p, φ.fn (sideLens η p.1).1 * χ.fn (sideLens η p.1).2 *
    (laplace η .right g (pieceList η .left p) * laplace η .left g' (pieceList η .right p)) ∂(beadLaw η 2).prod (trunkLaw η)
  Tendsto (fun n => I (γ n)) atTop (𝓝 (I 2))

/-- **Q6, (C1) as an identity of measures** (H05, 1): `D_2 ⊗ SLE_4(-1;-1) = c ∫_0^∞ D_1(·,T) ⊗ D_1(T,·) dT`, for the actual ordered pieces.
from: Q1, Q4_one, Q4_tail, Q5_curves, Q6_pieces, Q3_chain, Q3_chain_limit, Q3_laplace_unique. -/
def Q6_law : Prop := CutIdentity D2 (trunkLaw 2) (chainBy 2 1 .right) (chainBy 2 1 .left)

/-- **Q6, equal lengths** on the two sides of every arc of the trunk at κ = 4; outer lengths and areas of the pieces are the ambient ones.
from: Q1_match, Q3_compare and `S06.E4_1` on compact arcs of the trunk side of each piece, Q3_chain (pure jumps: the open bead
intervals have full measure in the trunk length), Q5_geometry, `S04.CriticalBulkCovariance`. Shorter: from
Q6_law, Q5_geometry only: equal totals almost surely, also for `h + φ` (Cameron-Martin, countably many `φ`), hence equal measures. -/
def Q6_match : Prop := ∀ᵐ p ∂D2.prod (trunkLaw 2), GoodCut 2 p

/-- **(C1).** -/
def C1 : Prop := Q6_law ∧ Q6_match

/-! ## Consequences used by the lengths (K05) -/

/-- Deterministic: the total lengths of the lists are those of the surface, and both lists have the same total on the curve.
from: the clauses of `CutMatch` (`contact`, `null`, `seam`, `outer`, `diffuse`). -/
def Cut_totals : Prop := ∀ (p : Cut) (d : Side → CutData), GoodCut 2 p → IsCut 2 p.raw d →
  (∀ s, chainLen 2 s (d s).out = len 2 s p.1) ∧ chainLen 2 .right (d .left).out = chainLen 2 .left (d .right).out

/-- **(C1) for the masses**: `(a+b)^{-2} = c ∫ n_1(a,T) n_1(T,b) dT` for almost all `a, b`.
from: C1, Cut_totals, Q3_disk, Q3_chain. -/
def C1_masses : Prop := ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ᵐ p ∂volume.restrict quadrant,
  ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) = c * ∫⁻ T in Ioi 0, n1 p.1 T * n1 T p.2

end CriticalFK.S41
