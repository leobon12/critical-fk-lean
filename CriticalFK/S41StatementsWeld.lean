import CriticalFK.S41DefsLaws
import MoT.Anc_12_2Def

/-! S41, statements 4: a decorated surface is a Borel function of its ordered pieces at γ = 2.
Removability enters only through `PairRem` (S41DefsWeld), which `S45.U1_pair` gives for two good chords. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## The cuts which occur -/

/-- The first cut (trunk in `D_2`) and the four versions of the second cut (line in `D_3`). -/
inductive CutKind | trunk | line (back : Bool) (t : Side)
def CutKind.surface : CutKind → Measure HField
  | .trunk => D2
  | .line _ _ => D3
def CutKind.curve : CutKind → Measure Curve
  | .trunk => trunkLaw 2
  | .line back t => lineLaw back t
/-- Surface with independent curve. -/
def CutKind.law (k : CutKind) : Measure Cut := k.surface.prod k.curve

/-- **Interface to S45** (parts U1 to U3): there is a class of traces, every pair of which is removable, which contains almost surely the
traces of the four chords, and of the lines sampled from ∞.
from: `S45.U1_pair`, goodness of the chords (S45, parts U2, U3), `S45.GoodImage` for `turnCurve`; see `S41GlueU.lean`. -/
def LinesRemovable : Prop := ∃ 𝒞 : Set (Set ℂ), RemClass 𝒞 ∧
  (∀ ρL ρR : ℝ, Force ρL → Force ρR → ∀ᵐ c ∂adjLaw 4 ρL ρR, c.finiteTrace ∈ 𝒞) ∧
  ∀ back t, ∀ᵐ c ∂lineLaw back t, c.finiteTrace ∈ 𝒞

/-! ## Rigidity -/

/-- **U4, rigidity** (`MoT.S12E2.rigid` at γ = 2): two configurations with the same ordered pieces differ by one dilation. Deterministic.
from: `MoT.S12E1.arcs_match`, `MoT.S12E2.compare` with `bank 2` for `bankLen` and `PairRem` in `paste_chart` (S12E2B);
the field: equal off the curve, then `MoT.S15O1.field_unique` (replaces `area_eq` and `recover`). -/
def U4_rigid : Prop := ∀ x y : Anc.Weld, Weldable2 x → Weldable2 y → PairRem H x.c.finiteTrace y.c.finiteTrace →
  x.sides 2 = y.sides 2 → ∃! a : ℝ, 0 < a ∧ y = x.dilate 2 a

/-- **U4, Borel inverse** (`MoT.S13R3.inverse` at γ = 2); in the last clause the second configuration must be good, too. `Fine` is asked
of almost every value under the LAW of the data: `𝒞` need not be measurable.
from: U4_rigid, `MoT.S13R3`, `MoT.S13R3M` (Lusin-Souslin). -/
def U4_inverse : Prop := ∀ 𝒞 : Set (Set ℂ), RemClass 𝒞 →
  let Fine := fun x : Anc.Weld => Weldable2 x ∧ x.normalized ∧ x.c.finiteTrace ∈ 𝒞
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Anc.Weld),
    AEMeasurable (fun ω => (X ω).data) P → AEMeasurable (fun ω => (X ω).sides 2) P →
    (∀ᵐ z ∂P.map fun ω => (X ω).data, Fine ⟨z.1.1, z.1.2, z.2.1, z.2.2⟩) →
    ∃ f : Chain (Bead 2) × Chain (Bead 2) → (HField × Curve) × Measure ℝ × Measure ℂ,
      Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides 2) = (X ω).data) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Anc.Weld),
        AEMeasurable (fun ω => (Y ω).data) P' → HasLawOn P' (fun ω => (Y ω).sides 2) (P.map fun ω => (X ω).sides 2) →
        (∀ᵐ ω ∂P', Fine (Y ω)) → ∀ᵐ ω ∂P', f ((Y ω).sides 2) = (Y ω).data

/-- **U4, the cuts of S41 are configurations**: for every listing of the pieces, with the length read on the left pieces as length
on the curve.
from: C1, C2,
`MoT.S15O3F.ae_latH`, `ae_bead` (field in `H^{-1/8}`), `MoT.S15O1.ae_thin_chord`. -/
def U4_weldable : Prop := ∀ k : CutKind, ∀ᵐ p ∂k.law, (∃ d, IsCut 2 p.raw d) ∧ ∀ d, IsCut 2 p.raw d → Weldable2 (p.weld d)

/-- **U4, one cut**: one Borel map gives back the surface with its curve from the two ordered lists of pieces, on every space and in every
chart, for every law which is absolutely continuous (chosen lengths, chosen beads of a chain).
from: LinesRemovable, U4_weldable, U4_rigid (`CriticalFK.P437.U4_one_of`) or U4_inverse; as `MoT.Full.item1_4_every`. -/
def U4_one : Prop := ∀ k : CutKind, ∃ f : Chain (Bead 2) × Chain (Bead 2) → DBead 2 1, Measurable f ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Cut), AEMeasurable (fun ω => (X ω).surface 2) P →
    P.map (fun ω => (X ω).surface 2) ≪ k.law.map (Cut.surface 2) → ∀ᵐ ω ∂P, f ((X ω).sides 2) = (X ω).surface 2

/-- **U4, finitely many cuts one after the other** (`Cutting`): all cut surfaces are a Borel function of the final pieces, listed in
order, with holes which carry the number of the step where the bead was cut. The kinds `τ` of the steps are fixed.
from: U4_one, induction from the last step; `MoT.SrfChain` (measurable maps of chains). -/
def U4_many : Prop := ∀ (K : ℕ) (τ : ℕ → CutKind),
  ∃ f : (Fin K × Side → Chain (Bead 2 ⊕ ℕ)) → Fin K → DBead 2 1, Measurable f ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (C : Cutting Ω K), (∀ᵐ ω ∂P, C.Valid ω) →
      (∀ k < K, AEMeasurable (fun ω => Cut.surface 2 (C.X k ω, C.c k ω)) P ∧
        P.map (fun ω => Cut.surface 2 (C.X k ω, C.c k ω)) ≪ (τ k).law.map (Cut.surface 2)) →
      ∀ᵐ ω ∂P, f (C.final ω) = C.surfaces ω

/-! ## The outside of a hole (E2) -/

def closedH : Set ℂ := {z | 0 ≤ z.im}

/-- `φ` identifies the surface `h` outside `K` with the surface `h'` outside `K'`: a homeomorphism up to the real line, conformal, which
carries the field, and keeps the lengths from 0 on both rays. `K = K' = closedH`: nothing but equal total lengths. -/
structure OutsideMatch (h h' : HField) (K K' : Set ℂ) (φ : ℂ → ℂ) : Prop where
  closed : IsClosed K ∧ IsClosed K'
  bij : BijOn φ (closedH \ K) (closedH \ K')
  cont : ContinuousOn φ (closedH \ K)
  inv : ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedH \ K') ∧ LeftInvOn ψ φ (closedH \ K)
  conf : DifferentiableOn ℂ φ (H \ K) ∧ MapsTo φ (H \ K) H
  field : chg 2 (win (H \ K)) φ h' = restrictField (win (H \ K)) h
  total : ∀ s, len 2 s h = len 2 s h'
  length : ∀ (s : Side) (x : ℝ), 0 < x → ((s.sign * x : ℝ) : ℂ) ∉ K → ∃ x' : ℝ, 0 < x' ∧
    φ ((s.sign * x : ℝ) : ℂ) = ((s.sign * x' : ℝ) : ℂ) ∧ bank 2 h s (Ioc 0 x) = bank 2 h' s (Ioc 0 x')

/-- The list with the entry `m` replaced by a hole. -/
def holed (r : RawChain HField) (m : ℕ) : Chain (Option (Bead 2)) :=
  Chain.mk fun j => (r j).map fun q => (q.1, if j = m then none else some (Bead.of 2 q.2))

/-- A closed set of the chart of a piece, seen in the surface (with the marks of the piece, if it reaches them). Only the part of `K` in
the closed half-plane counts: elsewhere the chart has no meaning. -/
def inSurface (p : Piece) (K : Set ℂ) : Set ℂ := pt ⁻¹' closure (p.F '' (pt '' (K ∩ closedH)))

/-- **U4, glued outside**: if all pieces agree except one, and this one agrees outside `K`, then the surfaces agree outside the image
of `K`. Start with `K = K' = closedH` (the last piece is a hole), then apply it to the earlier cuts: finitely many times, the lines are
removed from the last to the first. This is the outside of a loop in E2 (an annulus; the seams are the lines).
from: the proof of U4_rigid with one piece left out; `PairRem` on the open set `H \ K` (this is why it is local); `field_unique`. -/
def U4_outside : Prop := ∀ x y : Anc.Weld, Weldable2 x → Weldable2 y → x.ray = lenM 2 x.h → y.ray = lenM 2 y.h →
  PairRem H x.c.finiteTrace y.c.finiteTrace → ∀ d e : Side → CutData, IsCut 2 x.raw d → IsCut 2 y.raw e →
  ∀ (s : Side) (m n : ℕ), ((d s).out m).isSome → ((e s).out n).isSome → holed (d s).out m = holed (e s).out n →
    plainBeads 2 (d s.opp).out = plainBeads 2 (e s.opp).out →
  ∀ (K K' : Set ℂ) (φ : ℂ → ℂ), OutsideMatch (fieldAt (d s).out m) (fieldAt (e s).out n) K K' φ →
    ∃ ψ : ℂ → ℂ, OutsideMatch x.h y.h (inSurface ((d s).piece m) K) (inSurface ((e s).piece n) K') ψ ∧
      ψ '' (x.c.finiteTrace \ inSurface ((d s).piece m) K) = y.c.finiteTrace \ inSurface ((e s).piece n) K'

/-! ## Checks -/

example : CutKind.law .trunk = D2.prod (adjLaw 4 (-1) (-1)) := by
  show D2.prod (trunkLaw 2) = _; rw [trunkLaw_two]
/-- With the whole surface as hole only the total lengths are compared. -/
example (h h' : HField) (φ : ℂ → ℂ) (H1 : ∀ s, len 2 s h = len 2 s h')
    (H2 : chg 2 (win (H \ closedH)) φ h' = restrictField (win (H \ closedH)) h) : OutsideMatch h h' closedH closedH φ where
  closed := by
    have : IsClosed closedH := isClosed_le continuous_const Complex.continuous_im
    exact ⟨this, this⟩
  bij := by simp [BijOn, InjOn, SurjOn]
  cont := by simp
  inv := ⟨id, by simp, by simp [LeftInvOn]⟩
  conf := by
    have : H \ closedH = ∅ := eq_empty_of_forall_notMem fun z hz => hz.2 (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz.1).le)
    rw [this]; exact ⟨differentiableOn_empty, fun _ h => h.elim⟩
  field := H2
  total := H1
  length := by
    intro s x _ hx; exact absurd (show (0 : ℝ) ≤ (((s.sign * x : ℝ) : ℂ)).im by rw [Complex.ofReal_im]) hx

end CriticalFK.S41
