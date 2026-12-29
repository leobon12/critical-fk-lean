import CriticalFK.S41DefsCut
import MoT.Anc12Weld
import MoT.Anc12Def
import MoT.S15O1A

/-! S41, definitions 3 (part U4): weldings at `γ = 2`, a surface cut by several lines one after the other. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## Removability of a PAIR -/

/-- What `MoT.Anc.LocRemHomeo` says of one curve, for two: a homeomorphism of an open patch, conformal off `c`, which
carries `c` into `c'`, is conformal. (McEnteggart, Miller, Qian, Theorem 1.2, is of this form: `c` satisfies H1 and has area
zero, `c'` satisfies H2 and has dimension below 2; packet S45.U1.) -/
def PairRem (Ω c c' : Set ℂ) : Prop :=
  ∀ U ⊆ Ω, IsOpen U → ∀ S : ℂ → ℂ, ContinuousOn S U → InjOn S U → MapsTo S (U ∩ c) c' →
    DifferentiableOn ℂ S (U \ c) → DifferentiableOn ℂ S U

/-- A class of traces in which every pair is removable. -/
def RemClass (𝒞 : Set (Set ℂ)) : Prop := ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, PairRem H c c'

/-! ## Configurations at `γ = 2` -/

/-- **`MoT.Anc.Weldable` at `γ = 2`**: the same clauses, with the critical length in place of `bankLen` (which vanishes
there). MoT recovers the field from its area (Lemma 3.3, `γ < 2` only); here the field is determined by its restriction to
the complement of the curve, because it is in `H^{-1/8}` and the curve is thin (`MoT.S15O1.field_unique`). So no area
occurs. The measures on the three arcs are data (`MoT.Anc.Weld`). -/
structure Weldable2 (x : Anc.Weld) : Prop where
  simple : x.c.Simple
  chord : halfChord x.c
  order : ∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    x.c.run t = realPt a → x.c.run u = realPt b → (t < u ↔ |a| < |b|)
  pieces : ∀ U, IsComp (half \ x.c.trace) U →
    ∃ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p ∧ p.U = U
  sobolev : NegSobolev (1 / 8) x.h
  thin : S15O1.IsThin hWin x.c.finiteTrace
  seam_on : x.seam (pt ⁻¹' x.c.openTrace)ᶜ = 0
  seam_atom : ∀ z, x.seam {z} = 0
  seam_pos : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 → 0 < x.seam (pt ⁻¹' (x.c.run '' Ioo t u))
  seam_fin : ∀ u < (1 : ℝ), x.seam (pt ⁻¹' (x.c.run '' Ioo 0 u)) < ⊤
  ray_zero : x.ray {0} = 0
  ray_diffuse : diffuseSupport {0}ᶜ x.ray
  ray_fin : ∀ s a, x.ray (Anc.raySet s (Ioc 0 a)) < ⊤
  /-- for the surfaces of S41 all lengths are finite -/
  total : x.seam univ < ⊤ ∧ ∀ s, x.ray (Anc.raySet s (Ioi 0)) < ⊤
  contact_ray : x.ray x.c.realTrace = 0
  contact_seam : x.seam {z | z.im = 0} = 0
  outer : ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank 2 (chg 2 hWin (localCoord p.F) x.h) s B = x.ray {v | (v : ℂ) ∈ Anc.bankImage p.F s B}
  inner : ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank 2 (chg 2 hWin (localCoord p.F) x.h) s.opp B = x.seam (Anc.bankImage p.F s.opp B)

/-- The length of a cut on its curve, read from the pieces on the left. -/
def seamOf (p : Cut) (d : Side → CutData) : Measure ℂ :=
  Measure.sum fun m => ((d .left).out m).elim 0 fun q =>
    (bank 2 q.2 .right).map fun x : ℝ => localCoord ((d .left).piece m).F (x : ℂ)

/-- A cut as a configuration. -/
def Cut.weld (p : Cut) (d : Side → CutData) : Anc.Weld := ⟨p.1, p.2, lenM 2 p.1, seamOf p d⟩

/-- The first piece on the side `s` which is left out: the open part of `ℍ` outside its closure. -/
def outsideOf (U : Region) : Window := win (H \ closure (pt ⁻¹' U))

/-! ## Several lines, one after the other

Step `k` cuts a bead `X k` (in any chart) by a line `c k`. For `k ≥ 1` this bead is an entry of a list of pieces of an
EARLIER step. In the final collection an entry which was cut later is replaced by a hole with the number of that step. -/

/-- Where the bead of a step comes from: earlier step, side, number in the list. -/
abbrev Source := ℕ × Side × ℕ

/-- Data of `K` cuts on a sample space. -/
structure Cutting (Ω : Type) (K : ℕ) where
  X : ℕ → Ω → HField
  c : ℕ → Ω → Curve
  /-- lists of the pieces of step `k` -/
  d : ℕ → Side → Ω → RawChain HField
  src : ℕ → Ω → Source

namespace Cutting
variable {Ω : Type} {K : ℕ}

/-- The lists are the pieces; the bead of the step `k ≥ 1` is an entry of an earlier list; no entry is cut twice. -/
structure Valid (C : Cutting Ω K) (ω : Ω) : Prop where
  lists : ∀ k < K, ∀ s, plainBeads 2 (C.d k s ω) = Cut.side 2 s (C.X k ω, C.c k ω)
  earlier : ∀ k < K, 0 < k → (C.src k ω).1 < k
  entry : ∀ k < K, 0 < k → ∃ l g, C.d (C.src k ω).1 (C.src k ω).2.1 ω (C.src k ω).2.2 = some (l, g) ∧
    Bead.of 2 g = Bead.of 2 (C.X k ω)
  once : ∀ j < K, ∀ k < K, 0 < j → 0 < k → C.src j ω = C.src k ω → j = k

/-- The step which cuts the entry `(k,s,n)`, if there is one. -/
def usedAt (C : Cutting Ω K) (ω : Ω) (e : Source) : Option ℕ :=
  if H : ∃ j, 0 < j ∧ j < K ∧ C.src j ω = e then some H.choose else none

/-- The final collection: the ordered lists of all steps, with holes. -/
def final (C : Cutting Ω K) (ω : Ω) : Fin K × Side → Chain (Bead 2 ⊕ ℕ) := fun e =>
  Chain.mk fun n => (C.d e.1 e.2 ω n).map fun q =>
    (q.1, match C.usedAt ω (e.1, e.2, n) with
      | some j => Sum.inr j
      | none => Sum.inl (Bead.of 2 q.2))

/-- All cut surfaces: the first one, and every bead which was cut later, each with its line. -/
def surfaces (C : Cutting Ω K) (ω : Ω) : Fin K → DBead 2 1 := fun k => Cut.surface 2 (C.X k ω, C.c k ω)

end Cutting

/-! ## Checks -/

/-- A removable set makes every pair removable. -/
theorem PairRem.of_locRem {Ω c c' : Set ℂ} (h : Anc.LocRemHomeo Ω c) : PairRem Ω c c' :=
  fun U hU ho S hS hi _ hd => h U hU ho S hS hi hd
example (c' : Set ℂ) : PairRem H ∅ c' := PairRem.of_locRem (Anc.LocRem.empty H).homeo

end CriticalFK.S41
