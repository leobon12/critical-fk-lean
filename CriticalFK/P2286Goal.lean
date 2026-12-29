import CriticalFK.P2114Cuts
import CriticalFK.P1899Rel
import CriticalFK.P597Units

/-! P2286: **the open statements about proportional limits** (`Even` in `P2286Class`), deterministic, about two trees v, v' which are tied: the first m addresses show the same nodes in units which differ by one factor r (r = 2^(-i) for the
shell and the prototype, r = 1 for a surface and itself). Lengths L of v are L / r in v', times τ are τ / r, fractions of rings are the same.
* `EvenLimits1`: if the cuts are the same (`CutPair` with φ = id, θ = scaling, g = id), every marked place V of v' is V = V₀ / r with V₀ the same marked place of v. Purely about `LReads`.
* `EvenLimits2`: at a common cut of tied surfaces the cuts ARE the same. Uses `P2110.Env`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2286
open I01 P701 P598 P1995 P2067 P2069 P2110 P2114 P1622

/-- The nodes at the first m addresses are the same in units with the factor r, but for the area (clauses of `P1899.FirstAlike`). -/
structure Shrunk (r : ℝ) (m : ℕ) (v v' : SurfaceInput) : Prop where
  node : ∀ d, Encodable.encode d < m → (nodeAt v' d).map P1899.noArea = (nodeAt v d).map fun p => P1899.noArea (convertNode r p)
  kid : ∀ d, Encodable.encode d < m → ∀ j p p', nodeAt v (kid d j) = some p → nodeAt v' (kid d j) = some p' → P1899.RimAlike r p p'

/-- The clocks of the first m callers run with the factor r, as long as the caller lives. -/
def ClockScaled (r : ℝ) (m : ℕ) (v : SurfaceInput) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) : Prop :=
  ∀ b p (τ : ℝ≥0), Encodable.encode b < m → nodeAt v b = some p → (τ : ℝ≥0∞) < lifeOf p → ((θ b τ : ℝ≥0) : ℝ) = τ / r

/-- Every caller has births at a dense set of times of its life. -/
def BirthsDense (v : SurfaceInput) : Prop := ∀ b p (s t : ℝ≥0), nodeAt v b = some p → s < t → (t : ℝ≥0∞) < lifeOf p → ∃ n k τ, BornAt v b n k τ ∧ s < τ ∧ τ < t

/-- Cells and rings of the first m addresses are the same subsets of the sphere, through w ↦ z + a w; rings are run with the same fractions (`P1899.SameCell`, `P2030.SameRings`). -/
structure SamePlaces (z a : ℂ) (m : ℕ) (v v' : SurfaceInput) (γ γ' : S12.Address → ℝ → ST1.Sphere) : Prop where
  cell : ∀ d, Encodable.encode d < m → core .marks v d = affineSphere z a '' core .marks v' d
  kid : ∀ d, Encodable.encode d < m → ∀ j, core .marks v (kid d j) = affineSphere z a '' core .marks v' (kid d j)
  ring : ∀ d, Encodable.encode d < m → (d = [] ∨ ∃ p, nodeAt v d = some p ∧ p.2.1 = true) → ∀ s ∈ Icc (0 : ℝ) 1, affineSphere z a (γ' d s) = γ d s

/-- MARKED PLACES SCALE (deterministic, no surface, no measure). Induct over `f: Spot` (b, l, W general), `cases` on `LReads`, as in `P2188.reads_unique` (`P2188Unique.lean`), which has the same case list; `P2114.Gap8` is the model with φ, θ, g general.
One path: p' with `noArea p' = noArea (convertNode r p)` has `sourceOf` equal, `lifeOf p' = lifeOf p / r`, `path p' = convertPath r (path p)`, and `P597.convertPath_apply` gives path' t = r⁻¹ • path (r t). So first (file 1, `P2114Defs` for the words):
`sideVal`, `leftLim`, `valAt`, `lowLim` at cuts (θ c, bit) with c < life (`ClockScaled`; between two such cuts r · s runs through [c₁,c₂]) are those of p divided by r; `perimOf`, `srcOf`, `aimOf`, `fall`, `onKid`, `onRing` are linear.
Then (file 2) the cases: cuts from `CutPair.tick` (θ is strictly monotone, so `Le` passes to v), jumps from `CutPair.jump` (φ = id gives n' = n, and `kid b n` has a number < m, so `Shrunk.node` applies to the child), fractions from `CutPair.slice`, `CutPair.central` (g = id: the same c).
Mother of a child: `encode b < encode (kid b n)` (`P2067Names`/`P2067Codes`). Trap: outside of the life θ is not known, hence keep `Alive` from `TickIs` and `τ < lifeOf p` from `BornAt`. -/
def EvenLimits1 : Prop := ∀ (r : ℝ) (v v' : SurfaceInput) (m : ℕ) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (q' : MosaicRequests) (u' : MosaicMarks) (C' : ℕ → Bool → ℝ),
  0 < r → TreeFine v → TreeFine v' → Shrunk r m v v' → ClockScaled r m v θ → CutPair v v' q u C q' u' C' m id θ (fun _ => id) →
  ∀ (f : Spot) (b : S12.Address) (l : Loc) (W : ℝ), Encodable.encode b < m → LReads v' q' u' C' f b l W → ∃ V, LReads v q u C f b l V ∧ W = V / r

/-- THE CUTS ARE THE SAME. At a common cut (`P2110.Env`) of tied trees the partners are φ b = b (one cell belongs to one address: `P2110.rest_zero`), the change of time is θ τ = τ / r while b lives (it maps births to births of the same cell; births are dense in time),
and the cuts of the marks (w₀,l') of y are exactly those of the marks u of x, at the same fractions of the rings (`P2114.cuts_near` for every δ, at w = w₀). Taken by P2286. -/
def EvenLimits2 : Prop := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (w₀ : Seeds) (m : ℕ)
  (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (r : ℝ) (D D' : K13.Data) (V V' : S12.Address → K13.Visit), 0 < r → P2110.Env x y z a h ω u ω' h' l' w₀ m φ θ → P1996.Unique (surfaceInput x ω) → BirthsDense (surfaceInput x ω) →
  Toured (surfaceInput x ω) D V → Toured (surfaceInput y ω') D' V' →
  Rims x y z a h ω u ω' m φ (ringPath (surfaceInput x ω) D V) (ringPath (surfaceInput y ω') D' V') (fun _ => id) →
  Shrunk r m (surfaceInput x ω) (surfaceInput y ω') → SamePlaces z a m (surfaceInput x ω) (surfaceInput y ω') (ringPath (surfaceInput x ω) D V) (ringPath (surfaceInput y ω') D' V') →
  ClockScaled r m (surfaceInput x ω) θ ∧ CutPair (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (cutsOf (mosaicRequests h) u) (mosaicRequests h') (w₀,l') (cutsOf (mosaicRequests h') (w₀,l')) m id θ (fun _ => id)

end CriticalFK.P2286
#check CriticalFK.P2286.EvenLimits1
