import CriticalFK.H23Near
import CriticalFK.H23Bare

/-! H23: **the repaired plan of the early joint extraction.** Unchanged: `P534.Gap2`, `P534.Gap4`, `P534.Gap5`, `P534.Gap7`. Repaired: `Gap1`, `Gap3` (H23Near); `P534.Gap6` is replaced by `Gap6a` and `Gap6b`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H23
open S48 I01 P534
open P1637 (Core)

/-- LAW AND FRAME OF THE MARKED SPHERE (kernel calculation, no maps). (1) `ExactSphere`: law of `rootsOf Φ q` is `unitRoots` (`AreaExact`), the record given the disks has density `P1816.dens` = c s^4 for
`J ⊗ phase` (`IsRecordKernel`), and `P494.scaleOf (diskPair r) = s` is the length of the loop, so the record has density c s^5 exp(-s-1/s). The frame `P1699.redMarks` puts 1/(area of the red side) and
`J ⊗ freeMarks → movedPalm` keeps `criticalDecoratedPalm` (`P1699.moved_flag`, `moved_red`: red third point = flag false; the red side becomes the side of ∞). Model: `P1816.embedding_mixed`, `record_int`,
`heavy_frame`. (2) `FreshFrame`: by the last clause of `FramedR` the pair (q, sphere) does not look at the maps given the tree, and the tree is a function of q; so it is enough that the drawn sphere given q
does not change when a new frame is drawn: two frames one after the other are one (`P1699.even_fibre`, `P783`, `P623.movedPalm`). -/
def Gap6a : Prop :=
  CriticalFK.S08.P5_9 → CriticalFK.S48.LengthAgreement → CriticalFK.S02.CLE4SphereLaw →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (n : ℕ → ℕ) (x : RawSurfaceData Ω), UnitBare n x → FramedR x → ExactSphere x ∧ FreshFrame x

/-- THE WEIGHT WHICH TAKES THE CENTRAL LOOP AWAY. Let e = density of `ExactSphere`, H(S,b) = sum of e over the loops of S whose bounded side has the colour b, g = 1/(2H). COLOUR: infinitely many loops surround ∞, so
"nesting parity" has no absolute meaning; take a Borel reference loop of S and the parity of the finite number of loops which separate it from i. (1) `sphere`: sum over i, both colours occur. (2) `finite`: by `FreshFrame`
replace g by its mean G over a new frame; G(S,i) reads areas, lengths, sides only. Let E be the loops of the finite map with both side areas ≥ δ, w their Palm weight / normalization, r their red area, and
G_δ(M,i) = (1/r_i) ∫_{red side of i} 1 / Σ_{l in E, p in the red side of l} w_l/r_l area(dp) for i in E, else 0. EXACTLY: mean of G_δ F under the exact law ≤ mean of F under `finiteLaw` (sum over i first; `P594`, `P1164`).
By `BareSpatial` (finitely many loops of E, each matched since small discs have small area; colours alternate) liminf G_δ ≥ G on {area of both sides of i > δ}. Bounded tests F ≤ 1 and E[G] = 1 give the bound: no
limit theorem for small loops, no resampling, and no determinism of fields by the tree. w_l → e: `P494` (f, base_sum), constants by comparing the masses of one window. -/
def Gap6b : Prop :=
  CriticalFK.S08.P5_9 → CriticalFK.S48.LengthAgreement → CriticalFK.S02.CLE4SphereLaw →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (n : ℕ → ℕ) (x : RawSurfaceData Ω), StrictMono n → UnitBare n x → ExactSphere x → FreshFrame x →
      ∃ g : S09.SphereMarked → ℝ≥0∞, Freed P1704.meanMarks n x g

/-! K15: `core_of` and the plan stood here. They rested on `Gap1`, which is false for some `X` (head of `P1906Close.lean`); the surface which they built from nothing would now need the exploration (K13) as well.
The assembly in use is `P1906.SpatialArrayExtractionExistsR_close` (`P1906Close.lean`). -/

end CriticalFK.H23
