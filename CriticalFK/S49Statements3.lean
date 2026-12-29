import CriticalFK.S49DefsCut
import CriticalFK.S01StatementsCylinder

/-! S49, statements E3 and E4: the two sides of the loops around 0 on the two-ended sphere have the product law
with the density `C l⁻⁵`, and `C = 1/π²`.

The constant. `twoEnded` has the area density `dv/v`. At area one an ordered pair of sides (side of 0, side of ∞) is a loop which separates two
independent area marks, with mass `v(1-v)` for each order; S08 counts with a fair order and the constant `1/(2π²)`, so here it is twice that, `1/π²`
(see `S49Checks`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-! ## E3 -/

/-- **E3, the inside is free on the sphere**: the identity `InsideFree` passes to the limit `l → 0`.
Proof: tests which are bounded, continuous in finitely many tests of the field on compact parts of the rings, and in the loops there; `l⁻² ·` both
sides of the identity in the disk (turned by a uniform angle: the outer root is not used). The loop `L` lies in `|z| < e^K` up to small mass, with the
area of the inside and the outside in compact windows; the ring charts of its outside in a large disk converge on compacts to those in the plane.
from: E2_deep, E2_hole, E1_polar, E1_sphere, E1_loops, E1_twoEnded, E1_marks, LoopNames, E2_count. -/
def E3_transfer : Prop := ∃ J, SphereCut J ∧ InsideFree J

/-- **E3, inversion**: `z ↦ 1/z` exchanges the two sides (`Flipped`).
from: E1_twoEnded, `S43.WholePlaneMobius`, LoopNames, Cut_unique. -/
def E3_inversion : Prop := ∀ J, SphereCut J → ∀ G : Core × Core → ℝ≥0∞, Measurable G →
  ∫⁻ r, G (r.rim.core, r.core) ∂J = ∫⁻ r, G (r.core, r.rim.core) ∂J

/-- The area of the sphere is the sum of the areas of the two sides: an independent loop has area 0. from: `S01.L2_5`, `S01.U2_5_NullSets`. -/
def E3_area : Prop := ∀ J, SphereCut J → ∀ᵐ r ∂J, mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1 ∧ mass 2 r.1.1.1 < ⊤

/-- **E3, product (Q22)**. Proof: let `κ(dl)` be the law of the perimeter with the weights `gauge / gaugeMass` for both sides. The free inside and, by
inversion, the free outside give `∫ κ(dl) coreLaw l ⊗ coreLaw l`, without any finiteness. `twoEnded` is invariant under constants and `D°(sl) = s² ·`, so
`κ(s dl) = s⁻⁴ κ(dl)`. `κ` is finite on compacts of `(0,∞)` by E4_count, E4_bound, so `κ = C l⁻⁵ dl`; `C > 0` because there are loops.
from: E3_inversion, E3_area, E1_marks, E1_gauge, E1_twoEnded, E4_count, E4_bound. -/
def E3_product : Prop := ∀ J, SphereCut J → InsideFree J → ∃ C : ℝ, 0 < C ∧ PairLaw C J

/-! ## E4, the loops around 0 -/

/-- **Exit time**: for the first loop around 0 in the disk, `T = -log` (conformal radius) is the exit time of a Brownian motion from `(-π,π)`.
from: S43 (the loop is the boundary of a cell of the two-valued set `±2λ = ±π`), `S10.twoValued` (harmonic part of ψ at 0 is a Brownian motion in
the time `-log` conformal radius: `P25Mean`), LoopNames, E2_count. -/
def E4_drop : Prop :=
  let mean := fun f : ℝ → ℝ => ∫⁻ Γ, ∫⁻ L, ENNReal.ofReal (f (-S08.logRadius L)) ∂counting (aroundAt 0) Γ ∂nest
  (∀ a : ℝ, 0 ≤ a → mean (fun T => Real.exp (-a * T)) = ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (2 * a)))) ∧
  mean id = ENNReal.ofReal (Real.pi ^ 2) ∧ (∃ b > (0 : ℝ), mean (fun T => Real.exp (b * T)) < ⊤) ∧
  ∀ᵐ Γ ∂nest, ∀ᵐ L ∂counting (aroundAt 0) Γ, 0 < -S08.logRadius L

/-- **The loops around 0 in the plane** form a stationary renewal process in the logarithm of the conformal radius, with the intensity `1/π²`; the
span of a loop has an exponential tail.
from: E4_drop, independence of the generations (S43, inside each loop an independent nested CLE4), `S43.WholePlaneMobius` (dilations), Koebe;
`S08.P5_9b` is the same for all κ. -/
def E4_chain : Prop := IsProbabilityMeasure (S08.chainShapeLaw whole) ∧ S08.chainIntensity whole = 1 / Real.pi ^ 2 ∧
  S08.chainCampbell whole = ENNReal.ofReal (1 / Real.pi ^ 2) • (volume : Measure ℝ).prod (S08.chainShapeLaw whole) ∧
  (∀ᵐ a ∂S08.chainShapeLaw whole, 0 ≤ a.2.1 ∧ 0 < a.2.2) ∧
  ∃ b > (0 : ℝ), ∫⁻ a, ENNReal.ofReal (Real.exp (b * a.2.1)) ∂S08.chainShapeLaw whole < ⊤

/-! ## E4, lengths of the loops -/

/-- Chart of the inside of the loop with shape `a` and log-radius `t`; the source omits the area mark. -/
def seamChart (t : ℝ) (a : S08.ChainShape) (u : ℂ) : ℂ := (Real.exp t : ℂ) * S08.openExtension a.1 u

/-- Length of the loop at log-radius `t` in the lateral field alone. -/
def lateralLen (t : ℝ) (x : S01.ShapeSample × S08.ChainShape) : ℝ :=
  (perim 2 (chg 2 pWin (seamChart t x.2) (S01.chargedCylinder 2 (S01.lateralField x.1)))).toReal

/-- Length of the same loop on the sphere of area one. -/
def seamLen (t : ℝ) (x : S01.ShapeSample × S08.ChainShape) : ℝ :=
  (perim 2 (chg 2 pWin (seamChart t x.2) (S01.chargedCylinder 2 (S01.criticalCylinderField x.1)))).toReal

/-- `E (length)^p` of a loop of log-radius `t` on the sphere of area one, centred at the circle of the maximum. -/
def seamMoment (p t : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (seamLen t x ^ p) ∂S08.palmShapeInput whole

/-- **The length of a loop** without the radial part of the field is positive, with a small moment, and independent of the radial part; the
radial part changes it at most by its extremes over the span. Both readings use the loop at the same log-radius `t`; the lateral law is stationary.
from: E3_transfer (positive finite perimeter and free inside), E4_chain, E1_marks (scaling and area law), `S01.L2_4`, `S01.L2_5`, `S01.E2_4`.
The moment uses InsideFree and collar-area ratios; E3_product is not an input. -/
def E4_length : Prop :=
  (∀ q : ℝ, 0 < q → ∫⁻ ω, ENNReal.ofReal (S08.totalCylinderArea 2 ω ^ (-q)) ∂S01.shapeLaw < ⊤) ∧
  (∀ t : ℝ, AEMeasurable (lateralLen t) (S08.palmShapeInput whole) ∧ AEMeasurable (seamLen t) (S08.palmShapeInput whole) ∧
    ∀ᵐ x ∂S08.palmShapeInput whole, 0 < lateralLen t x ∧ 0 < S08.totalCylinderArea 2 x.1) ∧
  (∃ p₀ > (0 : ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (lateralLen t x ^ p₀) ∂S08.palmShapeInput whole ≤ C) ∧
  (∀ t : ℝ, (S08.palmShapeInput whole).map (fun x => (lateralLen t x, x.2.2.1)) =
    (S08.palmShapeInput whole).map (fun x => (lateralLen 0 x, x.2.2.1))) ∧
  (∀ t : ℝ, IndepFun (fun x : S01.ShapeSample × S08.ChainShape => (lateralLen t x, x.2.2.1))
    (fun x : S01.ShapeSample × S08.ChainShape => (x.1.1, x.1.2.1)) (S08.palmShapeInput whole)) ∧
  ∀ t : ℝ, ∀ᵐ x ∂S08.palmShapeInput whole, let c := lateralLen t x * S08.totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ))
    c * Real.exp (-S08.radialExtreme true 2 t x.2.2.1 x.1) ≤ seamLen t x ∧
    seamLen t x ≤ c * Real.exp (-S08.radialExtreme false 2 t x.2.2.1 x.1)

/-- **Domination** in the time scale `t = T/p²`, integrable in `T`, uniform in small `p`.
from: E4_length, E4_chain (exponential tail of the span), `S01.E2_3`, `S01.E2_4` (Bessel process of dimension 3: `k^(-3/2)`), Hölder. -/
def E4_bound : Prop := ∃ q p₁ C : ℝ, 1 < q ∧ q < 3 / 2 ∧ 0 < p₁ ∧ 0 < C ∧ ∀ p ∈ Ioc (0 : ℝ) p₁, ∀ T : ℝ,
  seamMoment p (T / p ^ 2) ≤ ENNReal.ofReal (C * (1 + |T|) ^ (-3 / (2 * q)))

/-- **Limit** `p → 0`: only the Bessel process at the time `T` remains, by its scaling; `∫ E exp(-R_T) dT = 4`.
from: E4_length, E4_chain; Bessel scaling; for the integral: Green function `1/(2π|x|)` of the three-dimensional Brownian motion. -/
def E4_limit : Prop :=
  (∀ T : ℝ, T ≠ 0 → Tendsto (fun p => seamMoment p (T / p ^ 2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (S08.greenIntegrand T)))) ∧
  ∫⁻ T : ℝ, ENNReal.ofReal (S08.greenIntegrand T) = 4

/-- **Link**: moments of the perimeter under the law of the cuts. The area window `[1,e]` has mass 1 for `dv/v`.
from: E4_chain, E1_twoEnded, LoopNames; perimeter = seam length in the units of S04 (E1_chart, covariance of the critical length), roots integrate to 1. -/
def E4_count : Prop := ∀ J, SphereCut J → ∀ p : ℝ, 0 < p →
  ∫⁻ r in {r | (mass 2 r.1.1.1).toReal ∈ Icc 1 (Real.exp 1)},
      ENNReal.ofReal (((perim 2 r.core.1).toReal / Real.sqrt (mass 2 r.1.1.1).toReal) ^ p) ∂J =
    ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, seamMoment p t

/-- **E4 (Q23)**: `C = 1/π²`. The same moment from PairLaw is `(C/2) Γ(p/2)³/Γ(p)`, times `p²` it tends to `4C`; by E4_count, E4_bound, E4_limit the limit is
`(1/π²) · 4`.
from: E3_area, E1_marks (area law), `P170.radial_integral`, `P170.U5_9_moments_of`, E4_count, E4_bound, E4_limit, dominated convergence. -/
def E4_constant : Prop := ∀ (J : Measure (Rec deletedPlane)) (C : ℝ), SphereCut J → 0 < C → PairLaw C J → C = 1 / Real.pi ^ 2

end CriticalFK.S49
