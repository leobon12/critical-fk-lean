import CriticalFK.S49DefsCut

/-! S49, statements E1: the critical disk seen from an area mark, and the sphere as its limit when the
boundary shrinks to the second mark. Notation: `D°(l) = discLaw 2 l`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection)

/-! ## The disk with a mark -/

/-- **The chart**: length and area of the disk are read correctly in the chart of the mark, below 2 and at 2.
from: covariance of the critical and subcritical measures under conformal maps, `S01.U2_1_Subcritical`, `S01.E2_1`, `S04.U4_1_units`, `S04DefsCharts`. -/
def E1_chart : Prop := ∀ γ, S04.Subcritical γ ∨ γ = 2 → ∀ l : ℝ, 0 < l →
  AEMeasurable (discOf γ) (markedDisk γ l) ∧ ∀ᵐ d ∂markedDisk γ l, ‖d.2‖ < 1 ∧
    (circleLen γ (discOf γ d)).map (rootMap d.2) = (d.1.2.2 : Measure ℂ) ∧
    (S41.area γ (discOf γ d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ)

/-- **Elementary properties of `D°(l)`**: perimeter `l`; area density `l² v⁻¹ exp(-l²/v)`; `D°(sl) = s² ·` (`D°(l)` plus `log s`); the root
may be moved by any fixed fraction of the length; measurable in `l`.
from: E1_chart, `S04.L4_1` (area law at 2, equal disks up to constants), `S04.L4_4_labels` (typical marks), `S04.CircleLength`. -/
def E1_marks : Prop := ∀ l : ℝ, 0 < l → SFinite (discLaw 2 l) ∧
  (∀ᵐ h ∂discLaw 2 l, S04.CircleLength (circleLen 2 h) l ∧ 0 < mass 2 h ∧ mass 2 h < ⊤) ∧
  AEMeasurable (fun h : PField => (mass 2 h).toReal) (discLaw 2 l) ∧
  (discLaw 2 l).map (fun h => (mass 2 h).toReal) = volume.withDensity (fun v => ENNReal.ofReal v * S04.areaDensity 1 l v) ∧
  (∀ s : ℝ, 0 < s → discLaw 2 (s * l) = ENNReal.ofReal (s ^ 2) • (discLaw 2 l).map fun h => shift h (Real.log s)) ∧
  (∀ t : ℝ, AEMeasurable (moveRoot 2 t) (discLaw 2 l) ∧ (discLaw 2 l).map (moveRoot 2 t) = discLaw 2 l) ∧
  ∀ G : PField → ℝ≥0∞, Measurable G → Measurable fun l : Ioi (0 : ℝ) => ∫⁻ h, G h ∂discLaw 2 l

/-- Boundary length is covariant in all conformal collars at once.
from: `S04.U4_3_charge_factor_repaired` (simultaneous covariance), E1_marks (no atoms at the cut). -/
def E1_charted : Prop := ∀ l : ℝ, 0 < l → ∀ᵐ h ∂discLaw 2 l, Charted h

/-- The mean of the gauge is `∫ l² / (v (1+v)) exp(-l²/v) dv`. from: E1_marks. -/
def E1_gauge : Prop := ∀ l : ℝ, 0 < l → 0 < gaugeMass l ∧ gaugeMass l < ⊤ ∧
  gaugeMass l = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (l ^ 2 / (v * (1 + v)) * Real.exp (-(l ^ 2) / v))

/-! ## Polar coordinates around the mark -/

/-- The other end of the strip in the chart `discOf`: `rootMap z (farEnd z) = 1`. -/
def farEnd (z : ℂ) : ℂ := -((1 - z) * (1 + star z)) / ((1 + z) * (1 - star z))

/-- Free field on the disk with the insertion `-γ log|u|` at the mark and `-γ log|u-x| - γ log|u-y|` at two points of the circle; the constant
part is still free. -/
def inserted (γ : ℝ) (x y : ℂ) (p : MoT.HalfPath × PField) : PField := p.2 + regular pWin fun u =>
  p.1 (-Real.log ‖u‖).toNNReal - γ * Real.log ‖u‖ - γ * Real.log ‖u - x‖ - γ * Real.log ‖u - y‖
/-- Constant part such that the perimeter is `l`. -/
def withPerim (γ l : ℝ) (h : PField) : PField := shift h (2 / γ * Real.log (l / (perim γ h).toReal))

/-- **Below 2, with the two typical points kept**: the strip with its two ends and an area mark, turned by a uniform angle, is the free field on the
disk with three insertions; the points have the density `|x-y|^{-γ²/2}`, the field is weighted by a power of its perimeter.
from: `MoT.diskAt γ 2` as a mixture over the constant (`S04.ordinaryDiskStrip`), Cameron-Martin for the area mark (`MoT.S24N8A.n8_rooted`,
`S33.Rooted`), Möbius covariance of the free field on the disk; E1_chart. -/
def E1_insert : Prop := ∀ γ, S04.Subcritical γ → ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → ∀ F : PField × ℂ × ℂ → ℝ≥0∞, Measurable F →
  ∫⁻ p, F (turnBy γ p.1 (discOf γ p.2), cis (-p.1), cis (-p.1) * farEnd p.2.2) ∂angleLaw.prod (markedDisk γ l) =
    ENNReal.ofReal (C * l ^ 2) * ∫⁻ p, (∫⁻ b, ENNReal.ofReal (‖cis p.1 - cis p.2‖ ^ (-(γ ^ 2 / 2)) *
        (perim γ (inserted γ (cis p.1) (cis p.2) b)).toReal ^ (2 / γ * (Q γ - 2 * γ))) *
      F (withPerim γ l (inserted γ (cis p.1) (cis p.2) b), cis p.1, cis p.2) ∂MoT.wiener.prod halfLat) ∂angleLaw.prod angleLaw

/-- **Below 2, the disk seen from the mark**: `D°_γ(l)`, turned by a uniform angle, has the density `C_γ l² (perimeter of G)^{(2/γ)(Q-γ)}` with respect to
(Brownian motion with drift `-(Q-γ)`) + (lateral field `G`).
from: E1_insert, Cameron-Martin for two points chosen by length on the circle (`MoT.S24N9A`, `S24N9B`: the same on the sphere). -/
def E1_below : Prop := ∀ γ, S04.Subcritical γ → ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l →
  AEMeasurable (polarBelow γ l) (MoT.wiener.prod halfLat) ∧
  spunLaw γ l = ENNReal.ofReal (C * l ^ 2) • ((MoT.wiener.prod halfLat).withDensity fun p =>
    ENNReal.ofReal ((perim γ p.2).toReal ^ (2 / γ * (Q γ - γ)))).map (polarBelow γ l)

/-- **At 2, the disk seen from the mark**: the height `M` of the maximum of the radial part has the measure `dM`, below the maximum there are two
Bessel processes, the lateral part is independent. The constant 2 comes from the area density at large areas, `l² dv/v` with `v ~ e^{2M}`.
from: E1_below, `γ → 2`: decomposition of a Brownian motion with small negative drift at its maximum (`MoT.S04L1`, `S01.U2_2_Coupling`), convergence of
`D_γ(l)` (`S04.U4_2_untilted_limit`, `L4_4_joint`); E1_marks (constant). -/
def E1_polar : Prop := ∀ l : ℝ, 0 < l → AEMeasurable (polarDisk l) polarLaw ∧
  spunLaw 2 l = ENNReal.ofReal (2 * l ^ 2) • polarLaw.map (polarDisk l)

/-! ## The sphere -/

/-- **The two-ended sphere**: area density `dv/v`, invariant under adding constants and under `z ↦ 1/z`.
from: `S01.L2_4` (finite area), definition; for the area: `v = e^{2m} v₀`. -/
def E1_twoEnded : Prop := AEMeasurable twoEndedAt heightLaw ∧ SFinite twoEnded ∧
  AEMeasurable (fun h : CField => (mass 2 h).toReal) twoEnded ∧ (∀ᵐ h ∂twoEnded, 0 < mass 2 h ∧ mass 2 h < ⊤) ∧
  twoEnded.map (fun h => (mass 2 h).toReal) = (volume.restrict (Ioi 0)).withDensity (fun v => ENNReal.ofReal v⁻¹) ∧
  (∀ c : ℝ, twoEnded.map (fun h => shift h c) = twoEnded) ∧ twoEnded.map (chg 2 deletedPlane inv) = twoEnded

/-- **Q19a: the disk tends to the sphere** when the perimeter tends to 0. Total variation on `0 < |z| < e^K`, charts centred at the circle of the
maximum, heights in a bounded set. By E1_polar the left side is `l⁻² D°(l)`.
from: definitions; `edgeValue → -∞`, so the maximum is far from the boundary, where `latD` tends to `MoT.latC` (Cameron-Martin or
absolutely continuous Gaussian fields, `S01.LocalAC`). -/
def E1_sphere : Prop := ∀ K m ε : ℝ, 0 < K → 0 < m → 0 < ε → ∃ l₀ > (0 : ℝ), ∀ l ∈ Ioo 0 l₀,
  AEMeasurable (centredDisk K l) polarLaw ∧ AEMeasurable (centredSphere K) heightLaw ∧
  ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) → (∀ x, m < |x.1| → F x = 0) →
    S41.Within (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw) (∫⁻ p, F (centredSphere K p) ∂heightLaw) ε

/-! ## The loops -/

/-- **Names of the loop laws**: `nest` and `whole` have the defining properties of S43 and are the laws which S08 uses. -/
def LoopNames : Prop := S43.IsNestedCLE4In (S43.disk 1) nestP ∧ S43.IsWholePlaneNestedCLE4 wholeP ∧
  nestP = ST3.nestedDiskLaw 1 zero_lt_one ∧ wholeP = ST3.cle4Law

/-- **Q19b: the loops near 0 in a large disk** are those of the whole plane up to a small error in total variation.
from: `S43.WholePlane` and its proof; LoopNames. -/
def E1_loops : Prop := ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ ν : ProbabilityMeasure LoopCollection,
  S43.IsNestedCLE4In (S43.disk R) ν → ∀ F : LoopCollection → ℝ≥0∞, Measurable F → (∀ Γ, F Γ ≤ 1) →
    S41.Within (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂(ν : Measure LoopCollection))
      (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂whole) ε

/-! ## Checks -/

theorem farEnd_spec {z : ℂ} (h1 : 1 + z ≠ 0) (h2 : 1 - star z ≠ 0) (h3 : 1 + star z ≠ 0) (h4 : 1 - star z * z ≠ 0) :
    rootMap z (farEnd z) = 1 := by
  have e : -(1 + z) / (1 + star z) * farEnd z = (1 - z) / (1 - star z) := by
    unfold farEnd; field_simp
  have e1 : z + (1 - z) / (1 - star z) = (1 - star z * z) / (1 - star z) := by field_simp; ring
  have e2 : 1 + star z * ((1 - z) / (1 - star z)) = (1 - star z * z) / (1 - star z) := by field_simp; ring
  have e3 : star z * (-(1 + z) / (1 + star z)) * farEnd z = star z * ((1 - z) / (1 - star z)) := by rw [mul_assoc, e]
  simp only [rootMap]
  rw [e, e3, e1, e2, div_self (div_ne_zero h4 h2)]
/-- The exponent of the perimeter in E1_insert is the one of E1_below minus 2 (two points chosen by length). -/
example (γ : ℝ) (h : γ ≠ 0) : 2 / γ * (Q γ - 2 * γ) = 2 / γ * (Q γ - γ) - 2 := by field_simp; ring
/-- At 2 the weight disappears. -/
example : 2 / (2 : ℝ) * (Q 2 - 2) = 0 := by unfold Q QuantumZipper.Qc; norm_num
/-- The area density times `v`. -/
example (l v : ℝ) (hv : 0 < v) : v * (l ^ (2 * (1 : ℝ)) / Real.Gamma 1 * v ^ (-1 - (1 : ℝ)) * Real.exp (-(l ^ 2) / v)) =
    l ^ 2 * v⁻¹ * Real.exp (-(l ^ 2) / v) := by
  have h : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
  have h' : l ^ (2 * (1 : ℝ)) = l ^ 2 := by rw [mul_one]; exact Real.rpow_two l
  rw [h, h', Real.Gamma_one]; field_simp

end CriticalFK.S49
