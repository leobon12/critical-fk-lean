import CriticalFK.P604Asm

/-! P604, plan for `S49.E1_polar`; definitions in `P604Defs.lean`, assembly in `P604Asm.lean`. Below 2 the disk of `E1_below` is written over the
SAME sample space as the disk at 2 (`below`), by the decomposition of the Brownian motion at its maximum `M` (`Gap1`). Then `γ → 2`. The convergence
of the AREA of `below` is never needed: on `M ≤ m` the area is tight, for `M > m` it is large (`Tails`); the constant 2 comes from the area law at 2
for large areas (`Gap8`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P604
open S49

/-! ## The pieces -/

/-- Brownian motion `b` at the maximum `M` of `b t - a t`, `a > 0`: `M` has the density `2a e^{-2aM}`; seen from the maximum the deficit is, on both
sides, the motion `condPos 1 a`, on the side of time 0 until its last visit to `M`. Use `MoT.S04L2.last_passage` (last visit of `condPosLaw 1 a`
to `b = M`: the path read backwards is `M + B - a u` stopped at its first zero; replace `B` by `-B`), `MoT.S04L2.map_glueP_pos`
(`S04L2C.lean:84`), or directly L14 of `QuantumZipper/Proofs/Probability/Williams/W0.lean` (`glued`) with `MoT.S04B1.exists_goodBM`
(`S04B1J.lean:28`) and `MoT.Pf.S24_N7` (`S24_N7d.lean`, splitting at the maximum); `MoT.S04L1.map_condPos` passes from three Brownian motions
to `condPosLaw`. Mostly a translation of finished theorems. -/
def Gap1 : Prop := ∀ a : ℝ, 0 < a →
  AEMeasurable (maxPath a) (twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
  MoT.wiener = ((twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun q =>
    ENNReal.ofReal (2 * a * Real.exp (-(2 * a * q.2)))).map (maxPath a)

/-- The perimeter of the lateral field. Positivity, no atoms and convergence as `γ → 2`: `S04.U4_2_local_chaos` in the flat charts of the circle
(`slab`; the point -1 is seen by a rotated chart and has no mass, `P603.good2_free`), the factor `boundaryScale` by `S04.U4_2_unit_limit`.
Uniform moment: `P604.base_edge` (interval on the line), carried to the disk by `P604.transfer` with `κ = γ/2` (chart `P603.fi`, field
`P603.freeP`), then from `freeP = radial + lateral` to `halfLat`; finitely many rotations cover the circle; for the local law
`P604.latG_law`. -/
def Gap2 : Prop := S04.U4_2_local_chaos → S04.U4_2_unit_limit → Perimeter

/-- Uniform moment of the area of a unit band. For `k ≥ 1` write the field as `latG` (`P604.latG_law`): whole-plane lateral field plus harmonic
series, which is bounded on the band by a variable with all exponential moments (`P604.harm_le`, `absSum_exp`); the band of the lateral field has the
moment `S01.L2_4`, equal for all `k`. For `k = 0` (up to the circle): half-disks at the line, `P604.low_int_le` with the moment of
`S04.U4_2_whitney` (`P97.U4_2_whitney_of`), carried to the disk by `P604.transfer` with `κ = γ`, finitely many rotations; the rest of the band
is as for `k ≥ 1`. -/
def Gap3 : Prop := S01.L2_4 → AreaUp

/-- Uniform negative moment of the area of a unit band, at distance at least 1 from the circle. First the area of the middle of one disk under the
field with zero boundary values: copy `P93.two_copies` (`P93Copies.lean:203`) with `MoT.S03A9A.low_area` for `edge_copy`, then
`P93.neg_of_copies` (`P93BaseNeg.lean:15`); the small probability `P(area < δ) ≤ ε` uniformly near 2 is `P93.lower_tail` with the convergence
of `S01.E2_1` (`P94.E2_1_proved`) and the full support in `S01.GoodChaos`. Then the whole-plane lateral field on a disk inside the band `[1,2]`,
as `P619.whole_neg` (`P619AreaLow.lean:101`), stationarity in `log|u|` (`S01.U2_1_Lateral`), and the harmonic part as in `Gap3`. -/
def Gap4 : Prop := AreaLow

/-- Tails of the area of `below`. By the exact shift rule (`P603`, `MoT.S03A2M.area_add`) the area is
`(l/perim)^2 e^{γM} ∫ exp(-γ dfc(log|u| + T)) d(area of charged G)`. Above: sum over the bands `k`, `(x+y)^q ≤ x^q + y^q`; the deficits are
independent of `G`, and the shifted unit intervals lie in two integer intervals, so `S01.E2_4` gives a convergent series `Σ j^{-3/2}` which does not
depend on `M` or `T`; the perimeter is not small (`Perimeter`). Below: keep only the band `[T+1, T+2]`, where the deficit is at most
`2 + 2a +` the supremum of three Brownian motions on `[0,2]`; Markov's inequality and Hölder with a small power. The weight: its exponent tends
to 0, and `x^p ≤ 1 + x^q`. -/
def Gap5 : Prop := Perimeter → AreaUp → AreaLow → S01.E2_4 → Tails

/-- The field `below` converges in probability for almost every height `M`. The perimeter by `Perimeter`; the deficits by
`|dfc a w t - dfc 0 w t| ≤ a |t|` (`S01.U2_2_Coupling`); the last times: `S01.E2_4` bounds the probability that some deficit with drift `a ≤ 1`
comes below `M+1` after the time `K`, uniformly in `a`, and `M ↦ endT 0 w M` is monotone, so for each `w` it is continuous at all but countably
many `M` (Fubini). Measurability: `S01.U2_2_Coupling`, last visits of continuous paths. -/
def Gap6 : Prop := Perimeter → S01.U2_2_Coupling → S01.E2_4 → FieldLimit

/-- The left side as `γ → 2`, and the area at 2 after the turn. Work on the common coupling: `diskLaw γ l` is the law of `diskState γ (diskField γ l ω)`
under `stripNoiseLaw` with a tilt which tends to 1 in `L¹` (`S04.U4_2_vanishing_tilt`); the field is one fixed distribution plus an explicit
radial function which converges, both measures converge in probability (`S04.U4_2_untilted_limit`). The function is
`∫ μ(dz) g(μ(ℂ)) ∫ dθ f(values of the field in the chart (z,θ))` with total area `μ(ℂ)` in the support of `g` (`S49.E1_chart` for the area); the inner
integral is continuous in `z` in the open disk, bounded, and the circle has no area. The area does not change under `turnBy` almost surely
(rotation, covariance as in `P601Critical.lean`), so `AreaLaw` is a part of `S49.E1_marks`. -/
def Gap7 : Prop := S04.U4_2_untilted_limit → S04.U4_2_vanishing_tilt → S04.U4_2_unit_limit → S49.E1_chart → S49.E1_marks →
  ∀ l : ℝ, 0 < l → CylLimit (fun γ => spunLaw γ l) ∧ AreaLaw l (spunLaw 2 l)

/-- The conclusion, measure theory only. Let `F = f(field) g(area)`. (i) `κ` is bounded near 2 (take `f = 1`, `M ≤ 1`, `Tails`), so pass to a
sequence with `κ → K`. (ii) On `M ≤ m`: `f` converges (`FieldLimit`), `g(area)` is 1 up to a small mass (`Tails`), hence
`Λ₂[f g] + small ≥ K P[f; M ≤ m]`, and `Λ₂[f g] ≤ K P[f; M ≤ m] + r(m)` where `r(m) → 0` by the power bound for `M > m`. Both sides are finite
measures in `f`, so this holds for all Borel `f` with values in `[0,1]`; `m → ∞` and `g ↑ 1` give `Λ₂ = K P`. (iii) `f = 1`, `g` near the indicator of
`[1, V]`: the right side is `K (log V)/2 + O(1)` up to a factor `1 - ε`, by both bounds of `Tails`; the left side is `l² log V + O(1)` by
`AreaLaw`; so `K = 2 l²`. -/
def Gap8 : Prop := Tails → FieldLimit → ∀ (l : ℝ) (κ : ℝ → ℝ) (Λ : ℝ → Measure PField), 0 < l →
  (∀ γ, S04.Subcritical γ → 0 < κ γ ∧ Λ γ = ENNReal.ofReal (κ γ) • belowLaw γ l) → CylLimit Λ → AreaLaw l (Λ 2) →
  Λ 2 = ENNReal.ofReal (2 * l ^ 2) • polarLaw.map (below 2 l)

/-! ## The assembly -/

theorem E1_polar_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hB : S49.E1_below) (hC : S49.E1_chart) (hM : S49.E1_marks) (hU : S01.U2_2_Coupling) (hL : S01.L2_4) (hE : S01.E2_4)
    (hc : S04.U4_2_local_chaos) (hu : S04.U4_2_unit_limit) (hl : S04.U4_2_untilted_limit) (hv : S04.U4_2_vanishing_tilt) :
    S49.E1_polar := by
  have hP := h2 hc hu
  have hT := h5 hP (h3 hL) h4 hE
  have hF := h6 hP hU hE
  choose C hC0 hCl using hB
  intro l hl0
  obtain ⟨hm, hlim⟩ := hF l hl0
  obtain ⟨g1, g2⟩ := h7 hl hv hu hC hM l hl0
  rw [← below_two]
  refine ⟨hm 2 (Or.inr rfl), h8 hT hF l (fun γ => if h : S04.Subcritical γ then C γ h * l ^ 2 * (2 * dr γ) else 1) _ hl0 (fun γ hγ => ?_) g1 g2⟩
  have ha := dr_pos hγ
  have hCp := hC0 γ hγ
  simp only [dite_eq_left hγ]
  exact ⟨by positivity, spun_below hU hγ hCp (hP.1 γ (Or.inl hγ)).1 (hm γ (Or.inl hγ)) (hCl γ hγ l hl0).1 (hCl γ hγ l hl0).2
    (h1 (dr γ) ha)⟩

end CriticalFK.P604
