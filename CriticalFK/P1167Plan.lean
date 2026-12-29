import CriticalFK.P1167Main

/-! P1167: plan. The transfer of the joint-character defect is proved in `P1167Main` from two
independent statements on thin tests; they are the two gaps. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P1167

/-- Free field with zero boundary values on the half-plane: one Borel event on which every test
in the box `|re| ≤ N, 0 < im ≤ N w`, `w = sleeveWidth n`, reads at most
`sup |mixed χ| * w ^ 2 * y n`, `y → 0`. Idea: let `h_e` be the field smoothed at scale `e` and
`H_e p` its integral over the part of the box above and to the right of `p`. Integrating by parts
in both variables, `k χ = lim ∫ mixed χ * H_e`, so `|k χ| ≤ sup |mixed χ| * Y n` with
`Y n = liminf ∫_box |H_e|`. A function vanishing on the real line has integral at most
`C w ^ (3/2) ‖∇f‖` over a part of the box, so `H_e` has variance at most `C w ^ 3`; by Fatou
`E Y n ≤ C w ^ (5/2)`, hence `∑ Y n / w ^ 2 < ∞` almost surely; `G` is the event `Y n / w ^ 2 → 0`
for all `N`. -/
def Gap1 : Prop := ThinRegular

/-- Deterministic: a field on the half-plane with the thin bound of `Gap1` has, in every other
chart `f` of the same disk, the sleeve limit `c * ∫ ψ` for one rotation and one `ψ` with
`∫ ψ ≠ 0`. Idea: `m = coord f ∘ boundaryChart U z` is a Möbius map of the half-plane onto the
disc. Choose `θ` and a `ψ` with small support so that the arc is the image of a bounded real
segment. The pulled sleeve is `χ = sleeveDensity n ψ (cis (-θ) * m) * ‖m'‖ ^ 2`; since
`1 - ‖m‖` vanishes on the real line, its derivative along the line is `O(w)` in the box, so
`|mixed χ| ≤ C w ^ (-2)` and `im ≤ N w` on the support. The bound gives `k χ → 0`; the constant
contributes `c * mass = c * ∫ ψ`. -/
def Gap2 : Prop := ThinTrace

theorem Gap3_plan (h1 : CriticalFK.P1167.Gap1) (h2 : CriticalFK.P1167.Gap2) :
    CriticalFK.P1084.Gap3 := Gap3_of_thin h1 h2

#print axioms Gap3_plan

end CriticalFK.P1167
