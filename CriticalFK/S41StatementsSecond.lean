import CriticalFK.S41DefsLaws

/-! S41, statements 3: the second cut at κ = 4, packets Q7 (R), Q8 (Z), Q9 (C2) of H05 (section 2).

(R): `h` is a bead of weight 3 with opening `s = 0`, closing `e = ∞`, old side = left bank, trunk side = right bank (length `t`), and `y'`
at length `b₁` on the left bank. The line runs from `e` to `y'`. In the chart `viewFrom` (0 = e, ∞ = y', -1 = s) the left pieces are F
(old side `t + f`, `f` = arc from `s` to `p`) and the chain from `p` to `y'`; the right pieces form a chain from `e` to `y'`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## Q7 -/

/-- **Q7, three length-typical marks of the critical disk are exchangeable**: closing (`moveEnd`) or opening (`moveStart`) mark moved
to a mark chosen by length on the left bank; the old mark is then a mark chosen by length on the right bank.
from: Q3_disk, `S04.U4_1_marking` (γ < 2) and the limit `S04.L4_4_labels`; `Q3_reflect`. -/
def Q7_marks : Prop :=
  let N := (D2.prod volume).restrict {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1}
  AEMeasurable (fun p => moveEnd 2 .left p.2 p.1) N ∧ AEMeasurable (fun p => moveStart 2 .left p.2 p.1) N ∧
  ∀ F : Bead 2 × ℝ → ℝ≥0∞, Measurable F →
    let J := ∫⁻ h, (∫⁻ b in Ioo 0 (sideLens 2 h).2, F (Bead.of 2 h, b)) ∂D2
    ∫⁻ p, F (Bead.of 2 (moveEnd 2 .left p.2 p.1), (sideLens 2 p.1).2) ∂N = J ∧
    ∫⁻ p, F (Bead.of 2 (moveStart 2 .left p.2 p.1), p.2) ∂N = J

/-- **Q7, Palm formula**: a chain with one chosen bead is chain ⊗ bead ⊗ chain, constant 1 (`∫ du ∫_0^u du₁ = ∫∫ du₁ du₂`). A mark by length
on the chosen bead, or a weight, goes into `F`.
from: `MoT.SrfPoisson` (Mecke's formula). -/
def Q7_palm : Prop := ∀ F : Chain (Bead 2) × HField × Chain (Bead 2) → ℝ≥0∞, Measurable F →
  ∫⁻ r, ∑' n, (r n).elim 0 (fun p => F (plainBeads 2 (beforeBead r n), p.2, plainBeads 2 (afterBead r n))) ∂D1 =
    ∫⁻ r, ∫⁻ h, ∫⁻ r', F (plainBeads 2 r, h, plainBeads 2 r') ∂D1 ∂D3 ∂D1

/-- `z ↦ z/(1-z)` on the sphere: `ℍ → ℍ`, `0 ↦ 0`, `∞ ↦ -1`. -/
def toMinusOne : SphereMap := exchange ∘ translate 1 ∘ exchange
/-- `z ↦ -v (1 + 1/z)` on the sphere: `0 ↦ ∞`, `∞ ↦ -v`, `-1 ↦ 0`. -/
def viewSphere (v : ℝ) : SphereMap := translate (-(v : ℂ)) ∘ atInfinity (fun z => (v : ℂ) * z) ∘ exchange

/-- **Q7, change of the target**: trunks `X` from 0 to ∞ and `X'` from 0 to -1 of the same ψ. They agree until `X` closes the left piece `p`
whose outer bank contains -1; in the chart of `p` the rest of `X'` is a line `Z` with the law `viewLaw`, independent of `X`.
from: P25 (`unique`, `monotone`), CONT 48, Q5_line (in `p`: heights 0 outside, -λ on the trunk side), Markov property of ψ. -/
def Q7_target : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X X' Z : Ω → Curve), IsProbabilityMeasure P ∧
    HasLawOn P (fun ω => (X ω, Z ω)) ((trunkLaw 2).prod viewLaw) ∧
    HasLawOn P X' ((trunkLaw 2).map fun c => c.map toMinusOne) ∧
    ∀ᵐ ω ∂P, ∃ (p : Piece) (v t t' : ℝ), IsPiece half (walls (sideOf .left) fun _ => X ω) p ∧ 0 < v ∧
      p.F (realPt (-v)) = realPt (-1) ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t' ∈ Ioo (0 : ℝ) 1 ∧ (X ω).run t = p.F pole ∧
      (X ω).part 0 t = (X' ω).part 0 t' ∧ (X' ω).part t' 1 = (Z ω).map (p.F ∘ viewSphere v)

/-- The left hand side of (R): bead, `y'` by length on the old side, independent line. -/
def viewInput : Measure ((HField × ℝ) × Curve) :=
  ((D3.prod volume).restrict {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1}).prod viewLaw
/-- The surface with the line, in the chart `viewFrom`. -/
def viewCut (q : (HField × ℝ) × Curve) : Cut := (viewFrom 2 q.1.2 q.1.1, q.2)

/-- **Q7, (R)**, with the refined lists and ONE constant `c` (independent of the trunk length `t`): the mark `b₁` integrated over the old side,
`D_3(b₁+b₂,t) ⊗ line(e → y') = c ∫∫ df dm dT D_3(f,t+m) ⊗ D_1(b₁-f,T) ⊗ D_1(m+T,b₂)`; `t` is observed on both sides.
On the right `h` is F read from `s`, its right bank is `t` followed by the line; then the opening is moved to `e`. Degree -5/2 on both sides.
from: C1, Q7_marks, Q7_palm, Q7_target, U4 is not needed; the constant: `μ_y(outside) ⊗ LHS = μ_{y'}(outside) ⊗ RHS` gives `LHS = q(t) RHS`,
and `q` is constant by scaling (Q3_density, Q3_chain). -/
def Q7_R : Prop := AEMeasurable (fun q => Cut.sides 2 (viewCut q)) viewInput ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
  ∀ F : ℝ × Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞, Measurable F →
    ∫⁻ q, F ((sideLens 2 q.1.1).2, Cut.sides 2 (viewCut q)) ∂viewInput =
      c * ∫⁻ T in Ioi 0, ∫⁻ h, (∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r',
        F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
          ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3

/-- **Q7, equal lengths** on both sides of the line in (R).
from: Q6_match for the trunks to `y` and to `y'`, Q7_target; Q3_compare. -/
def Q7_match : Prop := ∀ᵐ q ∂viewInput, GoodCut 2 (viewCut q)

/-! ## Q8 -/

/-- **Q8, bound**: `f^{1/2} |D_3(f, [α,β])|` is bounded for small `f`. from: Q3_exponent, Q3_chain, C1_masses, or Q3_lengths directly. -/
def Q8_bound : Prop := ∀ α β : ℝ, 0 < α → α < β → ∃ C : ℝ, ∀ f ∈ Ioc (0 : ℝ) 1,
  ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f {h | (sideLens 2 h).2 ∈ Icc α β} ≤ ENNReal.ofReal C

/-- **Q8, (Z)**: a bead of weight 3 with a short old side `f` tends to the critical disk, `f^{1/2} D_3(f,·) → C₀ D_2`, when `f` is averaged at a scale
`l → 0`; the opening is moved by a typical length `t` along the long bank. `φ(f/l)` and the surface are asymptotically independent, and the
total masses converge. The integral over `f` is `l^{-1} df`, so the limit in `f/l` is Lebesgue measure (scaling: `|D_3(f,L)| ~ C₀ f^{-1/2} L^{-2}`).
from: Q6_law, Q8_bound; LAST passage decomposition `MoT.S09B1.lastPassage`, `MoT.S04L2.last_passage` (drift 0 allowed), mixing of the
lateral field; the weight `w_l(f) = ∫_f^∞ n_1(l,T) dT` is continuous and positive at scale `l`. -/
def Q8_Z : Prop := ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (φ : Window1) (χ : ℝ × ℝ → ℝ) (G : S04.DiskState → ℝ),
  Continuous χ → HasCompactSupport χ → tsupport χ ⊆ quadrant → Continuous G → (∃ C, ∀ x, |G x| ≤ C) →
  Tendsto (fun l : ℝ => ∫ f in Ioi (0 : ℝ), φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹ *
      ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f)
    (𝓝[>] 0) (𝓝 (C₀ * (∫ x, φ.fn x) * ∫ h, χ (sideLens 2 h) * G (state 2 h) ∂D2))

/-! ## Q9 -/

/-- **Q9, convergence of the line** when `y'` comes close to `s`: in the chart of (R), at the scale of the bead, `s` is at `-x`, `x → ∞`, and
the force on the left disappears.
from: `IGBlueprint` traces for legal words; continuity in the force points; P62, P88. -/
def Q9_curve : Prop := ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → Tendsto x atTop atTop →
  PieceConvergence (fun n => chordal 4 ⟨[(-x n, -1)], [(0, -1)]⟩) (lineTouching .right)

/-- (C2) for the version `back`, `t`: the line touches the bank `t`, where it cuts off a chain; on the other side one critical disk. -/
def SecondCut (back : Bool) (t : Side) : Prop := CutIdentity D3 (lineLaw back t) (lineLeft t) (lineRight t)

/-- **Q9, first version**: `D_3 ⊗ SLE_4(0;-1) = c ∫ dm D_2(·,m) ⊗ D_1(m,·)`.
from: Q7_R averaged over `b₁ ∈ (l,2l)`, `l → 0`; Q8_Z, Q8_bound, Q9_curve, Q3_reflect, Q3_chain_limit, Q3_laplace_unique,
`∫ df f^{-1/2} (b₁-f)^{-1/2} = π`. -/
def Q9_first : Prop := SecondCut false .right

/-- **Q9, the mirror image**: the line which touches the left bank. The versions sampled from ∞ are the same laws
(`lineLaw_eq` in `S41Lines.lean`, proved: reversibility at κ = 4).
from: Q3_reflect, Q3_reflect_chain (`mirrorField`), `IGBlueprint.Lib.N3_2.adj_mirror`; `Cut.sides` of a mirror image. -/
def Q9_reflect : Prop := SecondCut false .right → SecondCut false .left

/-- **Q9, equal lengths** along the line, and all pieces.
from: Q9_first, Q9_reflect, Q5_geometry (equal totals also for `h + φ`, as for Q6_match); or Q7_match (local absolute continuity of
`viewLaw` against `lineTouching .right`, scaling). -/
def Q9_match : Prop := ∀ t, ∀ᵐ p ∂D3.prod (lineTouching t), GoodCut 2 p

/-- **(C2)**, four versions. -/
def C2 : Prop := ∀ back t, SecondCut back t ∧ ∀ᵐ p ∂D3.prod (lineLaw back t), GoodCut 2 p

/-- **(C2) for the masses**: `n_3(a,t) = c ∫ (a+m)^{-2} n_1(m,t) dm`. With C1_masses this is the input of (E*), K05.
from: C2, Q3_disk, Q3_chain, Cut_totals. -/
def C2_masses : Prop := ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ᵐ p ∂volume.restrict quadrant,
  n3 p.1 p.2 = c * ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2

/-! ## Checks -/

example : lineLeft .right = diskBy 2 2 .right := rfl
example : SecondCut false .right = CutIdentity D3 (adjLaw 4 0 (-1)) (diskBy 2 2 .right) (chainBy 2 1 .left) := rfl
/-- The chart `viewFrom` puts `s = 0` at -1. -/
example (y : ℂ) : y * (1 + (-1 : ℂ)⁻¹) = 0 := by norm_num
/-- Degrees of (R): `-5/2 = 3 - 5/2 - 3/2 - 3/2`; of (C1): `-2 = 1 - 3/2 - 3/2`; of (C2): `-5/2 = 1 - 2 - 3/2`. -/
example : (-5 / 2 : ℚ) = 3 - 5 / 2 - 3 / 2 - 3 / 2 ∧ (-2 : ℚ) = 1 - 3 / 2 - 3 / 2 ∧ (-5 / 2 : ℚ) = 1 - 2 - 3 / 2 := by norm_num

end CriticalFK.S41
