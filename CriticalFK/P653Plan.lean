import CriticalFK.P653PlanDefs
import CriticalFK.P149CornerLaw

/-! P653: eight independent missing lemmas and the complete assembly of FanPowers. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P653
open S07 S48

/-- Occupation cost away from the endpoints. Use `uniform_calm_half` in
P653SmallBall and `P156.integrated_mean` to prove `tau p θ ≥ k * min θ (1-θ)`.
Average over an interval not in either endpoint class; `one_cell` and `tau_pos`
in P653OneCell give the finite positive whole-window cost. -/
def Gap1 : Prop := S07.L5_1 → ∀ p : ℝ, 1 < p → p < 2 → 0 < contractionDrift p →
  ∃ η : ℝ≥0∞, 0 < η ∧ η < ⊤ ∧ InteriorCost p η

/-- Fresh mass at an endpoint. For targets in the upper half of a left-end
window, compensate right jumps landing in `[θ,2θ]`, while the pre-jump sides
are near `(θ,1-θ)` for time `t₀ θ`. Use P653SmallBall, `P156.comp_test`
(P156Comp), and `pass_right_fresh_of_upper_half` (P653Rim); reflect for the
right endpoint. Smooth compactly supported tests avoid discontinuous tests
in `comp_test`. This bounds expected mass, not a first-jump probability. -/
def Gap2 : Prop := S07.L5_1 → ∀ p : ℝ, 1 < p → p < 2 →
  ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ρ < ⊤ ∧ EscapeBound p ρ

/-- Exact disk independence along one ray. Strengthen the induction in
`P908Joint.disk_joint` from null sets to integrals, retaining all marks in the
past. Use `P908.path_shift_law`, `P660.ray_law`, TargetFree and IsRedraw;
`P651.turn_law` handles a fresh source. The existing `P660.node_law` and
`unread_null` discard exceptional target fibres without needing Gap4.
This is only a one-address law, with no power sums. -/
def Gap3 : Prop := DiskLaw

/-- Exact law of the first eligible target. Upgrade `P660.unread_null` to
integration over unread marks on each finite script (`P660Draw`, `P660Rays`).
The child window is nested in the old window and excludes the old target
(`P660Track`); sum the geometric first-success series for the remaining iid
uniform entries. Use `P908.rimM`, `idxM` for measurable versions. Include
positive rate and valid own-coordinates from the ray state. -/
def Gap4 : Prop := TargetLaw

/-- From disk and target laws to the path kernel. Apply the singleton-node
clause `P660.ray_law` to measurable tests of the strict ancestral paths.
Integrate the redraw kernel over the independent unit disk using DiskLaw,
TargetFree and `IsRedraw`; identify the resulting target-conditioned path law
with `cornerLaw` via L5_1 and `P156.uniform_lint`. TargetLaw avoids exceptional
target fibres. Use standard Borel readouts only, not Ω or Z. -/
def Gap5 : Prop := S07.L5_1 → DiskLaw → TargetLaw → PathLaw

/-- Transfer the one-cell inequalities to generation expectations. Use
PathLaw with the ancestor mass as test, `one_cell`, InteriorCost and
EscapeBound. Read ranks and rims through `P908Read`/`P908Rim`, use P662 and
`P660.bySize_onto` to sum each actual jump exactly once. Split by window class;
escaping negative children have a whole rim by P653Rim. `P485Power.gen_Ph`
provides the list/tsum bookkeeping template. No summation over generations
is required here. -/
def Gap6 : Prop := S07.L5_1 → PathLaw →
  ∀ p : ℝ, 1 < p → p < 2 → 0 < contractionDrift p →
  ∀ η ρ : ℝ≥0∞, 0 < η → η < ⊤ → 0 < ρ → ρ < ⊤ →
    InteriorCost p η → EscapeBound p ρ →
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a : List ℕ,
    ∃ t f e i : ℕ → ℝ≥0∞,
      Budget (ENNReal.ofReal (contractionDrift p)) η ρ (windowCost p (0, 1))
        (generationMass p Φ a) t f e i

/-- Pure nonnegative-series accounting. Telescope the first Budget inequality
over `Finset.range N` to bound `c * ∑' d, t d` by one. Then use the last
inequality to sum fresh mass, the penultimate one to sum endpoint mass,
and the third one for the other mass. All four coefficients are positive
and finite, so divide in ENNReal; sum `m = e + i`. Mathlib's ENNReal tsum
and finite-sum monotonicity suffice. -/
def Gap7 : Prop := ∀ c η ρ τ : ℝ≥0∞,
  0 < c → c < ⊤ → 0 < η → η < ⊤ → 0 < ρ → ρ < ⊤ → 0 < τ → τ < ⊤ →
  ∀ m t f e i : ℕ → ℝ≥0∞, Budget c η ρ τ m t f e i → (∑' d, m d) ≠ ⊤

/-- Restore a disk weight at one address. `mass p Φ a b` reads only the
strict ancestral paths at `a ++ b`; represent it measurably using rankM
(`P908Rim`) and the finite product defining sizeFrom. Use DiskLaw and the
product-integral formula. `P908.paths_ae` identifies these versions with the
original rank choices, so only AEMeasurable is asserted. Includes b = [].
This contains no finiteness or sum over descendants. -/
def Gap8 : Prop := DiskLaw → ∀ p : ℝ,
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a b : List ℕ,
    ∀ g : LoopDisk → ℝ≥0∞, Measurable g →
      AEMeasurable (weightedMass p Φ a b g) Φ.law ∧
      (∫⁻ z, weightedMass p Φ a b g z ∂Φ.law) =
        (∫⁻ z, mass p Φ a b z ∂Φ.law) * ∫⁻ y, g y ∂unitLaw

/-- The exact public statement from the eight closed gaps. All named step
inputs are supplied by existing proofs; the only hypotheses are the gaps. -/
theorem FanPowers_plan (h1 : CriticalFK.P653.Gap1) (h2 : CriticalFK.P653.Gap2)
    (h3 : CriticalFK.P653.Gap3) (h4 : CriticalFK.P653.Gap4)
    (h5 : CriticalFK.P653.Gap5) (h6 : CriticalFK.P653.Gap6)
    (h7 : CriticalFK.P653.Gap7) (h8 : CriticalFK.P653.Gap8) : CriticalFK.S48.FanPowers := by
  have hL := P149.L5_1_of
  obtain ⟨p, hp₁, hp₂, hc⟩ := exists_power
  obtain ⟨η, hη, hηt, hηw⟩ := h1 hL p hp₁ hp₂ hc
  obtain ⟨ρ, hρ, hρt, hρw⟩ := h2 hL p hp₁ hp₂
  have hpath := h5 hL h3 h4
  refine ⟨p, hp₁, hp₂, ?_⟩
  intro Ω Z _ _ T Φ hΦ g mg hg
  rw [ae_all_iff]
  intro a
  obtain ⟨t, f, e, i, hb⟩ := h6 hL hpath p hp₁ hp₂ hc η ρ hη hηt hρ hρt hηw hρw Ω Z T Φ hΦ a
  have hm := h7 _ _ _ _ (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_lt_top
    hη hηt hρ hρt hηw.1 hηw.2.1 _ t f e i hb
  have hsum : (∑' b : List ℕ, ∫⁻ z, mass p Φ a b z ∂Φ.law) ≠ ⊤ := by
    rw [← (Equiv.sigmaFiberEquiv (List.length : List ℕ → ℕ)).tsum_eq, ENNReal.tsum_sigma']
    exact hm
  have hw (b : List ℕ) := h8 h3 p Ω Z T Φ hΦ a b g mg
  have hint : (∫⁻ z, ∑' b : List ℕ, weightedMass p Φ a b g z ∂Φ.law) ≠ ⊤ := by
    rw [lintegral_tsum fun b => (hw b).1]
    simp_rw [(hw _).2]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hsum hg
  have hae := ae_lt_top' (AEMeasurable.tsum fun b => (hw b).1) hint
  filter_upwards [hae] with z hz
  convert hz.ne using 1
  congr 1
  funext b
  simp only [weightedMass, mass]
  split_ifs <;> simp

end CriticalFK.P653
#print axioms CriticalFK.P653.FanPowers_plan
