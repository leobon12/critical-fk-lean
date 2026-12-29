import CriticalFK.P1868Defs
import CriticalFK.P1241Node

/-! P1895: the signed field on a window from the directions of the loops. Repaired text of `P1759.SignedLocal`,
and the signed count of the loops of diameter at least ε (`cut`): the height at a point is the limit of the signed number of large loops around it.
The side of a loop which does not contain the pole is counted, with +2 gaps if the pole is on the left. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166

/-- **Repaired text of `P1759.SignedLocal`**: the window U is connected. -/
def SignedLocal (μ : Measure P1759.Frame) : Prop :=
  ∀ U : Window, I01.LeavesRoom U → IsPreconnected (U : Set ℂ) → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P)
    [IsMarkovKernel κ], P1759.OnCopies μ U κ (fun ω => ∀ s t, P1759.SameDirections U (ω s) (ω t)) →
      P1759.OnCopies μ U κ fun ω => ∀ O : Window, P598.Inside O U →
        P1759.Classes (fun u u' => S10.localField O u.2.1 = S10.localField O u'.2.1) ω

/-- **Repaired text of `P1868.Gap3`.** -/
def Gap3' : Prop := P1868.ForLaws fun Λ => SignedLocal (Λ.map K13.frameOf)

/-- The constant loop at the pole. -/
def poleLoop : ST3.Loop := ST3.loopOf (ContinuousMap.const _ pole)

/-- Mass of a test on the side of W which does not contain the pole. -/
def inMass (χ : ℂ → ℝ) (L : ST3.Loop) : ℝ := awayMass χ L poleLoop

def leftSign (W : S10.Wall) : ℝ := if pole ∈ W.left then 1 else -1

/-- Contribution of a wall to the height, paired with a test. -/
def term (χ : ℂ → ℝ) (W : S10.Wall) : ℝ := 2 * heightGap * leftSign W * inMass χ W.loop

/-- Signed count of the walls with diameter at least ε, paired with a test. -/
def cut (χ : ℂ → ℝ) (ε : ℝ) (S : WallSystem) : ℝ :=
  ∑' n, if (S n).isSome ∧ ε ≤ (selectedWall S n).loop.diameter then term χ (selectedWall S n) else 0

theorem trace_poleLoop : poleLoop.trace = {pole} := by
  have h : poleLoop.trace = range (ContinuousMap.const (AddCircle (1:ℝ)) pole) := by
    exact ST3.trace_loopOf _
  rw [h]; ext x; simp [eq_comm]

/-- The region cut off from the pole is the side without the pole. -/
theorem away_eq {T : ST3.Loop} {A B : Region} (h : P209.TwoSides T.trace A B) (hB : pole ∈ B) :
    awayRegion T poleLoop = A := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ A ∪ B := h.union ▸ h1
    refine h3.resolve_right fun h4 => ?_
    rw [h.symm.compA h4, trace_poleLoop] at h2
    exact h2.le_bot ⟨hB, rfl⟩
  · intro hz
    refine ⟨(h.union.subset (Or.inl hz) : z ∈ T.traceᶜ), ?_⟩
    rw [h.compA hz, trace_poleLoop, disjoint_singleton_right]
    exact fun h5 => h.disj.le_bot ⟨h5, hB⟩

theorem ne_poleLoop {T : ST3.Loop} (h : pole ∉ T.trace) : T ≠ poleLoop := fun e => h (by rw [e, trace_poleLoop]; rfl)

theorem inMass_eq (χ : ℂ → ℝ) {T : ST3.Loop} {A B : Region} (h : P209.TwoSides T.trace A B) (hB : pole ∈ B) :
    inMass χ T = ∫ z in pt ⁻¹' A, χ z := by
  have hp : pole ∉ T.trace := fun h1 => (h.union.subset (Or.inr hB)) h1
  rw [inMass, awayMass, ite_eq_right (ne_poleLoop hp), away_eq h hB]

theorem abs_inMass_le (χ : PlaneTest) (L : ST3.Loop) : |inMass χ L| ≤ ∫ z, |χ z| := by
  have hi : Integrable (χ : ℂ → ℝ) := P1241.test_integrable χ
  unfold inMass awayMass
  split_ifs
  · simpa using integral_nonneg fun z => abs_nonneg (χ z)
  · refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_le_integral hi.abs (ae_of_all _ fun z => abs_nonneg _)

theorem measurable_inMass (χ : PlaneTest) : Measurable fun L : ST3.Loop => inMass χ L :=
  (measurable_awayMass χ).comp (measurable_id.prodMk measurable_const)

theorem abs_leftSign (W : S10.Wall) : |leftSign W| = 1 := by unfold leftSign; split_ifs <;> simp

theorem abs_term_le (χ : PlaneTest) (W : S10.Wall) : |term χ W| ≤ 2 * heightGap * ∫ z, |χ z| := by
  have hg := heightGap_pos
  rw [term, abs_mul, abs_mul, abs_leftSign, mul_one, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_inMass_le χ _) (by positivity)

theorem protoWindow_connected : IsPreconnected (P1602.protoWindow : Set ℂ) := by
  have h := (IGBlueprint.Lib.N79_2.isPreconnected_annulus (a := 1/2) (b := 3) (by norm_num) (by norm_num)).image (fun z : ℂ => z + 10) (by fun_prop)
  convert h using 1
  ext z
  constructor
  · intro hz; exact ⟨z - 10, hz, by ring⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw.1, by simpa using hw.2⟩

end CriticalFK.P1895
