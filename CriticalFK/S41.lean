import CriticalFK.S41StatementsBeads
import CriticalFK.S41StatementsFirst
import CriticalFK.S41StatementsSecond
import CriticalFK.S41StatementsWeld
import CriticalFK.S41Lines

/-! S41, glue: (C1), (C2) from the packets, and the forms in which parts C, D, E, F use them. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-- **(C1)** from Q6. -/
theorem C1_of (h : Q6_law) (m : Q6_match) : C1 := ⟨h, m⟩

/-- **(C2)**, four versions, from Q9. -/
theorem C2_of (h : Q9_first) (r : Q9_reflect) (m : Q9_match) : C2 := fun back t =>
  ⟨secondCut_back back t (by cases t; exacts [r h, h]), by rw [lineLaw_eq]; exact m t⟩

/-- The family of the pieces on the left and on the right for each kind of cut. -/
def CutKind.left : CutKind → ℝ → Measure (RawChain HField)
  | .trunk => chainBy 2 1 .right
  | .line _ t => lineLeft t
def CutKind.right : CutKind → ℝ → Measure (RawChain HField)
  | .trunk => chainBy 2 1 .left
  | .line _ t => lineRight t

/-- (C1) and (C2) in one line. -/
theorem cut_identity (h1 : C1) (h2 : C2) (k : CutKind) : CutIdentity k.surface k.curve k.left k.right := by
  cases k with
  | trunk => exact h1.1
  | line back t => exact (h2 back t).1

theorem cut_good (h1 : C1) (h2 : C2) (k : CutKind) : ∀ᵐ p ∂k.law, GoodCut 2 p := by
  cases k with
  | trunk => exact h1.2
  | line back t => exact (h2 back t).2

/-- **Surface and pieces together**: with U4 the test may also see the whole surface with its curve, as a Borel function `f` of the
pieces. This is the form for D, E, F ("the glued surface is a function of the pieces"). -/
theorem cut_with_surface (h1 : C1) (h2 : C2) (h4 : U4_one) (k : CutKind) :
    ∃ f : Chain (Bead 2) × Chain (Bead 2) → DBead 2 1, Measurable f ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      ∀ F : DBead 2 1 × (Chain (Bead 2) × Chain (Bead 2)) → ℝ≥0∞, Measurable F →
        ∫⁻ p, F (Cut.surface 2 p, Cut.sides 2 p) ∂k.law =
          c * weldInt k.left k.right fun r r' => F (f (plainBeads 2 r, plainBeads 2 r'), plainBeads 2 r, plainBeads 2 r') := by
  obtain ⟨f, hf, h⟩ := h4 k
  obtain ⟨-, c, c0, c1, hc⟩ := cut_identity h1 h2 k
  have hm : Measurable (Cut.surface 2) :=
    (DBead.measurable_mk 2 1).comp (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd))
  refine ⟨f, hf, c, c0, c1, fun F hF => ?_⟩
  rw [← hc (fun q => F (f q, q)) (hF.comp (hf.prodMk measurable_id))]
  refine lintegral_congr_ae ?_
  filter_upwards [h k.law id hm.aemeasurable Measure.AbsolutelyContinuous.rfl] with p hp
  have hp' : f (Cut.sides 2 p) = Cut.surface 2 p := hp
  show F (Cut.surface 2 p, Cut.sides 2 p) = F (f (Cut.sides 2 p), Cut.sides 2 p)
  rw [hp']

end CriticalFK.S41
