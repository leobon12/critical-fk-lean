import CriticalFK.P2052Join
import CriticalFK.P2052One
import CriticalFK.P2051Plan
import CriticalFK.P2127
import CriticalFK.P2130
import CriticalFK.P2131

/-! P2052: the plan of `P2052.Gap8R`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051
open P2247 (Closed)

/-- SAME ORDER OF THE PIECES. Two scenes with the same data order the pieces alike: `Older` (address a prefix; on one address the smaller first step) and `Joined` (slices of one ring which follow each other). For normal codes: `K16.older_same`, `K16.joined_same`. For every code which has mass at arbitrarily large
sizes take one good realization (`P2134.Model`, `P2134.model_ae`, `next_of`; `P2123.ring_code`): addresses are in the text of the code; on one address the requests are consecutive by TEXT, so the order of the first steps is read from the code; which slice of a ring comes next is in the tables (`P1856.tables`, `P1856.sameLocal_of_number`, equal in both
scenes by `S.data.1`). S' may have ANOTHER code with the same data: its table is the table of some realization of S.code, so it is enough that all realizations of S.code have the same entries `Older` and `Joined` of `I01.link` (pattern: `P2134.Model.link`, `P2134.Model.sided`). If there is no model, the mass tends to 0: copy `P2052.sided_forces`. -/
def Gap1 : Prop := Base → ∀ C : Case, ∀ Z, IsCompact Z → C.Forces Z Linked

/-- PORTS ARE LONG. With high probability every sweep or terminal disk of the block which uses up a label has a triangle, and every side of it which is used at all has more than ρ P slots. Fixed number of pieces; for one piece the lengths divided by P have limits (`P2132.up_to`, `P2132.len_pos`, `S12.L7_2_joint_repaired`) and these are positive almost surely: a sweep starts at a
level which the side leaves downwards at once, a terminal disk has positive boundary length. From almost sure to `Likely`: `P2133.likely_on`, `P2133.likely_rate`. A sweep without a triangle has bounded length, so it is excluded by the same limit. -/
def Gap2 : Prop := Base → ∀ C : Case, ∀ Z, IsCompact Z → ∀ (bound : ℕ) (θ : ℝ≥0∞), θ ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (LongPorts ρ)

/-- ONE CORNER OF A FRONTIER. Finite, two scenes. a and a' are neighbours on the frontier of k in S. How did they become neighbours? (i) born together on one rim: the rim is the same in S' (`LocalRigid.rim`, in `Twins.rigid`); (ii) a is the end of a new rim and a' stood next to the last slot which an older piece D used up (or the other way round): the slot of D beside this one is filled near o;
if it is `Same`, go on with the frontier of D, which is older, else D is the piece asked for; (iii) (`Closed` says that no step is left out) two slots became neighbours because a bridge or the root of a ring closed the gap: rows of the raw block with consumer position 0 name both (`Scene.data`, `Twins.drawn`, `P2051Rows`). Induction on `age S k`. The order of the pieces is the same in S' by `Linked`; at the marked link
of the central ring use `Pair.head`. Tools: `P2129.fresh_iff`, `Swept.made`, `Swept.slot`, `P1649.mem_boundary`, `P866Heights`. -/
def Gap3 : Prop := Base → ∀ (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ), 0 ≤ η → Pair S S' η Z N → Closed S Z → Closed S' Z → FrontBack S S' η Z

/-- FROM SLOTS TO CONTACTS. Finite, two scenes. If all slots near Z₁ are filled alike, then `S.Alike S' Z₁`: every place near Z₁ has the same neighbours. A contact of two open bases is made by one piece (`Closed.used`). A contact inside a piece is the same by `LocalRigid.inner` up to the ends of slices; a contact over a slot by `Twins` (`P2051Join`, `same_good`, the step from `Good` to contact); the exceptions are bounded in number but not empty, so treat each by
hand: the slot of a bridge (rows with consumer position 0), the root base of a ring (used up at once: same row), the two ends of a slice (the next slice is the same by `Linked.Joined`, or the end closes on the inner disk), the marked link of the central ring (`Pair.head`). -/
def Gap4 : Prop := Base → ∀ (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ), 0 ≤ η → Pair S S' η Z N → Closed S Z → Closed S' Z → FromSlots S S' η Z

/-- NO STEP IS LEFT OUT. The actual scene is `Closed` near Z. If the code has a good realization (`P2244.Firm`), every scene of the code which fits and covers Z is `Closed`; if it has none, the mass is small: copy `P2244.Gap1_of`. (a) `used`: both sides of the edge lie in one root disk; follow the callers downwards. At one address the pieces begin at step 0
(`P2244.Good.zero_piece`), each one which is not a terminal is followed by another one (`next_piece`), so every step from 0 on, and the last disk, belongs to a piece; a named child begins again at its step 0. If the base goes into the disk which a designated jump cuts off, this disk must have a name in the code. `Firm` does NOT say this: first show that at late stages of a typical sample
(`P1514.Typ`) the disk cut off by every designated jump has a triangle, and put this into the good realization beside `Firm` (as `firm_ae`); then the piece whose cell holds this triangle gives the name (`P1514.who`, last case excluded), and `zero_piece` works for it (its proof uses only `Named`; the same for the two roots `[]`, `[0]`). The piece which uses up both bases is a sweep or a terminal (`P2129.Num.slot_iff`) or a bridge (`MosaicPiece.inputs`); at a ring step one of the two is the root base, which is not open
(`P2129.root_once`). This piece is in the block: an end of the edge lies in its cell, so the tile lies in its star, and `Scene.Covers` applies (also for a terminal without triangles). (b) `start`: `P2244.Good.shut_central`; at a good realization the slice which holds the base 0 begins with `.start`; at any other realization two slices which begin at 0 would overlap. -/
def Gap5 : Prop := Base → ∀ C : Case, ∀ Z, IsCompact Z → C.Forces Z fun S _ => Closed S Z

/-- **The repaired `P1856.Gap8`** from the five pieces and three pieces of the plan P2051 (`P1856.Gap6`, `P2051.Gap1`, `Gap4`, `Gap5` are proved; `P2051.Gap3` is not needed). -/
theorem Gap8R_plan (h1 : CriticalFK.P2052.Gap1) (h2 : CriticalFK.P2052.Gap2) (h3 : CriticalFK.P2052.Gap3) (h4 : CriticalFK.P2052.Gap4) (h5 : CriticalFK.P2052.Gap5)
    (k2 : CriticalFK.P2051.Gap2) (k6 : CriticalFK.P2051.Gap6) (k7 : CriticalFK.P2051.Gap7) : CriticalFK.P2052.Gap8R := by
  intro hB g5 _ C
  have hC : PlainCase C := K19.plain_case C
  refine exact_of C hB ?_ (P2130.Gap4_of hB P2130.Gap6_of C hC) (P2131.Gap5_of hB g5 C hC) (k6 hB C hC) (fun Z hZ κ hκ bound θ hθ => (k7 hB C hC Z hZ bound θ hθ).1 κ hκ)
    (fun Z hZ ε ρ hε hρ bound θ hθ => (k7 hB C hC Z hZ bound θ hθ).2 ε ρ hε hρ) (h1 hB C) (h2 hB C) (h3 hB) (h4 hB) (h5 hB C)
  obtain ⟨N₁, H₁⟩ := P2127.Gap1_if (fun S h => h.1.2) hB
  obtain ⟨N₂, H₂⟩ := k2 hB
  refine ⟨fun n => N₁ n + N₂ n, fun S S' a b c d e f k => ?_⟩
  by_cases h : ∃ a t, request S k = some (.terminal a t)
  · obtain ⟨x, t, h⟩ := h
    exact (H₁ S S' a b c d e k x t h).mono (Nat.le_add_right _ _)
  · exact (H₂ S S' a b c d e f k fun x t h' => h ⟨x, t, h'⟩).mono (Nat.le_add_left _ _)
end CriticalFK.P2052
