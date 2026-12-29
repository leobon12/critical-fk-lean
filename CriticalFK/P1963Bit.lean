import CriticalFK.P1963Wall
import CriticalFK.P644Fair
import CriticalFK.S48DefsFan

/-! P1963, part 9a: side bit and coin of a wall; the centred fields are Borel in wall and field (`cen_measurable`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S48 P1942
open ST3 (Loop)

/-- Does infinity lie on the left? -/
def bitOf (W : S10.Wall) : Bool := decide (pole ∈ W.left)

theorem bit_measurable : Measurable bitOf := P644.Fair.measurable_code.snd.fst

theorem cen_measurable : Measurable fun p : S10.Wall × PlaneField => cen p.1 p.2 := by
  have e : (fun p : S10.Wall × PlaneField => cen p.1 p.2) = fun p c F => if (p.1.loop,c) ∈ Adm F then
      shift (restrictField (P202.fb F) p.2) (-(if bitOf p.1 = c then p.1.datum .left else p.1.datum .right)) else 0 := by
    funext p c F
    show (if _ then shift _ (-(p.1.datum (sideOf p.1 c))) else 0) = _
    congr 3
    unfold sideOf bitOf
    split_ifs <;> rfl
  rw [e]
  refine measurable_pi_iff.2 fun c => measurable_pi_iff.2 fun F => ?_
  have ml : Measurable fun p : S10.Wall × PlaneField => (p.1.loop,c) := (P209.measurable_loop.comp measurable_fst).prodMk measurable_const
  refine Measurable.ite (ml (adm_measurable F)) ?_ measurable_const
  refine Lib.N25_2.measurable_shiftMap.comp (((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd).prodMk (Measurable.neg ?_))
  exact Measurable.ite ((bit_measurable.comp measurable_fst) (measurableSet_singleton c)) ((P202.measurable_datum .left).comp measurable_fst)
    ((P202.measurable_datum .right).comp measurable_fst)

/-- The coin: is the side c the left one? -/
def coinOf (W : S10.Wall) (c : Bool) : Bool := decide (sideOf W c = .left)

theorem coin_eq (W : S10.Wall) (c : Bool) : coinOf W c = !(xor (bitOf W) c) := by
  unfold coinOf sideOf bitOf
  cases decide (pole ∈ W.left) <;> cases c <;> simp

end CriticalFK.P1963
