import CriticalFK.P2067Transfer
import CriticalFK.P1983Main

/-! P2067: the list of requests of an admissible chart is free (`CutFree`, the clause `free` of `P1995.Exact`), by `NoTerminalReuse`. The same statement is `P2112.free_of` (author: P2112, whose files stand above the plan of P1995). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P2067
open I01

theorem free_of {x : PalmSample} {P : ℝ} {c : FiniteChartCode} {m : MosaicMarks} (h : finiteMosaicAdmissible x P c.key.requests m) : CutFree (mosaicRequests c.key.requests) := by
  intro i j a t r hi hj hr hij
  have T := P1983.tags (c := c) x P m
  have t1 := T i
  have t2 := T j
  rw [show (P1598.rq c)[i]? = _ from hi, Option.map_some] at t1
  rw [show (P1598.rq c)[j]? = _ from hj, Option.map_some] at t2
  obtain ⟨o1,h1,e1⟩ := Option.map_eq_some_iff.1 t1
  obtain ⟨o2,h2,e2⟩ := Option.map_eq_some_iff.1 t2
  obtain ⟨l1,h1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨l2,h2⟩ := List.getElem?_eq_some_iff.1 h2
  have k := h.2.2.2.2.2.2.1 i j l1 l2 hij (by rw [h1]; exact congrArg Prod.snd e1)
  rw [h1, h2, show o1.polygon = _ from congrArg Prod.fst e1, show o2.polygon = _ from congrArg Prod.fst e2] at k
  cases r <;> first | (cases hr; done) | exact k

end CriticalFK.P2067
