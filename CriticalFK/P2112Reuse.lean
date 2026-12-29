import CriticalFK.P1983Main

/-! P2112: the property `Free` of a list of requests, and why every admissible chart has it. This file does not use P1995 or P2067, so `P2067Plan` can import it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2112
open I01
open P1752 (isCut)

/-- No slice of a ring has a number which is the code of the address of an earlier terminal. -/
def Free (q : MosaicRequests) : Prop :=
  ∀ (i j : ℕ) (a : S12.Address) (t : MosaicTime) (r : MosaicRequest), q[i]? = some (.terminal a t) → q[j]? = some r → isCut r = true → i < j → Encodable.encode a ≠ j

/-- What `NoTerminalReuse` says about a list. -/
theorem reuse_tag {x : PalmSample} {P : ℝ} {c : FiniteChartCode} {m : MosaicMarks} :
    (finiteMosaic x P c.key.requests m).NoTerminalReuse ↔ ∀ (i j : ℕ) (r s : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → (mosaicRequests c.key.requests)[j]? = some s → i < j →
      (P1983.tag r i).2 = true → (P1983.tag r i).1 ≠ (P1983.tag s j).1 := by
  have T := P1983.tags (c := c) x P m
  constructor
  · intro H i j r s hi hj hij ht
    have hi : (P1598.rq c)[i]? = some r := hi
    have hj : (P1598.rq c)[j]? = some s := hj
    have t1 := T i
    have t2 := T j
    rw [hi, Option.map_some] at t1
    rw [hj, Option.map_some] at t2
    obtain ⟨o1,h1,e1⟩ := Option.map_eq_some_iff.1 t1
    obtain ⟨o2,h2,e2⟩ := Option.map_eq_some_iff.1 t2
    obtain ⟨l1,h1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2,h2⟩ := List.getElem?_eq_some_iff.1 h2
    have := H i j l1 l2 hij (by rw [h1]; rw [← e1] at ht; exact ht)
    rw [h1, h2] at this
    rw [← e1, ← e2]
    exact this
  · intro H i j l1 l2 hij ht
    have t1 := T i
    have t2 := T j
    rw [List.getElem?_eq_getElem l1, Option.map_some] at t1
    rw [List.getElem?_eq_getElem l2, Option.map_some] at t2
    obtain ⟨r,hr,e1⟩ := Option.map_eq_some_iff.1 t1.symm
    obtain ⟨s,hs,e2⟩ := Option.map_eq_some_iff.1 t2.symm
    have := H i j r s hr hs hij (by rw [e1]; exact ht)
    rw [e1, e2] at this
    exact this

/-- **The clause is necessary**: the list of every admissible chart is free. -/
theorem free_of {x : PalmSample} {P : ℝ} {c : FiniteChartCode} {m : MosaicMarks} (h : finiteMosaicAdmissible x P c.key.requests m) : Free (mosaicRequests c.key.requests) := by
  intro i j a t r hi hj hr hij
  have := reuse_tag.1 h.2.2.2.2.2.2.1 i j _ _ hi hj hij rfl
  cases r <;> first | (cases hr; done) | exact this

end CriticalFK.P2112
#print axioms CriticalFK.P2112.free_of
