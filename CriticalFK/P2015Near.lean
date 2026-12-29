import CriticalFK.P1984Leaps
import CriticalFK.P1960Read

/-! P2015. Near a typical scale two bridges which different requests designate have different sizes, so they are different steps. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2015
open I01 P1402 P1923 P1893
open P1752 (reqs)

/-- The forms of two different bridges do not agree at the scale s. -/
def BridgesApart (c : FiniteChartCode) (s : ChartScales) : Prop := ∀ i ∈ Finset.range (reqs c).length, ∀ j ∈ Finset.range (reqs c).length,
  (∃ a ε, (reqs c)[i]? = some (.bridge a ε)) → i ≠ j → lin c (keyForm c (.bridge i) - keyForm c (.bridge j)) s ≠ 0

theorem bridges_open (c : FiniteChartCode) : IsOpen {s | BridgesApart c s} := by
  simp only [BridgesApart, ofPred_forall]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_ne_fun (lin_continuous c _) continuous_const

theorem bridges_generic {c : FiniteChartCode} {s : ChartScales} (hs : Generic c s) : BridgesApart c s := by
  rintro i - j - ⟨a, ε, hi⟩ hij h0
  set w : Fin c.firsts → ℤ := fun q => (if c.key.schema.first[q] = .bridge i then 1 else 0) - if c.key.schema.first[q] = .bridge j then 1 else 0 with hw
  have h1 : ∀ q, (w q : ℝ) = (keyForm c (.bridge i) - keyForm c (.bridge j)) q := fun q => by
    simp only [hw, Pi.sub_apply, keyForm]; push_cast; rfl
  have h2 : w ≠ 0 := by
    intro h
    exact P1960.bridges_ne hi hij (funext fun q => by rw [← h1, h]; simp)
  refine hs.sizes w 0 (.inl h2) 0 ?_
  simp only [h1, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Rat.cast_zero]
  exact h0

theorem apart_of {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (H : H22.Whole c P m x)
    (h : BridgesApart c (keyScales c P (rawChartKey c x P m))) : Apart c P m x := by
  intro i j a ε ε' hi hj hij hf
  obtain ⟨e, h1, -, h2, -⟩ := P1960.jump_get H.1 hi rfl
  obtain ⟨e', h1', -, h2', -⟩ := P1960.jump_get H.1 hj rfl
  have h3 : (mosaicTrace x a)[(P1752.pieceOf c x P m i (.bridge a ε)).first]? = some e := h2
  have h3' : (mosaicTrace x a)[(P1752.pieceOf c x P m j (.bridge a ε')).first]? = some e' := h2'
  rw [← hf, h3] at h3'
  obtain rfl := Option.some.inj h3'
  refine h i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1) j (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1) ⟨a, ε, hi⟩ hij ?_
  have k1 := P1960.size_key H hi rfl h1
  have k2 := P1960.size_key H hj rfl h1'
  simp only [P1960.sizeForm, hi] at k1
  simp only [P1960.sizeForm, hj] at k2
  rw [P1960.lin_sub, k1, k2, sub_self]

end CriticalFK.P2015
