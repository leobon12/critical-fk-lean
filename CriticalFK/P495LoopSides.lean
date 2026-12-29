import CriticalFK.P495ClosedLoops
import CriticalFK.P170Nest
import CriticalFK.P191Sides

/-! P495: a Borel side test for the noncentral loops of a regular cut record. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P495
open ST3 S08 S09

def loopOnSide (L : Loop) (side : Bool) (l : Loop) : Prop :=
  if side then ¬ l.trace ⊆ loopInterior L else l.trace ⊆ loopInterior L

theorem measurableSet_loopOnSide :
    MeasurableSet {p : (Loop × Bool) × Loop | loopOnSide p.1.1 p.1.2 p.2} := by
  have h : MeasurableSet {p : (Loop × Bool) × Loop | p.2.trace ⊆ loopInterior p.1.1} :=
    P170.measurableSet_insidePairs.preimage (measurable_fst.fst.prodMk measurable_snd)
  have hb : MeasurableSet {p : (Loop × Bool) × Loop | p.1.2 = true} :=
    measurableSet_eq_fun measurable_fst.snd measurable_const
  have he : {p : (Loop × Bool) × Loop | loopOnSide p.1.1 p.1.2 p.2} =
      ({p : (Loop × Bool) × Loop | p.1.2 = true} ∩
        {p | p.2.trace ⊆ loopInterior p.1.1}ᶜ) ∪
      ({p : (Loop × Bool) × Loop | p.1.2 = true}ᶜ ∩
        {p | p.2.trace ⊆ loopInterior p.1.1}) := by
    ext ⟨⟨L, b⟩, l⟩
    cases b <;> simp [loopOnSide]
  rw [he]
  exact (hb.inter h.compl).union (hb.compl.inter h)

theorem loopOnSide_iff {L l : Loop} (hL : L.IsSimple) (hi : OnePoint.infty ∉ L.trace)
    (hd : Disjoint l.trace L.trace) (side : Bool) :
    loopOnSide L side l ↔ l.trace ⊆ sideDomain L side := by
  cases side
  · rfl
  · have hh := P191.one_side hL hi (P170.trace_connected l) hd
    have he : sideDomain L true = (loopInterior L ∪ L.trace)ᶜ := by
      ext z
      have hs := connectedComponentIn_subset L.traceᶜ (OnePoint.infty : Sphere)
      simp only [sideDomain, Bool.true_eq, ↓reduceIte, loopInterior, mem_compl_iff, mem_union]
      tauto
    change (¬ l.trace ⊆ loopInterior L) ↔ _
    rw [he]
    constructor
    · exact fun h => hh.resolve_left h
    · intro h hn
      obtain ⟨z, hz⟩ := P170.trace_nonempty l
      exact h hz (Or.inl (hn hz))

theorem RecordGood.loopOnSide_iff {r : CutRecord} (hr : RecordGood r)
    (side : Bool) (j : Occurrence r.1.2.1) :
    (occurrenceLoop j ≠ r.1.2.2.1 ∧ loopOnSide r.1.2.2.1 (recordSide r side) (occurrenceLoop j)) ↔
      occurrenceLoop j ≠ r.1.2.2.1 ∧
        (occurrenceLoop j).trace ⊆ closure (sideDomain r.1.2.2.1 (recordSide r side)) := by
  rw [← hr.loop_closed_iff side j]
  constructor
  · rintro ⟨hne, hj⟩
    obtain ⟨i, hi⟩ := hr.central
    have hd : Disjoint (occurrenceLoop j).trace r.1.2.2.1.trace :=
      hi ▸ hr.simple.2 j i (fun he => hne (he ▸ hi))
    exact (P495.loopOnSide_iff hr.central_simple hr.central_planar hd _).1 hj
  · intro hj
    have hne := ((hr.loop_closed_iff side j).1 hj).1
    obtain ⟨i, hi⟩ := hr.central
    have hd : Disjoint (occurrenceLoop j).trace r.1.2.2.1.trace :=
      hi ▸ hr.simple.2 j i (fun he => hne (he ▸ hi))
    exact ⟨hne, (P495.loopOnSide_iff hr.central_simple hr.central_planar hd _).2 hj⟩

#print axioms RecordGood.loopOnSide_iff
end CriticalFK.P495
