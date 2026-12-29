import CriticalFK.P1051Read
import CriticalFK.P1051Good
import CriticalFK.P615Plan
import CriticalFK.P938Root

/-! P1051: **a measurable reader of the cut of depth `n`** (`P615.Gap1`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1051
open S49 ST3 P615

theorem Gap1_of : CriticalFK.P615.Gap1 := by
  intro hh hc n
  obtain ⟨f, mf, hf⟩ := exists_loop hc n
  obtain ⟨E, hE, hN⟩ := exists_good hh hc n
  have ml : Measurable fun y : Core => f y.2 := mf.comp measurable_snd
  have key : ∀ y ∈ E, y.2.IsSimpleDisjoint ∧ counting (aroundAt n) y.2 = Measure.dirac (f y.2) ∧ (flat (f y.2).trace).Nonempty ∧
      ∀ z ∈ flat (f y.2).trace, ∃ O I, Hole n y (f y.2) z O I := fun y hy => by
    obtain ⟨h1, L, h2, h3⟩ := hN y hy
    rw [hf _ _ h2]
    exact ⟨h1, h2, h3⟩
  have hread : ∀ y ∈ E, ∀ z O I, Hole n y (f y.2) z O I → readCut (y, (f y.2, z)) = (O, I) := fun y hy z O I H =>
    readCut_eq (key y hy).1 H.2.2
  have m1 : Measurable fun q : Core × ℂ => ((q.1, (f q.1.2, q.2)) : Pt) := measurable_fst.prodMk ((ml.comp measurable_fst).prodMk measurable_snd)
  have hloop : ∀ y ∈ E, (f y.2).IsSimple ∧ pole ∉ (f y.2).trace ∧ S08.surroundsZero (f y.2) := fun y hy => by
    obtain ⟨-, -, ⟨z, hz⟩, h4⟩ := key y hy
    obtain ⟨O, I, H⟩ := h4 z hz
    exact ⟨H.2.2.simple, H.pole, H.2.2.around⟩
  exact ⟨{
    loop := fun y => f y.2
    base := fun y => P938.rootOf (f y.2)
    cut := fun q => readCut (q.1, (f q.1.2, q.2))
    pos := fun q => posAt ((q.1, (f q.1.2, q.2.1)), q.2.2)
    chart := fun q => chartAt ((f q.1.1.2, q.1.2), q.2)
    good := E
    mloop := ml
    mbase := P938.measurable_rootOf.comp ml
    mcut := measurable_readCut.comp m1
    mpos := measurable_posAt.comp ((m1.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    mchart := measurable_chartAt.comp (((ml.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
    full := hE
    count := fun y hy => (key y hy).2.1
    mbas := fun y hy => P938.rootOf_mem (hloop y hy).2.1 (hloop y hy).2.2
    hole := fun y hy z hz => by
      obtain ⟨O, I, H⟩ := (key y hy).2.2.2 z hz
      show Hole n y (f y.2) z (readCut (y, (f y.2, z))).1 (readCut (y, (f y.2, z))).2
      rw [hread y hy z O I H]; exact H
    ring := fun y hy z hz => chartAt_ring (hloop y hy).1 (hloop y hy).2.1 (hloop y hy).2.2 hz
    point := fun y hy z hz t _ => by
      obtain ⟨O, I, H⟩ := (key y hy).2.2.2 z hz
      have h := posAt_eq (key y hy).1 H.2.2 t
      show posAt ((y, (f y.2, z)), t) = chartAt ((f y.2, z), label 2 (readCut (y, (f y.2, z))).2.1 t) ∧ _
      rw [hread y hy z O I H]; exact h }⟩

#print axioms Gap1_of
end CriticalFK.P1051
