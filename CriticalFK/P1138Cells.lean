import CriticalFK.P1138Lift
import CriticalFK.P208Children
import CriticalFK.P212Layer
import CriticalFK.P206SideDomains

/-! P1138: a Borel code of the pieces of a side carpet by numbered walls. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1138
open S10

theorem measurable_iSup_window {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {U : ι → Ω → Window} (h : ∀ i, Measurable (U i)) : Measurable fun ω => ⨆ i, U i ω := by
  refine MoT.S05M2.window_iff.2 fun q r _ => ?_
  set K := closedBall (MoT.S05M2.rpt q) (r : ℝ) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  let C : ℕ × ℕ → Set ℂ := fun j => closedBall (rationalPoint j.1) (1 / ((j.2 : ℝ) + 1))
  have e : {ω | K ⊆ points (⨆ i, U i ω)} = ⋃ F : Finset (ℕ × ℕ), ⋃ _ : K ⊆ points (P202.fb F),
      ⋂ j ∈ F, ⋃ i, {ω | C j ⊆ points (U i ω)} := by
    ext ω
    have hp : points (⨆ i, U i ω) = ⋃ i, points (U i ω) := TopologicalSpace.Opens.coe_iSup _
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, hp]
    constructor
    · intro hs
      have h1 : ∀ z ∈ K, ∃ j, z ∈ P202.qBall j ∧ ∃ i, C j ⊆ points (U i ω) := by
        intro z hz
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hz)
        obtain ⟨F, hF, hFO⟩ := P202.exists_fb (isCompact_singleton (x := z)) (U i ω).isOpen
          (singleton_subset_iff.2 hi)
        obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hF rfl)
        exact ⟨j, hzj, i, (subset_biUnion_of_mem (u := C) hj).trans hFO⟩
      let S : Set (ℕ × ℕ) := {j | ∃ i, C j ⊆ points (U i ω)}
      obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun j : S => P202.qBall j.1)
        (fun _ => isOpen_ball) fun z hz => by
          obtain ⟨j, hj, hjS⟩ := h1 z hz
          exact mem_iUnion.2 ⟨⟨j, hjS⟩, hj⟩
      refine ⟨t.image Subtype.val, fun z hz => ?_, fun j hj => ?_⟩
      · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (ht hz)
        exact mem_iUnion₂.2 ⟨j.1, Finset.mem_image_of_mem _ hj, hzj⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
        exact k.2
    · rintro ⟨F, hF, hC⟩ z hz
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hF hz)
      obtain ⟨i, hi⟩ := hC j hj
      exact mem_iUnion.2 ⟨i, hi (ball_subset_closedBall hzj)⟩
  rw [e]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter (to_countable _) fun j _ => MeasurableSet.iUnion fun i =>
      h i (MoT.S05M2.meas_sub (isCompact_closedBall _ _))

theorem measurable_sideWindow (s : Side) : Measurable fun W : S10.Wall => sideWindow W s :=
  MoT.S05M2.window_iff.2 fun _ _ _ => P206.measurableSet_side (isCompact_closedBall _ _) s

theorem measurableSet_meet {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → S10.Wall}
    (hf : Measurable f) (hg : Measurable g) (s t : Side) :
    MeasurableSet {ω | P209.Meet ((f ω).side s) ((g ω).side t)} := by
  have e : {ω | P209.Meet ((f ω).side s) ((g ω).side t)} =
      ⋃ n, f ⁻¹' {W | pt (rationalPoint n) ∈ W.side s} ∩
        g ⁻¹' {W | pt (rationalPoint n) ∈ W.side t} := by
    ext ω; rw [mem_iUnion]; exact Iff.rfl
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hf (P209.measurableSet_side _ s)).inter (hg (P209.measurableSet_side _ t))

theorem measurableSet_loop_eq {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → S10.Wall}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {ω | (f ω).loop = (g ω).loop} := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  exact measurableSet_eq_fun (P209.measurable_loop.comp hf) (P209.measurable_loop.comp hg)

/-- The wall number `m` of a sample. -/
def slot (m : ℕ) (x : PalmSample) : S10.Wall := selectedWall x.1.2 m

theorem measurable_slot (m : ℕ) : Measurable (slot m) :=
  (P208.measurable_selectedWall m).comp measurable_fst.snd

theorem slot_eq {x : PalmSample} {m : ℕ} {V : S10.Wall} (h : x.1.2 m = some V) :
    slot m x = V := by
  show (x.1.2 m).getD _ = V
  rw [h]; rfl

theorem slot_occurs {x : PalmSample} {m : ℕ} (h : x ∈ slotOn m) : Occurs x.1.2 (slot m x) := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h
  exact ⟨m, by rw [slot_eq hV]; exact hV⟩

/-- The side `u` of the wall number `m` is a piece on the side `s` of the counted wall. -/
def Act (s : Side) (i : ℕ × Side) (x : PalmSample) : Prop :=
  x ∈ slotOn i.1 ∧ (slot i.1 x).loop ≠ x.2.loop ∧
    ¬ P209.Meet ((slot i.1 x).side i.2) (x.2.side s.opp)

theorem measurableSet_act (s : Side) (i : ℕ × Side) : MeasurableSet {x | Act s i x} :=
  (measurableSet_slotOn i.1).inter
    ((measurableSet_loop_eq (measurable_slot i.1) measurable_snd).compl.inter
      (measurableSet_meet (measurable_slot i.1) measurable_snd i.2 s.opp).compl)

/-- A piece containing the rational point `n` and all other such pieces. -/
def Top (s : Side) (n : ℕ) (i : ℕ × Side) (x : PalmSample) : Prop :=
  Act s i x ∧ pt (rationalPoint n) ∈ (slot i.1 x).side i.2 ∧
    ∀ j : ℕ × Side, Act s j x → pt (rationalPoint n) ∈ (slot j.1 x).side j.2 →
      ¬ P209.Meet ((slot j.1 x).side j.2) ((slot i.1 x).side i.2.opp)

instance : Countable Side :=
  Function.Injective.countable (f := fun s : Side => match s with | .left => true | .right => false)
    (by intro a b h; cases a <;> cases b <;> simp_all)

theorem measurableSet_top (s : Side) (n : ℕ) (i : ℕ × Side) :
    MeasurableSet {x | Top s n i x} := by
  have hp : ∀ j : ℕ × Side, MeasurableSet {x | pt (rationalPoint n) ∈ (slot j.1 x).side j.2} :=
    fun j => measurable_slot j.1 (P209.measurableSet_side _ j.2)
  refine (measurableSet_act s i).inter ((hp i).inter ?_)
  have e : {x | ∀ j : ℕ × Side, Act s j x → pt (rationalPoint n) ∈ (slot j.1 x).side j.2 →
      ¬ P209.Meet ((slot j.1 x).side j.2) ((slot i.1 x).side i.2.opp)} =
      ⋂ j : ℕ × Side, ({x | Act s j x}ᶜ ∪ ({x | pt (rationalPoint n) ∈ (slot j.1 x).side j.2}ᶜ ∪
        {x | P209.Meet ((slot j.1 x).side j.2) ((slot i.1 x).side i.2.opp)}ᶜ)) := by
    ext x
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  change MeasurableSet {x | ∀ j : ℕ × Side, _}
  rw [e]
  exact MeasurableSet.iInter fun j => (measurableSet_act s j).compl.union ((hp j).compl.union
    (measurableSet_meet (measurable_slot j.1) (measurable_slot i.1) j.2 i.2.opp).compl)

variable {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2) (hP : Occurs x.1.2 x.2) {s : Side}
include hS

theorem eq_of_side {V X : S10.Wall} {u v : Side} (hV : Occurs x.1.2 V) (hX : Occurs x.1.2 X)
    (h : V.side u = X.side v) : V = X ∧ u = v := by
  have h1 := P209.sides (hS.1 V hV).1 u
  have h2 := P209.sides (hS.1 X hX).1 v
  have hl : V.loop = X.loop := by
    apply P209.loop_eq_of_trace_eq (hS.1 V hV).1.1 (hS.1 X hX).1.1
    rw [← h1.frontierA, ← h2.frontierA, h]
  obtain ⟨n, hn⟩ := id hV
  obtain ⟨m, hm⟩ := id hX
  have hnm := hS.2.1 n m V X hn hm hl
  rw [hnm, hm] at hn
  have he : X = V := Option.some.inj hn
  subst he
  refine ⟨rfl, ?_⟩
  rcases P209.side_cases v u with h3 | h3
  · exact h3
  · subst h3
    obtain ⟨z, hz⟩ := h2.connA.nonempty
    exact (h2.disj.le_bot ⟨hz, h ▸ hz⟩).elim

include hP

theorem act_iff (i : ℕ × Side) : Act s i x ↔
    x ∈ slotOn i.1 ∧ P209.Inn x.1.2 x.2 s (slot i.1 x) i.2 := by
  refine and_congr_right fun h => ?_
  have ho := slot_occurs h
  have hop := P209.side_open (P202.valid_of hS ho) i.2
  rw [P209.not_meet hop (P209.side_open (P202.valid_of hS hP) _),
    ← P209.sub_iff (P202.valid_of hS hP) hop]
  exact ⟨fun h => ⟨ho, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

omit hP hS in
theorem exists_slot {V : S10.Wall} (h : Occurs x.1.2 V) : ∃ m, x ∈ slotOn m ∧ slot m x = V := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by show (x.1.2 m).isSome; rw [hm]; rfl, slot_eq hm⟩

theorem top_of_childAt {n : ℕ} {q : S10.Wall × Side} (h : P1086.ChildAt x s n q) :
    ∃ m, slot m x = q.1 ∧ Top s n (m, q.2) x := by
  obtain ⟨m, hm, he⟩ := exists_slot h.1.1
  refine ⟨m, he, (act_iff hS hP _).2 ⟨hm, ?_⟩, ?_, ?_⟩
  · show P209.Inn _ _ _ (slot m x) q.2
    rw [he]; exact P209.inn_of_child hS hP h.1 h.2.1
  · show _ ∈ (slot m x).side q.2
    rw [he]; exact h.2.2
  · intro j hj hn
    have hi := ((act_iff hS hP j).1 hj).2
    have hjv := P202.valid_of hS hi.1
    have hqv := P202.valid_of hS h.1.1
    show ¬ P209.Meet _ ((slot m x).side q.2.opp)
    rw [he, P209.not_meet (P209.side_open hjv _) (P209.side_open hqv _),
      ← P209.sub_iff hqv (P209.side_open hjv _), ← P208.child_component hS hP h.1 h.2.1 h.2.2]
    exact (P209.sides hjv j.2).connA.isPreconnected.subset_connectedComponentIn hn
      fun y hy => ⟨_, _, hi, hy⟩

theorem childAt_of_top {n : ℕ} {i : ℕ × Side} (h : Top s n i x) :
    P1086.ChildAt x s n (slot i.1 x, i.2) := by
  have hi := ((act_iff hS hP i).1 h.1).2
  obtain ⟨X, v, hX, hXc, hs⟩ := P209.exists_child hS hP hi
  obtain ⟨m, hm, he⟩ := exists_slot hX.1
  have hiv := P202.valid_of hS hi.1
  have hXv := P202.valid_of hS hX.1
  have h1 := h.2.2 (m, v) ((act_iff hS hP _).2 ⟨hm, by show P209.Inn _ _ _ (slot m x) v; rw [he]; exact hX⟩)
    (by show _ ∈ (slot m x).side v; rw [he]; exact hs h.2.1)
  change ¬ P209.Meet ((slot m x).side v) _ at h1
  rw [he, P209.not_meet (P209.side_open hXv _) (P209.side_open hiv _),
    ← P209.sub_iff hiv (P209.side_open hXv _)] at h1
  have h2 := eq_of_side hS hi.1 hX.1 (hs.antisymm h1)
  refine ⟨?_, hi.2.2, h.2.1⟩
  show DirectChild _ _ _ (slot i.1 x)
  rw [h2.1]; exact hXc

/-- The child at a rational point is unique, side included. -/
theorem childAt_unique {n : ℕ} {q r : S10.Wall × Side} (hq : P1086.ChildAt x s n q)
    (hr : P1086.ChildAt x s n r) : q = r := by
  have h := (P208.child_component hS hP hq.1 hq.2.1 hq.2.2).symm.trans
    (P208.child_component hS hP hr.1 hr.2.1 hr.2.2)
  have h2 := eq_of_side hS hq.1.1 hr.1.1 h
  exact Prod.ext h2.1 h2.2

end CriticalFK.P1138
