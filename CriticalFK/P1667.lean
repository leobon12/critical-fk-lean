import CriticalFK.P1641Plan
import CriticalFK.P1651Mesh

/-! P1667: `P1641.Gap1`. The moduli of sweeps and ends hold at almost every point of the record space. The events
`P1651.smallEvent` are Borel in the stage; the real numbers ε, s are replaced by fractions 1/(n+1) and t by a rational
number, so no projection is needed: the clauses are countable combinations of Borel sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1667
open I01 P1641 P1651

theorem eventually_measurable {X : Type*} [MeasurableSpace X] {Q : ℕ → X → Prop} (h : ∀ j, Measurable (Q j)) :
    Measurable fun e => ∀ᶠ j in atTop, Q j e := by
  simp only [eventually_atTop]
  exact Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp (h j)

/-- All sets of a family are small in all late stages of a record. -/
def Late (P : ℕ → ℝ) (a : S12.Address) (A : ℝ → Family) (δ : ℝ) (e : Rec) : Prop :=
  ∀ᶠ j in atTop, e.1 j ∈ smallEvent a [] (A (P j)) δ

theorem late_measurable (P : ℕ → ℝ) (a : S12.Address) (A : ℝ → Family) (δ : ℝ) : Measurable (Late P a A δ) :=
  eventually_measurable fun j => measurableSet_setOfPred.1 (stage_measurable j (smallEvent_measurable a [] (A (P j)) δ))

/-- A set of the family has a small image under the placement of the copy. -/
theorem copy_small {P : ℕ → ℝ} {ν : Measure Rec} {e : Rec} {j : ℕ} {a : S12.Address} {A : Family} {δ ε : ℝ} (hδ : δ < ε)
    (h : e.1 j ∈ smallEvent a [] A δ) {C : Set (ST1.FlagSphere (ST1.representative (e.1 j).1.2.1.1.1).1.val)}
    (hC : C ∈ A (key a [] (e.1 j).1)) : Small ε ((copy P ν).primary.placement e j '' C) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact ((congrArg₂ dist (move_cls (e.1 j) p) (move_cls (e.1 j) q)).symm.trans_le (h C hC p hp q hq)).trans_lt hδ

def SweepB (P : ℕ → ℝ) (e : Rec) : Prop :=
  ∀ (a : S12.Address) (n : ℕ), ∃ m : ℕ, Late P a (sweeps (unitFrac m)) (unitFrac n) e

def EndB (P : ℕ → ℝ) (e : Rec) : Prop :=
  ∀ (a : S12.Address) (n : ℕ), ∃ t : ℚ,
    (∀ v, e.2.1.1 a = .inr v → v.2.2.2.2.1 ≠ ⊤ ∧ (0 : ℝ) < t ∧ ENNReal.ofReal (t : ℝ) < v.2.2.2.2.1) ∧
    ((∃ v, e.2.1.1 a = .inr v) → Late P a (ends t) (unitFrac n) e)

theorem sweepB_measurable (P : ℕ → ℝ) : Measurable (SweepB P) :=
  Measurable.forall fun a => Measurable.forall fun _ => Measurable.exists fun _ => late_measurable P a _ _

theorem endB_measurable (P : ℕ → ℝ) : Measurable (EndB P) := by
  refine Measurable.forall fun a => Measurable.forall fun n => Measurable.exists fun t => Measurable.and ?_
    ((exists_node a).imp (late_measurable P a _ _))
  refine forall_node (q := fun v : S12.PrimaryNode => v.2.2.2.2.1 ≠ ⊤ ∧ (0 : ℝ) < t ∧ ENNReal.ofReal (t : ℝ) < v.2.2.2.2.1) ?_ a
  have hl : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.1 := by fun_prop
  exact (measurableSet_setOfPred.1 (hl (measurableSet_singleton ⊤).compl)).and
    (measurable_const.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)))

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem scale_ge (hx : IsRawChartExtraction x) : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j :=
  hx.1.1.1.1.eventually_ge_atTop 1

theorem sweepB_record (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j) {ω : Ω} (h : SweepMesh x.primary ω) :
    SweepB x.primary.scale (record x ω) := by
  intro a n
  obtain ⟨s,hs,hev⟩ := h a (unitFrac n) (unitFrac_pos n)
  obtain ⟨m,hm⟩ := exists_unitFrac hs
  refine ⟨m,?_⟩
  filter_upwards [hev, hP] with j hj h1
  refine mem_of_small (p := x.primary) (ω := ω) ?_
  rintro C ⟨l,r,h4,h5,rfl⟩
  rw [explored_key]
  exact hj l r (h4.trans (mul_le_mul_of_nonneg_right hm.le (time_nonneg h1))) fun i e hi hr he =>
    (h5 i e hi hr he).trans (mul_le_mul_of_nonneg_right hm.le (by linarith))

theorem endB_record (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j) {ω : Ω} (h : EndMesh x.primary ω) :
    EndB x.primary.scale (record x ω) := by
  intro a n
  by_cases hv : ∃ v, (x.primary.limit ω).tree a = .inr v
  · obtain ⟨v,hv⟩ := hv
    obtain ⟨h0,t,ht,htL,hev⟩ := h a (unitFrac n) (unitFrac_pos n) v hv
    obtain ⟨t',h3,h4⟩ := exists_time htL
    refine ⟨t',fun w hw => ?_,fun _ => ?_⟩
    · obtain rfl : v = w := Sum.inr_injective (hv.symm.trans hw)
      exact ⟨h0,ht.trans h3,h4⟩
    · filter_upwards [hev, hP] with j hj h1
      refine mem_of_small (p := x.primary) (ω := ω) ?_
      rintro C ⟨l,z,h6,h7,rfl⟩
      exact hj l z ((mul_le_mul_of_nonneg_right h3.le (time_nonneg h1)).trans h6) ((state_key a [] _ l).symm.trans h7)
  · exact ⟨0,fun v h => (hv ⟨v,h⟩).elim,fun h => (hv h).elim⟩

theorem sweep_copy {e : Rec} (h : SweepB x.primary.scale e) : SweepMesh (rebuilt x).primary e := by
  intro a ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨m,hm⟩ := h a n
  refine ⟨unitFrac m,unitFrac_pos m,?_⟩
  filter_upwards [hm] with j hj l r h4 h5
  exact copy_small hn hj ⟨l,r,h4,h5,(explored_key a [] _ l r).symm⟩

theorem end_copy {e : Rec} (h : EndB x.primary.scale e) : EndMesh (rebuilt x).primary e := by
  intro a ε hε v hv
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨t,h1,h2⟩ := h a n
  obtain ⟨h3,h4,h5⟩ := h1 v hv
  refine ⟨h3,t,h4,h5,?_⟩
  filter_upwards [h2 ⟨v,hv⟩] with j hj l z h6 h7
  exact copy_small hn hj ⟨l,z,h6,(state_key a [] _ l).trans h7,rfl⟩
end

/-- **`P1641.Gap1`**: moduli of sweeps and ends of the copy. -/
theorem Gap1_of : CriticalFK.P1641.Gap1 := by
  intro Ω _ x hx
  have hP := scale_ge hx
  have hM : ExplorationMesh x.primary := mesh_of_surface (κ := .free) hx
  filter_upwards [ae_rebuilt' hx ((sweepB_measurable _).and (endB_measurable _))
    (hM.mono fun ω h => ⟨sweepB_record hP h.1,endB_record hP h.2.1⟩)] with e h
  exact ⟨sweep_copy h.1,end_copy h.2⟩

end CriticalFK.P1667
