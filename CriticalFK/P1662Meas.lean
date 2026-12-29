import CriticalFK.P1662Hit
import CriticalFK.P912Seeds
import CriticalFK.P800Readout

/-! P1662: a hit is a measurable event of the tape of one disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14

section measurability
variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem kids_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := List (FanCaller (ST1.representative y.1))) (fun u : Seeds => kids (k := k) (y,u) c) := by
  have hmap (l : List (PeelEvent (ST1.representative y.1))) : Measurable (β := List (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => l.map (detachedCaller (k := k) (y,u) c)) := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
      exact (measurable_of_countable (fun q : FanCaller (ST1.representative y.1) × List (FanCaller (ST1.representative y.1)) =>
        q.1 :: q.2)).comp ((P912.detachedCaller_measurable y c a).prodMk ih)
  exact (measurable_of_countable (fun q : List (FanCaller (ST1.representative y.1)) × Option (FanCaller (ST1.representative y.1)) =>
    q.1 ++ q.2.toList)).comp ((P912.measurable_varying (B := List (FanCaller (ST1.representative y.1))) hmap
      (P912.callerTrace_measurable y c)).prodMk (P912.terminalCaller_measurable y c))

theorem hit_measurable (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) : ∀ c : FanCaller (ST1.representative y.1),
    MeasurableSet {u : Seeds | Hit (k := k) M A (y,u) c a} := by
  induction a with
  | nil =>
    intro c
    have h : {u : Seeds | Hit (k := k) M A (y,u) c []} = ⋃ (t : ℕ) (w : List Step),
        ({u : Seeds | c.target (k := k) (y,u) = some t} ∩ {u : Seeds | callerSteps (k := k) (y,u) c = w}) ∩
          {_u : Seeds | ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).lengths,w) ∈ A} := by
      ext u
      simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      constructor
      · rintro ⟨h1,h2⟩
        obtain ⟨t,ht⟩ := Option.isSome_iff_exists.1 h1
        refine ⟨t,_,⟨ht,rfl⟩,?_⟩
        simpa only [callerSplit,ht,Option.getD_some] using h2
      · rintro ⟨t,w,⟨ht,rfl⟩,h2⟩
        refine ⟨by rw [ht]; rfl,?_⟩
        simpa only [callerSplit,ht,Option.getD_some] using h2
    rw [h]
    refine .iUnion fun t => .iUnion fun w => .inter (.inter ?_ ?_) (.const _)
    · exact (P912.target_measurable y c) (measurableSet_singleton _)
    · exact (P800.trace_readout_measurable y c (List.map (·.step))) (measurableSet_singleton w)
  | cons i a ih =>
    intro c
    have h : {u : Seeds | Hit (k := k) M A (y,u) c (i :: a)} =
        ⋃ (L : List (FanCaller (ST1.representative y.1))) (n : ℕ) (d : FanCaller (ST1.representative y.1)),
          (((fun u : Seeds => kids (k := k) (y,u) c) ⁻¹' {L} ∩ {u : Seeds | (callerTrace (k := k) (y,u) c).length = n}) ∩
            {_u : Seeds | L[P910.sel (pers L) i]? = some d ∧ (P910.sel (pers L) i = n → d.disk.filling.1 ≤ M)}) ∩
              {u : Seeds | Hit (k := k) M A (y,u) d a} := by
      ext u
      simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_ofPred_eq]
      constructor
      · rintro ⟨d,h1,h2,h3⟩
        exact ⟨_,_,d,⟨⟨rfl,rfl⟩,h1,h2⟩,h3⟩
      · rintro ⟨L,n,d,⟨⟨rfl,rfl⟩,h1,h2⟩,h3⟩
        exact ⟨d,h1,h2,h3⟩
    rw [h]
    refine .iUnion fun L => .iUnion fun n => .iUnion fun d => .inter (.inter (.inter ?_ ?_) (.const _)) (ih d)
    · exact (kids_measurable y c) .of_discrete
    · exact ((measurable_of_countable List.length).comp (P912.callerTrace_measurable y c)) (measurableSet_singleton n)

theorem birth_measurable (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) (E : EmbeddedDisk (ST1.representative y.1)) :
    MeasurableSet {u : Seeds | Hit (k := k) M A (y,u) (freshCaller (k := k) (y,u) E true) a} := by
  have h : {u : Seeds | Hit (k := k) M A (y,u) (freshCaller (k := k) (y,u) E true) a} =
      ⋃ c : FanCaller (ST1.representative y.1), (fun u : Seeds => freshCaller (k := k) (y,u) E true) ⁻¹' {c} ∩
        {u : Seeds | Hit (k := k) M A (y,u) c a} := by
    ext u
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨c,h1,h2⟩ => h1 ▸ h2⟩
  rw [h]
  exact .iUnion fun c => ((P912.freshCaller_measurable y E true) .of_discrete).inter (hit_measurable y M A a c)

end measurability

end CriticalFK.P1662
