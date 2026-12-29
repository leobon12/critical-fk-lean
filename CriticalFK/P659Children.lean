import CriticalFK.P659CallerTrace

/-! P659: detached callers, terminal continuations, and their stable ordering. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem detached_related (hM : Marked S twist) (h : CallerRel S twist c d)
    (hp : 0<c.disk.filling.1) {a : PeelEvent (ST1.representative x.1.1)}
    {b : PeelEvent (ST1.representative y.1.1)} (he : EventRel S twist a b) :
    CallerRel S twist (detachedCaller x c a) (detachedCaller y d b) := by
  have hbd := he.2.1.boundary S.number
  have hf : d.eligible.filter (·∈b.child.boundary)=
      (c.eligible.filter (·∈a.child.boundary)).map S.names := by
    rw [h.eligible,hbd,filter_map_perm]
  cases hs : a.step with
  | face s runs =>
    simp only [detachedCaller,← he.1,hs]
    exact fresh_related hM he.2.1 he.2.2.2.1 true
  | bridge s j =>
    simp only [detachedCaller,← he.1,hs,hf,List.map_eq_nil_iff]
    split_ifs with hz
    · exact fresh_related hM he.2.1 he.2.2.2.1 false
    · exact ⟨he.2.1,he.2.2.2.1,rfl,rfl,rfl,h.rim,rfl,fun _ => h.pool hp⟩

theorem continuation_related (h : CallerRel S twist c d) (hp : 0<c.disk.filling.1)
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (hDE : DiskRel S.rel D E)
    (hb : E.blue=(twist ^^ D.blue)) (t u : ℕ) :
    Option.Rel (CallerRel S twist)
      (if c.eligible.filter (fun v => v≠t ∧ v∈D.boundary)=[] then none else
        some ⟨D,c.poolKey,c.originalRim,c.eligible.filter (fun v => v≠t ∧ v∈D.boundary),
          D.boundary.idxOf u,false,false⟩)
      (if d.eligible.filter (fun v => v≠S.names t ∧ v∈E.boundary)=[] then none else
        some ⟨E,d.poolKey,d.originalRim,d.eligible.filter (fun v => v≠S.names t ∧ v∈E.boundary),
          E.boundary.idxOf (S.names u),false,false⟩) := by
  have hf : d.eligible.filter (fun v => v≠S.names t ∧ v∈E.boundary)=
      (c.eligible.filter (fun v => v≠t ∧ v∈D.boundary)).map S.names := by
    rw [h.eligible,hDE.boundary S.number,List.filter_map]
    congr 1
    apply List.filter_congr
    intro v hv
    simp
  simp only [hf,List.map_eq_nil_iff]
  split_ifs with hz
  · exact .none
  · refine .some ⟨hDE,hb,?_,rfl,rfl,h.rim,rfl,fun _ => h.pool hp⟩
    dsimp only
    rw [hDE.boundary S.number,idxOf_map_perm]

theorem terminal_related (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) :
    Option.Rel (CallerRel S twist) (terminalCaller x c) (terminalCaller y d) := by
  have htr := h.trace hv hv' hc hd
  have hlast := forall₂_last htr
  unfold terminalCaller
  rw [h.target hv hv']
  cases ht : c.target x with
  | none => exact .none
  | some t =>
    have hp : 0<c.disk.filling.1 := by have := target_perimeter hv (by simp [ht]); omega
    simp only [Option.map_some,bind,Option.bind]
    cases hl : (callerTrace x c).getLast? with
    | none =>
      cases hl' : (callerTrace y d).getLast? with
      | none =>
        simp only [Option.map_none,Option.getD_none]
        rw [h.active hv hp]
        exact continuation_related h hp h.disks h.blue t c.active
      | some b => rw [hl,hl'] at hlast; cases hlast
    | some a =>
      cases hl' : (callerTrace y d).getLast? with
      | none => rw [hl,hl'] at hlast; cases hlast
      | some b =>
        rw [hl,hl'] at hlast
        cases hlast with
        | some he =>
          simp only [Option.map_some,Option.getD_some]
          have ha : b.after.frame.active=S.names a.after.frame.active := by
            rw [he.2.2.1.2]; rfl
          rw [ha]
          exact continuation_related h hp he.2.2.1.1 he.2.2.2.2 t a.after.frame.active

theorem caller_trace_zero (hv : CallerValid c) (hp : c.disk.filling.1=0) :
    callerTrace x c=[] := by rw [callerTrace,target_zero hv hp]

theorem children_zero (hv : CallerValid c) (hp : c.disk.filling.1=0) :
    callerChildren x c=[] := by
  simp [callerChildren,caller_trace_zero hv hp,terminalCaller,target_zero hv hp]

theorem children_related (hM : Marked S twist) (h : CallerRel S twist c d)
    (hv : CallerValid c) (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) :
    List.Forall₂ (CallerRel S twist) (callerChildren x c) (callerChildren y d) := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [children_zero hv hp,children_zero hv' (h.per.trans hp)]; exact .nil
  have ht : List.Forall₂ (CallerRel S twist)
      ((callerTrace x c).map (detachedCaller x c))
      ((callerTrace y d).map (detachedCaller y d)) := by
    exact forall₂_map (h.trace hv hv' hc hd) _ _
      (fun _ _ he => detached_related hM h hp he)
  have he : List.Forall₂ (CallerRel S twist)
      (terminalCaller x c).toList (terminalCaller y d).toList := by
    exact option_rel_list (terminal_related h hv hv' hc hd)
  apply forall₂_sort (forall₂_append ht he)
  intro a b a' b' hab hab'
  simp only [hab.per,hab'.per]

#print axioms children_related
end CriticalFK.P659
