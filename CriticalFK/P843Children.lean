import CriticalFK.P843Replay

/-! P843: one generation of callers with matching eligible sublists. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P843
open I01 S03 S08 S48 P656 P659 P657

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
  {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem perm_map_nil {L R : List ℕ} {φ : ℕ → ℕ} (h : L.Perm (R.map φ)) :
    L = [] ↔ R = [] := by
  have hh : L.length = R.length := by simpa using h.length_eq
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,hh]

theorem detached_disk (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (a : PeelEvent _) :
    (detachedCaller x c a).disk = a.child := by
  unfold detachedCaller
  cases a.step
  · dsimp only; split_ifs <;> rfl
  · rfl

theorem detached_sign {a : PeelEvent (ST1.representative x.1.1)}
    {b : PeelEvent (ST1.representative y.1.1)} (he : EventRel S twist a b) :
    (detachedCaller x c a).positive = (detachedCaller y d b).positive := by
  cases hs : a.step
  · simp only [detachedCaller,← he.1,hs]; split_ifs <;> rfl
  · simp only [detachedCaller,← he.1,hs]; rfl

theorem detached_replay (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (hp : 0 < c.disk.filling.1)
    {a : PeelEvent (ST1.representative x.1.1)}
    {b : PeelEvent (ST1.representative y.1.1)}
    (ha : a ∈ callerTrace x c) (hb : b ∈ callerTrace y d) (he : EventRel S twist a b)
    (hs : 0 < a.child.filling.1 → sourceSeed x.2 a.child.key = sourceSeed y.2 b.child.key ∧
      ∀ j, targetSeed x.2 a.child.key j = targetSeed y.2 b.child.key j) :
    Replay S twist (detachedCaller x c a) (detachedCaller y d b) := by
  have hl := (caller_trace_located h.locatedLeft ha).1
  have hr := (caller_trace_located h.locatedRight hb).1
  have hv := detached_valid ha
  have hv' := detached_valid hb
  have hf : (c.eligible.filter (· ∈ a.child.boundary)).Perm
      ((d.eligible.filter (· ∈ b.child.boundary)).map S.names.symm) := by
    apply perm_filter h.eligible
    intro t
    simp only [boundary_mem_translate he.2.1]
  have hn := perm_map_nil hf
  cases ht : a.step with
  | face s runs =>
    simp only [detachedCaller,← he.1,ht]
    exact fresh_replay he.2.1 he.2.2.2.1
      (trace_child_injective c ha) (trace_child_injective d hb) hl hr hs true
  | bridge s j =>
    simp only [detachedCaller,← he.1,ht,← hn]
    split_ifs with hz
    · exact fresh_replay he.2.1 he.2.2.2.1
        (trace_child_injective c ha) (trace_child_injective d hb) hl hr hs false
    · apply h.inherit hq hx hy hp he.2.1 he.2.2.2.1 hl hr _ _ 0 0 hz
        (fun hh => hz (hn.mpr hh))
        (fun _ hm => (List.mem_filter.mp hm).1)
        (fun _ hm => (List.mem_filter.mp hm).1) hf rfl
      · simpa only [detachedCaller,ht,hz,ite_false] using hv
      · simpa only [detachedCaller,← he.1,ht,← hn,hz,ite_false] using hv'

theorem continuation_replay (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (hp : 0 < c.disk.filling.1)
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)}
    (hDE : DiskRel S.rel D E) (hb : E.blue = (twist ^^ D.blue))
    (hl : Located D) (hr : Located E)
    (hi : Function.Injective D.dart) (hi' : Function.Injective E.dart)
    (t u : ℕ) (hu : u ∈ D.boundary) :
    Option.Rel (Replay S twist)
      (if c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary) = [] then none else
        some ⟨D,c.poolKey,c.originalRim,c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary),
          D.boundary.idxOf u,false,false⟩)
      (if d.eligible.filter (fun v => v ≠ S.names t ∧ v ∈ E.boundary) = [] then none else
        some ⟨E,d.poolKey,d.originalRim,d.eligible.filter (fun v => v ≠ S.names t ∧ v ∈ E.boundary),
          E.boundary.idxOf (S.names u),false,false⟩) := by
  have hf : (c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary)).Perm
      ((d.eligible.filter (fun v => v ≠ S.names t ∧ v ∈ E.boundary)).map S.names.symm) := by
    apply perm_filter h.eligible
    intro v
    simp only [ne_eq,boundary_mem_translate hDE,Equiv.symm_apply_eq]
  have hn := perm_map_nil hf
  simp only [← hn]
  split_ifs with hz
  · exact .none
  · apply Option.Rel.some
    apply h.inherit hq hx hy hp hDE hb hl hr _ _ _ _ hz
      (fun hh => hz (hn.mpr hh))
      (fun _ hm => (List.mem_filter.mp hm).1)
      (fun _ hm => (List.mem_filter.mp hm).1) hf
    · rw [hDE.boundary S.number,idxOf_map_perm]
    · refine ⟨hi,fun v hv => (of_decide_eq_true (List.mem_filter.mp hv).2).2,.inl ?_⟩
      rw [← boundary_length]
      exact List.idxOf_lt_length_iff.mpr hu
    · refine ⟨hi',fun v hv => (of_decide_eq_true (List.mem_filter.mp hv).2).2,.inl ?_⟩
      rw [← boundary_length]
      apply List.idxOf_lt_length_iff.mpr
      rw [hDE.boundary S.number]
      exact List.mem_map.mpr ⟨u,hu,rfl⟩

theorem terminal_replay (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) :
    Option.Rel (Replay S twist) (terminalCaller x c) (terminalCaller y d) := by
  have hlast := forall₂_last (h.trace hq hx hy)
  unfold terminalCaller
  rw [h.target hq hx hy]
  cases ht : c.target x with
  | none => exact .none
  | some t =>
    have hp : 0 < c.disk.filling.1 := by
      have := target_perimeter h.validLeft (by simp [ht]); omega
    simp only [Option.map_some,bind,Option.bind]
    cases hl : (callerTrace x c).getLast? with
    | none =>
      cases hl' : (callerTrace y d).getLast? with
      | none =>
        simp only [Option.map_none,Option.getD_none]
        rw [h.active hp]
        exact continuation_replay h hq hx hy hp h.disks h.blue
          h.locatedLeft h.locatedRight h.validLeft.1 h.validRight.1 t c.active
          (h.validLeft.active hp)
      | some b => rw [hl,hl'] at hlast; cases hlast
    | some a =>
      cases hl' : (callerTrace y d).getLast? with
      | none => rw [hl,hl'] at hlast; cases hlast
      | some b =>
        rw [hl,hl'] at hlast
        cases hlast with
        | some he =>
          simp only [Option.map_some,Option.getD_some]
          have ha : b.after.frame.active = S.names a.after.frame.active := by
            rw [he.2.2.1.2]; rfl
          rw [ha]
          obtain ⟨z,_,hza⟩ := caller_event_located h.locatedLeft (last_event hl)
          obtain ⟨z',_,hzb⟩ := caller_event_located h.locatedRight (last_event hl')
          exact continuation_replay h hq hx hy hp he.2.2.1.1 he.2.2.2.2
            (caller_trace_located h.locatedLeft (last_event hl)).2
            (caller_trace_located h.locatedRight (last_event hl')).2
            hza.2.1.1 hzb.2.1.1 t a.after.frame.active (valid_active hza.2.1)

theorem Gap2_of : Gap2 := by
  intro hq k l x y S twist c d hx hy h hs
  refine ⟨h.sameRun hq hx hy,?_⟩
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [children_zero h.validLeft hp,children_zero h.validRight (h.per.symm.trans hp)]
    exact .nil
  have ht : List.Forall₂ (fun e f => Replay S twist e f ∧ e.positive = f.positive ∧
      (0 < e.disk.filling.1 → callerDirection x e = callerDirection y f))
      ((callerTrace x c).map (detachedCaller x c))
      ((callerTrace y d).map (detachedCaller y d)) := by
    apply forall₂_map (forall₂_members (h.trace hq hx hy))
    intro a b he
    refine ⟨detached_replay h hq hx hy hp he.1 he.2.1 he.2.2
      (hs a he.1 b.child he.2.2.2.1 he.2.2.2.2.2.1),detached_sign he.2.2,?_⟩
    intro hp'
    rw [detached_disk] at hp'
    exact detached_direction h.locatedLeft h.locatedRight he.1 he.2.1 he.2.2 hp'
  have he : List.Forall₂ (fun e f => Replay S twist e f ∧ e.positive = f.positive ∧
      (0 < e.disk.filling.1 → callerDirection x e = callerDirection y f))
      (terminalCaller x c).toList (terminalCaller y d).toList := by
    apply option_rel_list
    apply option_rel_enrich (terminal_replay h hq hx hy)
    intro a b ha hb hab
    refine ⟨hab,(terminal_negative ha).trans (terminal_negative hb).symm,?_⟩
    intro _
    simp only [callerDirection,terminal_negative ha,terminal_negative hb,Bool.false_and]
  apply forall₂_sort (forall₂_append ht he)
  intro a b a' b' hab hab'
  simp only [hab.1.per,hab'.1.per]

end CriticalFK.P843

#print axioms CriticalFK.P843.Gap2_of
