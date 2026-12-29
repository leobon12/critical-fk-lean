import CriticalFK.P659Directions

/-! P659: matching every address of the two finite fan encodings. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

def ChildRel (S : Across x y) (twist : Bool)
    (c : FanCaller (ST1.representative x.1.1)) (d : FanCaller (ST1.representative y.1.1)) : Prop :=
  CallerRel S twist c d ∧ (0<c.disk.filling.1 → callerDirection x c=callerDirection y d)

theorem children_direction (hM : Marked S twist) (h : CallerRel S twist c d)
    (hv : CallerValid c) (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) :
    List.Forall₂ (ChildRel S twist) (callerChildren x c) (callerChildren y d) := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [children_zero hv hp,children_zero hv' (h.per.trans hp)]; exact .nil
  have ht : List.Forall₂ (ChildRel S twist)
      ((callerTrace x c).map (detachedCaller x c))
      ((callerTrace y d).map (detachedCaller y d)) := by
    apply forall₂_map (forall₂_members (h.trace hv hv' hc hd))
    intro a b he
    refine ⟨detached_related hM h hp he.2.2,?_⟩
    intro hp'
    have heq : (detachedCaller x c a).disk=a.child := by
      unfold detachedCaller
      cases a.step
      · dsimp only; split_ifs <;> rfl
      · rfl
    rw [heq] at hp'
    exact detached_direction hc hd he.1 he.2.1 he.2.2 hp'
  have he : List.Forall₂ (ChildRel S twist)
      (terminalCaller x c).toList (terminalCaller y d).toList := by
    apply option_rel_list
    apply option_rel_enrich (terminal_related h hv hv' hc hd)
    intro a b ha hb hab
    refine ⟨hab,fun _ => ?_⟩
    simp only [callerDirection,terminal_negative ha,terminal_negative hb,Bool.false_and]
  apply forall₂_sort (forall₂_append ht he)
  intro a b a' b' hab hab'
  simp only [hab.1.per,hab'.1.per]

theorem descend_related (hM : Marked S twist) (a : List ℕ)
    (h : CallerRel S twist c d) (hv : CallerValid c) (hv' : CallerValid d)
    (hc : Located c.disk) (hd : Located d.disk)
    {e' : FanCaller (ST1.representative y.1.1)} (he' : descendCaller y d a=some e') :
    ∃ e, descendCaller x c a=some e ∧ CallerRel S twist e e' ∧ CallerValid e ∧
      Located e.disk ∧ CallerValid e' ∧ Located e'.disk ∧
      (a≠[] → 0<e.disk.filling.1 → callerDirection x e=callerDirection y e') := by
  induction a generalizing c d with
  | nil =>
    cases he'
    exact ⟨c,rfl,h,hv,hc,hv',hd,fun hn => (hn rfl).elim⟩
  | cons i a ih =>
    simp only [descendCaller,Option.bind_eq_some_iff] at he'
    obtain ⟨f',hf',he'⟩ := he'
    obtain ⟨f,hf,hff⟩ := option_rel_right
      (forall₂_get (children_direction hM h hv hv' hc hd) i) hf'
    have hfv := child_valid hv (List.mem_of_getElem? hf)
    have hf'v := child_valid hv' (List.mem_of_getElem? hf')
    have hfl := child_located hc (List.mem_of_getElem? hf)
    have hf'l := child_located hd (List.mem_of_getElem? hf')
    obtain ⟨e,he,hee,hev,hel,he'v,he'l,hdir⟩ := ih hff.1 hfv hf'v hfl hf'l he'
    refine ⟨e,?_,hee,hev,hel,he'v,he'l,?_⟩
    · simp only [descendCaller,hf,bind,Option.bind]; exact he
    · intro hn hp
      cases a with
      | nil => cases he; cases he'; exact hff.2 hp
      | cons j a => exact hdir (by simp) hp

theorem sameCaller_of_related (hM : Marked S twist) (h : CallerRel S twist c d)
    (hv : CallerValid c) (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk)
    (hp : 0<c.disk.filling.1) : SameCaller x y c d S.rel := by
  refine ⟨h.disks,h.source.symm,h.fresh.symm,h.positive.symm,
    (h.split hv hv').symm,h.steps hv hv' hc hd,?_,h.pool hp⟩
  exact (hM.seeds c.disk d.disk h.disks h.blue hp).1

#print axioms descend_related
#print axioms sameCaller_of_related
end CriticalFK.P659
