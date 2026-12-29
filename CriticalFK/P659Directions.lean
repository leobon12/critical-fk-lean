import CriticalFK.P659Children

/-! P659: directions at positive births are the physical coin of the exposed ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656 P490 F14

theorem face_outer_direction {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk) (hv : z.Valid)
    {s : Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative x.1.1)}
    (hC : Placed C) (hp : 0<C.filling.1) (h : EmbeddedFace x z s runs C R) :
    s=if physicalDirection x C.outerFlag then .right else .left := by
  obtain ⟨hk,hsum,hper,e,hm,hCd,hRd,hb,hrb,i,u,hu,hs,_⟩ := h
  obtain ⟨T,r,hr⟩ := valid_rooted hv
  have hJ := hr.join hv.1 hm
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hq := valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hq
    omega)
  have hper' : R.filling.1+2=T.1+ct (runWord s runs) true (runWord s runs).length := by
    rw [run_true,hr.per]; exact hper
  obtain ⟨a,ha⟩ := bd_exists C.filling.2 hp 0
  have hbase := face_slot_inner H hJ hper' (show Slot C.filling.2 a from ⟨0,ha⟩)
  obtain ⟨⟨j,b⟩,hj⟩ := hbase.2.1
  have hnext := (hz.reroot hr.1.choose_spec).next _ hbase.1
  change z.disk.dart (r (diskNext T.2 ((e.trans r.symm) (.inl (.inl (.inl a)))))) =
    tutteNext _ (z.disk.dart (r ((e.trans r.symm) (.inl (.inl (.inl a)))))) at hnext
  rw [hj] at hnext
  change z.disk.dart (r ((e.trans r.symm) (.inr (j,b))))=
    tutteNext _ (z.disk.dart (r ((e.trans r.symm) (.inl (.inl (.inl a)))))) at hnext
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hnext
  rw [← hCd] at hnext
  have htri : ∃ q, C.dart a=.inr q := by
    cases hd : C.dart a with
    | inl t => exact ((show Slot C.filling.2 a from ⟨0,ha⟩).uncrossed ((hC.cross a).2 ⟨t,hd⟩)).elim
    | inr q => exact ⟨q,rfl⟩
  obtain ⟨q,hq⟩ := htri
  have ho : C.outerFlag=triangleFlag _ q := by simp [EmbeddedDisk.outerFlag,ha,hq]
  have ht : z.disk.dart (e (.inr (j,b)))=.inl C.outerFlag := by
    rw [hnext,hq,ho]; rfl
  have he := face_ring_keys hz hm i ((runWord s runs)[i]) j b
  rw [hu,ht] at he
  change physicalLoopKey _ u=physicalLoopKey _ C.outerFlag at he
  unfold physicalDirection at hs ⊢
  rw [he] at hs
  exact hs

theorem event_face_direction {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a)
    {s : Side} {runs : List ℕ} (hs : a.step=.face s runs) (hp : 0<a.child.filling.1) :
    s=if physicalDirection x a.child.outerFlag then .right else .left := by
  have hm := ha.2.2.2.2
  rw [hs] at hm
  cases hi : a.instruction with
  | bridge s j paired => rw [hi] at hm; cases hm
  | face s' degree replacement coincide =>
    rw [hi] at hm
    exact face_outer_direction hz ha.1 (event_placed hz.toPlaced ha).1 hp hm.2.2.1

theorem trace_event_located {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : a∈peelTrace x fuel z) :
    ∃ z, Located z.disk ∧ IsPeelEvent x z a := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some b =>
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨z,hz,nextPeel_some hn⟩
      · exact ih (event_located hz (nextPeel_some hn)).2 ha

theorem caller_event_located {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (ST1.representative x.1.1)} (hc : Located c.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : a∈callerTrace x c) :
    ∃ z, Located z.disk ∧ IsPeelEvent x z a := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_event_located _ hc ha

theorem terminal_negative {k : ℕ} {x : FiniteSample k}
    {c d : FanCaller (ST1.representative x.1.1)} (h : terminalCaller x c=some d) :
    d.positive=false := by
  unfold terminalCaller at h
  cases ht : c.target x with
  | none => simp [ht] at h
  | some t =>
    simp only [ht,bind,Option.bind] at h
    split_ifs at h
    cases h
    rfl

theorem detached_direction {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
    {S : Across x y} {twist : Bool}
    {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}
    (hc : Located c.disk) (hd : Located d.disk)
    {a : PeelEvent (ST1.representative x.1.1)} {b : PeelEvent (ST1.representative y.1.1)}
    (ha : a∈callerTrace x c) (hb : b∈callerTrace y d) (he : EventRel S twist a b)
    (hp : 0<a.child.filling.1) :
    callerDirection x (detachedCaller x c a)=callerDirection y (detachedCaller y d b) := by
  cases hs : a.step with
  | bridge s j =>
    simp only [detachedCaller,← he.1,hs]
    split_ifs <;> rfl
  | face s runs =>
    obtain ⟨z,hz,hza⟩ := caller_event_located hc ha
    obtain ⟨z',hz',hzb⟩ := caller_event_located hd hb
    have hq : 0<b.child.filling.1 := by rw [← he.2.1.choose]; exact hp
    have h1 := event_face_direction hz hza hs hp
    have h2 := event_face_direction hz' hzb (he.1.symm.trans hs) hq
    have hdir : physicalDirection x a.child.outerFlag=physicalDirection y b.child.outerFlag := by
      cases h1' : physicalDirection x a.child.outerFlag <;>
        cases h2' : physicalDirection y b.child.outerFlag <;> simp_all
    simpa only [detachedCaller,← he.1,hs,freshCaller,callerDirection,Bool.true_and] using hdir

#print axioms detached_direction
end CriticalFK.P659
