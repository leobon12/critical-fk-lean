import CriticalFK.P1893Class
import CriticalFK.P1971Final

/-! P1982: one map, two tapes which differ only in the target lists, and every reader finds the same target. Then all callers of the
chart are the same callers, and a reader has the same trace. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1982
open I01 S03 S08 P656 P873 P1920
open P1302 (callers entered readsTarget setTape childStep targetIndex)

/-- The new tape u for the chart x. -/
structure Retape (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (u : Seeds) : Prop where
  whole : H22.Whole c P m x
  seeds : ∀ q : SeedKey, q.1 ≠ 2 → u q = x.2.1.2 q
  aim : ∀ a, readsTarget c a → ∀ d, mosaicCaller x a = some d →
    targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d ∧ d.target (setTape x u).2.1 = d.target x.2.1

section traces
variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds}

theorem next_same (h : ∀ i, loopSign u i = loopSign v i) (z : PeelState (ST1.representative y.1)) :
    nextPeel (k := k) (y, u) z = nextPeel (k := k) (y, v) z := by
  have hd : physicalDirection (k := k) (y, u) = physicalDirection (k := k) (y, v) := funext fun t => h _
  have : IsPeelEvent (k := k) (y, u) z = IsPeelEvent (k := k) (y, v) z := by
    funext a
    unfold IsPeelEvent EmbeddedFace
    rw [hd]
  unfold nextPeel
  rw [this]

theorem trace_same (h : ∀ i, loopSign u i = loopSign v i) (fuel : ℕ) : ∀ z : PeelState (ST1.representative y.1),
    peelTrace (k := k) (y, u) fuel z = peelTrace (k := k) (y, v) fuel z := by
  induction fuel with
  | zero => intro z; rfl
  | succ n ih =>
    intro z
    simp only [peelTrace, next_same h z]
    cases nextPeel (k := k) (y, v) z with
    | none => rfl
    | some a => exact congrArg _ (ih _)

theorem callerTrace_same (h : ∀ i, loopSign u i = loopSign v i) {d : FanCaller (ST1.representative y.1)}
    (ht : d.target (k := k) (y, u) = d.target (k := k) (y, v)) : callerTrace (k := k) (y, u) d = callerTrace (k := k) (y, v) d := by
  unfold callerTrace
  rw [ht]
  cases d.target (k := k) (y, v) with
  | none => rfl
  | some t => exact trace_same h _ _

theorem fresh_same (h : ∀ K, sourceSeed u K = sourceSeed v K) (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    freshCaller (k := k) (y, u) D b = freshCaller (k := k) (y, v) D b := by
  unfold freshCaller
  simp only [h]

theorem detached_same (h : ∀ K, sourceSeed u K = sourceSeed v K) (d : FanCaller (ST1.representative y.1)) (e) :
    detachedCaller (k := k) (y, u) d e = detachedCaller (k := k) (y, v) d e := by
  unfold detachedCaller
  simp only [fresh_same h]

/-- One step of the descent as a function of the trace. -/
def down {A B : Type*} (st : A → F14.Step) (K : ℕ) (tr : List A) (f : A → B) (s : ℕ) : Option B :=
  (Encodable.decode (α := Bool × ℚ × ℕ) s).bind fun q =>
    if q.2.1 ≤ 0 then none else
      (((List.range tr.length).filter fun j => match (tr[j]?).map st with
          | some (.bridge _ k) => !q.1 ∧ (q.2.1:ℝ) * K < k
          | some (.face _ runs) => q.1 ∧ (q.2.1:ℝ) * K < max runs.length runs.sum
          | none => false)[q.2.2]?).bind fun j => (tr[j]?).bind fun e => some (f e)

theorem descend_one (x : PalmSample) (d) (s : ℕ) : descendMosaicCaller x d [s] =
    down (·.step) (palmBlue x) (callerTrace x.2.1 d) (detachedCaller x.2.1 d) s := by
  simp only [descendMosaicCaller]
  rfl
end traces

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds} (S : Retape c P m x u)
include S

theorem coin (i : ℕ) : loopSign u i = loopSign x.2.1.2 i := by
  unfold loopSign; rw [S.seeds _ (by decide : (0 : Fin 6) ≠ 2)]

theorem source (K : List ℕ) : sourceSeed u K = sourceSeed x.2.1.2 K := S.seeds _ (by decide : (1 : Fin 6) ≠ 2)

theorem reader_trace {a : S12.Address} (hr : readsTarget c a) {d} (hd : mosaicCaller x a = some d) :
    callerTrace (setTape x u).2.1 d = callerTrace x.2.1 d :=
  callerTrace_same (k := x.1) (y := x.2.1.1) (coin S) (S.aim a hr d hd).2

/-- **All callers of the chart are the same.** -/
theorem caller_same (n : ℕ) : ∀ a ∈ callers c, a.length = n → mosaicCaller (setTape x u) a = mosaicCaller x a := by
  induction n with
  | zero =>
    intro a _ hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
      congrArg some (fresh_same (k := x.1) (y := x.2.1.1) (source S) pair.1 true))
  | succ n ih =>
    intro a ha hn
    rcases P1311.address_cases a with rfl | rfl | ⟨b, s, rfl⟩
    · simp at hn
    · exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
        congrArg some (fresh_same (k := x.1) (y := x.2.1.1) (source S) pair.2 true))
    · have hbc := P1596.child_mem ha
      have hb := ih b hbc (by rw [child_length] at hn; omega)
      have hr : readsTarget c b := by
        have := child_reads S.whole ha (P1596.child_ne b s).1 (P1596.child_ne b s).2
        rwa [P1596.child_drop] at this
      obtain ⟨d, hd⟩ := caller_some S.whole hbc
      have ht := reader_trace S hr hd
      have hdet : detachedCaller (setTape x u).2.1 d = detachedCaller x.2.1 d :=
        funext fun e => detached_same (k := x.1) (y := x.2.1.1) (source S) d e
      have h1 : descendMosaicCaller (setTape x u) d [s] = descendMosaicCaller x d [s] := by
        refine (descend_one (setTape x u) d s).trans (Eq.trans ?_ (descend_one x d s).symm)
        exact congrArg₂ (fun (tr : List (PeelEvent (ST1.representative x.2.1.1.1))) f => down (·.step) (palmBlue x) tr f s) ht hdet
      rw [mosaicCaller_child, mosaicCaller_child, hb, hd]
      exact h1

theorem caller_eq {a : S12.Address} (ha : a ∈ callers c) : mosaicCaller (setTape x u) a = mosaicCaller x a := caller_same S _ a ha rfl

theorem trace_eq {a : S12.Address} (hr : readsTarget c a) : mosaicTrace (setTape x u) a = mosaicTrace x a := by
  have ha := reads_mem hr
  obtain ⟨d, hd⟩ := caller_some S.whole ha
  have h1 : mosaicTrace (setTape x u) a = callerTrace (setTape x u).2.1 d := by rw [mosaicTrace, caller_eq S ha, hd]; rfl
  have h2 : mosaicTrace x a = callerTrace x.2.1 d := by rw [mosaicTrace, hd]; rfl
  rw [h2]; exact h1.trans (reader_trace S hr hd)

theorem state_eq {a : S12.Address} (hr : readsTarget c a) (j : ℕ) : mosaicState (setTape x u) a j = mosaicState x a j := by
  have ha := reads_mem hr
  obtain ⟨d, hd⟩ := caller_some S.whole ha
  unfold mosaicState
  rw [caller_eq S ha, hd]
  simp only [bind, Option.bind]
  split_ifs with h0
  · exact congrArg (fun o : Option ℕ => some (PeelState.mk d.disk
      (frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (o.getD d.active))))) (S.aim a hr d hd).2
  · exact congrArg (fun l : List (PeelEvent (ST1.representative x.2.1.1.1)) => (l[j-1]?).map (·.after)) (reader_trace S hr hd)

theorem jumps_eq {a : S12.Address} (hr : readsTarget c a) (K : ℝ) (ε : ℚ) (f : Bool) :
    mosaicJumpIndices (setTape x u) a K ε f = mosaicJumpIndices x a K ε f :=
  congrArg (fun l : List (PeelEvent (ST1.representative x.2.1.1.1)) => (List.range l.length).filter fun i =>
    match ((l[i]?).map (fun e : PeelEvent (ST1.representative x.2.1.1.1) => e.step) : Option F14.Step) with
    | some (.bridge _ j) => !f ∧ (ε:ℝ)*K < j
    | some (.face _ runs) => f ∧ (ε:ℝ)*K < max runs.length runs.sum
    | none => false) (trace_eq S hr)

theorem jump_eq {a : S12.Address} (hr : readsTarget c a) (K : ℝ) (ε : ℚ) (f : Bool) (r : ℕ) :
    mosaicJump (setTape x u) a K ε f r = mosaicJump x a K ε f r := by
  have h1 := jumps_eq S hr K ε f
  have h2 := trace_eq S hr
  unfold mosaicJump
  rw [h1]
  exact congrArg (fun l : List (PeelEvent (ST1.representative x.2.1.1.1)) => ((mosaicJumpIndices x a K ε f)[r]?).bind fun i =>
    (l[i]?).bind fun e => some (i, e)) h2

/-- A jump request reads its caller. -/
theorem jump_reads {j : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[j]? = some r) (hr : r.isJump = true) : readsTarget c r.address :=
  ⟨r, List.mem_of_getElem? hi, rfl, (by intro h; rw [h] at hr; cases hr), (by intro s t h; rw [h] at hr; cases hr)⟩

theorem designated_eq (a : S12.Address) (j : ℕ) : designatedStep (setTape x u) P (mosaicRequests c.key.requests) m a j =
    designatedStep x P (mosaicRequests c.key.requests) m a j := by
  unfold designatedStep
  cases hq : (mosaicRequests c.key.requests)[j]? with
  | none => rfl
  | some r =>
    cases r with
    | bridge b ε | face b ε | chunk b ε s t =>
      dsimp only
      split_ifs with hb
      · subst hb
        exact congrArg (fun l : List ℕ => l[m.2[j]?.getD 0]?) (jumps_eq S (jump_reads S hq rfl) _ _ _)
      · rfl
    | _ => rfl

theorem time_eq {a : S12.Address} {t : MosaicTime} (h : t ≠ .stop ∨ readsTarget c a) :
    requestStep (setTape x u) P (mosaicRequests c.key.requests) m a t = requestStep x P (mosaicRequests c.key.requests) m a t := by
  cases t with
  | stop => exact congrArg List.length (trace_eq S (h.resolve_left fun h => h rfl))
  | beforeJump i | afterJump i => simp only [requestStep, designated_eq S]
  | _ => rfl

theorem valid_time {a : S12.Address} {t : MosaicTime} (h : ValidTime x P (mosaicRequests c.key.requests) m a t) :
    ValidTime (setTape x u) P (mosaicRequests c.key.requests) m a t :=
  ⟨h.1, h.2.1, fun i hi => by rw [designated_eq S]; exact h.2.2 i hi⟩

theorem child_eq {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : childStep (setTape x u) b = childStep x b := by
  have hr := child_reads S.whole hb h1 h2
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs, P1596.child_step, P1596.child_step]
  refine congrArg (Option.bind _) (funext fun q => ?_)
  split_ifs
  · rfl
  · exact congrArg (fun l : List ℕ => l[q.2.2]?) (jumps_eq S hr _ _ _)

theorem entered_eq (a : S12.Address) : entered c (setTape x u) a = entered c x a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact child_eq S hb h.1 h.2.1
  · rfl

theorem prefix_mem {a : S12.Address} (ha : a ∈ callers c) (j : ℕ) : a.take j ∈ callers c := by
  by_cases h : a.take j = []
  · rw [h]; exact blue_used S.whole
  · obtain ⟨r, hr, h1⟩ := P1596.mem_callers.1 ha
    exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨(List.take_prefix _ _).trans (P1596.mem_ancestors.1 h1).1, .inl h⟩⟩

theorem birth_eq {a : S12.Address} (ha : a ∈ callers c) : poolBirth (setTape x u) a = poolBirth x a := by
  obtain ⟨d, hd⟩ := caller_some S.whole ha
  rw [P1404.poolBirth_eq hd, P1404.poolBirth_eq (x := setTape x u) ((caller_eq S ha).trans hd)]
  refine congrArg (fun o : Option ℕ => a.take (o.getD a.length)) (List.find?_congr fun j _ => ?_)
  rw [caller_eq S (prefix_mem S ha j)]; rfl

theorem index_eq {a : S12.Address} (hr : readsTarget c a) : targetPoolIndex (setTape x u) a = targetPoolIndex x a := by
  obtain ⟨d, hd⟩ := caller_some S.whole (reads_mem hr)
  rw [← P1598.index_eq hd, ← P1598.index_eq (x := setTape x u) ((caller_eq S (reads_mem hr)).trans hd)]
  exact (S.aim a hr d hd).1

theorem marks_eq : chartMarkKeys (setTape x u) c.key.requests = chartMarkKeys x c.key.requests := by
  unfold chartMarkKeys
  refine congrArg List.dedup ?_
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
  split
  · rfl
  · rfl
  · rename_i h1 h2
    have h4 : readsTarget c r.address := ⟨r, hr, rfl, fun h => h1 _ h, fun s v h => h2 s v h⟩
    unfold callerMarkKeys
    rw [birth_eq S (reads_mem h4), index_eq S h4]

end CriticalFK.P1982
