import CriticalFK.P2164Defs
import CriticalFK.P2126Frames
import CriticalFK.P1982Pieces
import CriticalFK.P1982Same

/-! P2164: one map, two tapes which differ only in the target lists, and every reader finds the same target. The lemmas of `P1982Tape` and
`P1982Pieces`, word for word, but for a chart which is only `Realized` and `Started` (there: `H22.Whole`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2164
open I01 S03 S08 P656 P873 P865 P564 P2126
open P1404 (Soft isFresh diskOf rel_pairwise rel_mem rel_mem')
open P1302 (callers entered readsTarget setTape childStep targetIndex)
open P1982 (Rel rel_pred trace_same callerTrace_same fresh_same detached_same down descend_one frame_active)
open P1920 (reads_mem freshAt freshAt_eq)

/-- What is known of the chart. -/
def Base (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop := c.Realized x P m ∧ Started c

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds}

theorem blue_used (hx : Base c P m x) : ([] : S12.Address) ∈ callers c := by
  have A := P865.adm_of hx.1.1
  obtain ⟨pair, hp⟩ := P1597.cut_exists A
  obtain ⟨j, hj, -⟩ := P865.central_full A hp ⟨0, (P865.central_panel hp).1⟩
  obtain ⟨t, u, hj⟩ := P865.mem_centrals.mp hj
  exact P1596.mem_callers.2 ⟨_, List.mem_of_getElem? hj, P1596.mem_ancestors.2 ⟨List.nil_prefix, .inr (by simp [MosaicRequest.address])⟩⟩

theorem root_some (hx : Base c P m x) : (∃ d, mosaicCaller x [] = some d) ∧ ∃ d, mosaicCaller x [0] = some d := by
  obtain ⟨pair, hp⟩ := P1597.cut_exists (P865.adm_of hx.1.1)
  unfold mosaicCaller
  rw [hp]
  exact ⟨⟨_, rfl⟩, _, rfl⟩

theorem caller_some (hx : Base c P m x) {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨r, hr, h1⟩ := P1596.mem_callers.1 h
  by_cases hc : ∃ s t, r = .central s t
  · obtain ⟨s, t, rfl⟩ := hc
    have : a = [] := List.prefix_nil.1 (P1596.mem_ancestors.1 h1).1
    rw [this]; exact (root_some hx).1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨d, hd⟩ := P865.caller_of ((P865.adm_of hx.1.1).valid j _ hj) hc
  obtain ⟨d', hd', -⟩ := P865.under_some (P1597.mem_ancestors.1 h1) hd
  exact ⟨d', hd'⟩

theorem child_reads (hx : Base c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : readsTarget c b.dropLast := by
  obtain ⟨r, hr, h3⟩ := P1596.mem_callers.1 hb
  have hp := (P1596.mem_ancestors.1 h3).1
  have hl : b.dropLast.length < b.length := by
    have := List.length_pos_of_ne_nil h1
    rw [List.length_dropLast]; omega
  have ha : b.dropLast <+: r.address := (List.dropLast_prefix b).trans hp
  rcases hx.2 _ ⟨r, hr, ha⟩ with ⟨u, hu⟩ | ⟨-, h⟩
  · exact ⟨_, hu, rfl, by simp, by simp⟩
  · exfalso
    have hle := hp.length_le
    rcases h r hr ha with h | ⟨t, u, h⟩ | ⟨h, l, h'⟩
    · rw [h] at hle; simp only [MosaicRequest.address] at hle; omega
    · rw [h] at hle; simp only [MosaicRequest.address, List.length_nil] at hle; omega
    · refine h2 ?_
      obtain ⟨s, rfl⟩ : ∃ s, b = [s] := by
        rcases b with _ | ⟨s, _ | ⟨s', b⟩⟩
        · exact absurd rfl h1
        · exact ⟨s, rfl⟩
        · simp at h
      rw [h'] at hp
      rw [(List.cons_prefix_cons.1 hp).1]

/-- The new tape u for the chart x. -/
structure Turn (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (u : Seeds) : Prop where
  whole : Base c P m x
  seeds : ∀ q : SeedKey, q.1 ≠ 2 → u q = x.2.1.2 q
  aim : ∀ a, readsTarget c a → ∀ d, mosaicCaller x a = some d →
    targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d ∧ d.target (setTape x u).2.1 = d.target x.2.1

variable (S : Turn c P m x u)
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

omit S in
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
        exact congrArg (fun l : List ℕ => l[m.2[j]?.getD 0]?) (jumps_eq S (jump_reads hq rfl) _ _ _)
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

theorem index_eq {a : S12.Address} (hr : readsTarget c a) : targetPoolIndex (setTape x u) a = targetPoolIndex x a := by
  obtain ⟨d, hd⟩ := caller_some S.whole (reads_mem hr)
  rw [← P1598.index_eq hd, ← P1598.index_eq (x := setTape x u) ((caller_eq S (reads_mem hr)).trans hd)]
  exact (S.aim a hr d hd).1

end CriticalFK.P2164
