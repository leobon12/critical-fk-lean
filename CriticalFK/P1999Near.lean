import CriticalFK.P1999Below
import CriticalFK.P1291Resume
import CriticalFK.P946
import CriticalFK.P661Node

/-! P1999: one map, two tapes which differ in the source seed of one disk R only. Callers which have lost a slot of R do not read this seed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 I01 P526 P656 P659 P1948

variable {k : ℕ} {y0 : ST1.Sample (ST4.size k)} {u v : Seeds} {R : EmbeddedDisk (representative y0.1)}

/-- Equal seeds, except for the source seed of the key K. -/
def But (K : List ℕ) (u v : Seeds) : Prop := ∀ q : SeedKey, q ≠ (1,K,0) → v q = u q

theorem But.sign {K} (h : But K u v) (t) : physicalDirection (k := k) (y0,v) t = physicalDirection (k := k) (y0,u) t := by
  have e := h (0,[],physicalLoopKey (representative y0.1) t) (fun h => absurd (congrArg Prod.fst h) (by simp))
  simp only [physicalDirection, loopSign, e]
theorem But.target {K} (h : But K u v) (l j) : targetSeed v l j = targetSeed u l j :=
  h _ (fun h => absurd (congrArg Prod.fst h) (by simp))
theorem But.source {K} (h : But K u v) {l} (hl : l ≠ K) : sourceSeed v l = sourceSeed u l :=
  h _ (fun h => hl (congrArg (fun q : SeedKey => q.2.1) h))

variable {c d : FanCaller (representative y0.1)}

/-- Same list of targets, same eligible slots, same active slot: same target. -/
theorem same_targets (hs : But R.key u v) (h1 : d.poolKey = c.poolKey) (h2 : d.originalRim = c.originalRim) (h3 : ∀ t, t ∈ d.eligible ↔ t ∈ c.eligible)
    (h4 : d.active = c.active) : d.targetAt (k := k) (y0,v) = c.targetAt (k := k) (y0,u) ∧ d.target (k := k) (y0,v) = c.target (k := k) (y0,u) := by
  have e1 : d.targetAt (k := k) (y0,v) = c.targetAt (k := k) (y0,u) := by
    funext j
    unfold FanCaller.targetAt
    dsimp only
    rw [h1, hs.target]
    exact congrArg (fun r : List ℕ => (cyclicSlot r.length (targetSeed u c.poolKey j)).bind fun i => r[i.val]?) h2
  refine ⟨e1, ?_⟩
  unfold FanCaller.target
  simp only [e1, h3, h4]

variable (R) in
/-- The same caller below R, up to the order of the eligible slots. -/
structure Near (c d : FanCaller (representative y0.1)) : Prop where
  disk : d.disk = c.disk
  pool : d.poolKey = c.poolKey
  rim : d.originalRim = c.originalRim
  src : d.sourceIndex = c.sourceIndex
  fresh : d.fresh = c.fresh
  pos : d.positive = c.positive
  elig : ∀ t, t ∈ d.eligible ↔ t ∈ c.eligible
  lost : P843.Lost R c.disk
  faith : Faith c.disk
  loc : Located c.disk

/-- What is needed of a caller and its copy to pass to the children. -/
structure Steps (u v : Seeds) (R : EmbeddedDisk (representative y0.1)) (c d : FanCaller (representative y0.1)) : Prop where
  pool : d.poolKey = c.poolKey
  rim : d.originalRim = c.originalRim
  elig : ∀ t, t ∈ d.eligible ↔ t ∈ c.eligible
  act : d.active = c.active
  trace : callerTrace (k := k) (y0,v) d = callerTrace (k := k) (y0,u) c
  below : c.disk = R ∨ P843.Lost R c.disk
  faith : Faith c.disk
  loc : Located c.disk
  idle : callerTrace (k := k) (y0,u) c = [] → d.disk = c.disk ∧ P843.Lost R c.disk

theorem filter_empty {l l' : List ℕ} (h : ∀ t, t ∈ l' ↔ t ∈ l) (p : ℕ → Prop) [DecidablePred p] :
    (∀ t, t ∈ l'.filter (fun a => decide (p a)) ↔ t ∈ l.filter (fun a => decide (p a))) ∧
      (l'.filter (fun a => decide (p a)) = [] ↔ l.filter (fun a => decide (p a)) = []) := by
  have h1 : ∀ t, t ∈ l'.filter (fun a => decide (p a)) ↔ t ∈ l.filter (fun a => decide (p a)) := fun t => by simp [h]
  refine ⟨h1, ?_⟩
  simp only [List.eq_nil_iff_forall_not_mem, h1]

theorem fresh_near (hs : But R.key u v) {D : EmbeddedDisk (representative y0.1)} (hD : P843.Lost R D) (hf : Faith D) (hl : Located D) (b : Bool) :
    Near R (freshCaller (k := k) (y0,u) D b) (freshCaller (k := k) (y0,v) D b) := by
  have : freshCaller (k := k) (y0,v) D b = freshCaller (k := k) (y0,u) D b := by
    simp only [freshCaller, hs.source hD.key_ne]
  rw [this]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl, hD, hf, hl⟩

theorem raw_near (hs : But R.key u v) (H : Steps (k := k) u v R c d) :
    List.Forall₂ (Near R) (rawChildren (k := k) (y0,u) c) (rawChildren (k := k) (y0,v) d) := by
  have hT := (same_targets (k := k) hs H.pool H.rim H.elig H.act).2
  have hin : ∀ a ∈ callerTrace (k := k) (y0,u) c, (P843.Lost R a.child ∧ Faith a.child ∧ Located a.child) ∧
      (P843.Lost R a.after.disk ∧ Faith a.after.disk ∧ Located a.after.disk) := fun a ha => by
    have h1 := P843.caller_trace_lost H.below ha
    have h2 := (caller_points H.faith H.loc).1 a ha
    obtain ⟨z, hz, hza⟩ := caller_event_located H.loc ha
    have h3 := event_located hz hza
    exact ⟨⟨h1.1, h2.1, h3.1⟩, h1.2, h2.2, h3.2⟩
  unfold rawChildren
  rw [H.trace]
  refine forall₂_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun a ha => ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hin a ha
    unfold detachedCaller
    cases a.step with
    | face s runs => exact fresh_near hs h1 h2 h3 true
    | bridge s j =>
      dsimp only
      obtain ⟨e1, e2⟩ := filter_empty H.elig (· ∈ a.child.boundary)
      by_cases h0 : c.eligible.filter (· ∈ a.child.boundary) = []
      · rw [ite_eq_left h0, ite_eq_left (e2.2 h0)]; exact fresh_near hs h1 h2 h3 false
      · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (e2.1 h))]
        exact ⟨rfl, H.pool, H.rim, rfl, rfl, rfl, e1, h1, h2, h3⟩
  · unfold terminalCaller
    rw [hT, H.trace]
    cases ht : c.target (k := k) (y0,u) with
    | none => exact .nil
    | some t =>
      simp only [bind, Option.bind]
      have hD : ((((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD d.disk =
          (((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD c.disk) ∧
          P843.Lost R ((((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD c.disk) ∧
          Faith ((((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD c.disk) ∧
          Located ((((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD c.disk) := by
        cases hl : (callerTrace (k := k) (y0,u) c).getLast? with
        | none =>
          have := H.idle (List.getLast?_eq_none_iff.1 hl)
          exact ⟨this.1, this.2, H.faith, H.loc⟩
        | some a => exact ⟨rfl, (hin a (List.mem_of_getLast? hl)).2⟩
      obtain ⟨h0, h1, h2, h3⟩ := hD
      rw [h0, H.act]
      generalize (((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.disk)).getD c.disk = D at h1 h2 h3 ⊢
      generalize (((callerTrace (k := k) (y0,u) c).getLast?).map (·.after.frame.active)).getD c.active = A
      obtain ⟨e1, e2⟩ := filter_empty H.elig (fun u => u ≠ t ∧ u ∈ D.boundary)
      by_cases h4 : c.eligible.filter (fun u => u ≠ t ∧ u ∈ D.boundary) = []
      · rw [ite_eq_left h4, ite_eq_left (e2.2 h4)]; exact .nil
      · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (e2.1 h))]
        exact .cons ⟨rfl, H.pool, H.rim, rfl, rfl, rfl, e1, h1, h2, h3⟩ .nil

theorem Near.active (N : Near R c d) : d.active = c.active := by unfold FanCaller.active; rw [N.disk, N.src]

theorem route_congr (hs : But R.key u v) (D) (a b) : routeTrace (k := k) (y0,v) D a b = routeTrace (k := k) (y0,u) D a b :=
  P800.peelTrace_congr y0 v u hs.sign _ _

theorem Near.steps (hs : But R.key u v) (N : Near R c d) : Steps (k := k) u v R c d := by
  have hT := (same_targets (k := k) hs N.pool N.rim N.elig N.active).2
  refine ⟨N.pool, N.rim, N.elig, N.active, ?_, .inr N.lost, N.faith, N.loc, fun _ => ⟨N.disk, N.lost⟩⟩
  unfold callerTrace
  rw [hT, N.disk, N.src]
  cases c.target (k := k) (y0,u) with
  | none => rfl
  | some t => exact route_congr hs _ _ _

theorem near_node (hs : But R.key u v) (N : Near R c d) (b : ℕ) (P unit : ℝ) :
    callerNode (k := k) (y0,u) c b P unit = callerNode (k := k) (y0,v) d b P unit := by
  obtain ⟨t1, t2⟩ := same_targets (k := k) hs N.pool N.rim N.elig N.active
  have t3 := (N.steps (k := k) hs).trace
  have t4 : callerDirection (k := k) (y0,v) d = callerDirection (k := k) (y0,u) c := by
    unfold callerDirection; rw [N.pos, N.disk, hs.sign]
  have t5 : callerPath (k := k) (y0,v) d P = callerPath (k := k) (y0,u) c P := by
    unfold callerPath; rw [t2, t3, N.active, N.disk, N.src]
  have t6 : sourceSeed v c.disk.key = sourceSeed u c.disk.key := hs.source N.lost.key_ne
  unfold callerNode
  rw [t1, t3, t4, t5, N.pos, N.fresh, N.disk]
  simp only [t6]

theorem near_kids (hs : But R.key u v) (H : Steps (k := k) u v R c d) :
    List.Forall₂ (Near R) (callerChildren (k := k) (y0,u) c) (callerChildren (k := k) (y0,v) d) := by
  apply forall₂_sort (raw_near hs H)
  intro a b a' b' hab hab'
  simp only [hab.disk, hab'.disk]

/-- Equal nodes at all addresses. -/
theorem near_tree (hs : But R.key u v) (N : Near R c d) (a : List ℕ) (b : ℕ) (P unit : ℝ) :
    (descendCaller (k := k) (y0,u) c a).map (fun e => callerNode (k := k) (y0,u) e b P unit) =
      (descendCaller (k := k) (y0,v) d a).map (fun e => callerNode (k := k) (y0,v) e b P unit) := by
  induction a generalizing c d with
  | nil => simp only [descendCaller, Option.map_some, near_node hs N]
  | cons i a ih =>
    have hr := forall₂_get (near_kids hs (N.steps hs)) i
    simp only [descendCaller]
    cases h1 : (callerChildren (k := k) (y0,u) c)[i]? <;> cases h2 : (callerChildren (k := k) (y0,v) d)[i]? <;> rw [h1, h2] at hr
    · rfl
    · cases hr
    · cases hr
    · cases hr with
      | some hr => exact ih hr
end CriticalFK.P1999
