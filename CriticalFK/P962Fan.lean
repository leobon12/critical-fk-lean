import CriticalFK.P962Discrete

/-! P962: the fan interpreter at a fixed finite map reads its tape measurably, and
never reads the area marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P962
open I01

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem direction_disc (t : ST1.Flag (ST4.size k)) :
    Disc (fun u : Seeds => physicalDirection (y,u) t) := by
  have h : MeasurableSet {u : Seeds |
      u (0,[],physicalLoopKey (ST1.representative y.1) t) < 1/2} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  intro b
  cases b
  · convert h.compl using 1
    ext u; simp [physicalDirection, loopSign]
  · convert h using 1
    ext u; simp [physicalDirection, loopSign]

theorem directions_disc :
    Disc (fun (u : Seeds) (t : ST1.Flag (ST4.size k)) => physicalDirection (y,u) t) := by
  intro d
  have : {u : Seeds | (fun t => physicalDirection (y,u) t) = d} =
      ⋂ t, {u | physicalDirection (y,u) t = d t} := by
    ext u; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun t => direction_disc y t (d t)

/-- One peeling step sees the tape only through the directions of the loops. -/
theorem nextPeel_congr {u v : Seeds}
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t)
    (z : PeelState (ST1.representative y.1)) : nextPeel (y,u) z = nextPeel (y,v) z := by
  have hp : IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := by
    funext a
    unfold IsPeelEvent EmbeddedFace
    simp only [h]
  exact congrArg (fun p : PeelEvent (ST1.representative y.1) → Prop =>
    if h : ∃ a, p a then some h.choose else none) hp

theorem peelTrace_congr {u v : Seeds}
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t) (n : ℕ)
    (z : PeelState (ST1.representative y.1)) : peelTrace (y,u) n z = peelTrace (y,v) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [peelTrace, nextPeel_congr y h]
    split
    · rfl
    · rw [ih]

theorem routeTrace_disc (D : EmbeddedDisk (ST1.representative y.1)) (s t : ℕ) :
    Disc (C := List (PeelEvent (ST1.representative y.1))) (fun u : Seeds => routeTrace (y,u) D s t) := by
  intro l
  have := (directions_disc y).set (fun d => ∃ v : Seeds,
    (fun t => physicalDirection (y,v) t) = d ∧ routeTrace (y,v) D s t = l)
  convert this using 1
  ext u
  constructor
  · intro h; exact ⟨u, rfl, h⟩
  · rintro ⟨v, hv, h⟩
    exact (peelTrace_congr y (fun t => (congrFun hv t).symm) _ _).trans h

variable (c : FanCaller (ST1.representative y.1))

theorem fresh_disc (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    Disc (C := FanCaller (ST1.representative y.1)) (fun u : Seeds => freshCaller (y,u) D b) :=
  (cyclicSlot_disc D.filling.1 (1,D.key,0)).comp fun s =>
    (⟨D, D.key, D.boundary.rotate ((s.map Fin.val).getD 0), D.boundary,
      (s.map Fin.val).getD 0, true, b⟩ : FanCaller (ST1.representative y.1))

theorem targetAt_disc (j : ℕ) : Disc (fun u : Seeds => c.targetAt (y,u) j) :=
  (cyclicSlot_disc c.originalRim.length (2,c.poolKey,j)).comp fun s =>
    s.bind fun i => c.originalRim[i.val]?

theorem find_instance {p : ℕ → Prop} (i j : DecidablePred p) (h : ∃ n, p n) :
    @Nat.find p i h = @Nat.find p j h := by
  congr

theorem target_disc : Disc (fun u : Seeds => c.target (y,u)) := by
  have hf := Disc.find (p := fun (u : Seeds) j => ∃ t, c.targetAt (y,u) j = some t ∧
    t ∈ c.eligible ∧ t ≠ c.active) fun j =>
      (targetAt_disc y c j).set (fun o => ∃ t, o = some t ∧ t ∈ c.eligible ∧ t ≠ c.active)
  have := hf.bind (g := fun o (u : Seeds) => match o with
    | none => none
    | some j => c.targetAt (y,u) j) (by
      intro o
      cases o with
      | none => exact Disc.const _
      | some j => exact targetAt_disc y c j)
  convert this using 1
  funext u
  unfold FanCaller.target
  split
  · next h =>
    simp only
    exact congrArg _ (find_instance _ _ h)
  · next h => simp only

theorem trace_disc :
    Disc (C := List (PeelEvent (ST1.representative y.1))) (fun u : Seeds => callerTrace (y,u) c) := by
  refine (target_disc y c).bind (D := List (PeelEvent (ST1.representative y.1)))
    (g := fun o (u : Seeds) => match o with
    | none => []
    | some t => routeTrace (y,u) c.disk c.sourceIndex (c.disk.boundary.idxOf t)) ?_
  intro o
  cases o with
  | none => exact Disc.const _
  | some t => exact routeTrace_disc y _ _ _

theorem detached_disc (a : PeelEvent (ST1.representative y.1)) :
    Disc (C := FanCaller (ST1.representative y.1)) (fun u : Seeds => detachedCaller (y,u) c a) := by
  cases h : a.step with
  | face s r =>
    simp only [detachedCaller, h]
    exact fresh_disc y _ _
  | bridge s j =>
    by_cases hE : c.eligible.filter (· ∈ a.child.boundary) = []
    · simp only [detachedCaller, h, hE, ite_true]
      exact fresh_disc y _ _
    · simp only [detachedCaller, h, hE, ite_false]
      exact Disc.const (Ω := Seeds) (⟨a.child, c.poolKey, c.originalRim,
        c.eligible.filter (· ∈ a.child.boundary), 0, false, false⟩ :
          FanCaller (ST1.representative y.1))

/-- The surviving caller as a function of the selected target and of the trace. -/
def terminalOf (o : Option ℕ) (l : List (PeelEvent (ST1.representative y.1))) :
    Option (FanCaller (ST1.representative y.1)) := do
  let t ← o
  let last := l.getLast?
  let D := (last.map (·.after.disk)).getD c.disk
  let active := (last.map (·.after.frame.active)).getD c.active
  let eligible := c.eligible.filter (fun u => u ≠ t ∧ u ∈ D.boundary)
  if eligible = [] then none else
    some ⟨D, c.poolKey, c.originalRim, eligible, D.boundary.idxOf active, false, false⟩

theorem terminalCaller_eq (u : Seeds) :
    terminalCaller (y,u) c = terminalOf y c (c.target (y,u)) (callerTrace (y,u) c) := rfl

theorem terminal_disc :
    Disc (C := Option (FanCaller (ST1.representative y.1))) (fun u : Seeds => terminalCaller (y,u) c) := by
  simp only [terminalCaller_eq]
  exact (target_disc y c).comp₂ (trace_disc y c) (terminalOf y c)

theorem children_disc :
    Disc (C := List (FanCaller (ST1.representative y.1))) (fun u : Seeds => callerChildren (y,u) c) := by
  have hm : Disc (C := List (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => (callerTrace (y,u) c).map (detachedCaller (y,u) c)) :=
    (trace_disc y c).bind (D := List (FanCaller (ST1.representative y.1)))
      (g := fun l (u : Seeds) => l.map (detachedCaller (y,u) c))
      fun l => Disc.list_map (detached_disc y c) l
  exact hm.comp₂ (terminal_disc y c) fun l o => (l ++ o.toList).mergeSort
    (fun a b => a.disk.filling.1 ≥ b.disk.filling.1)

theorem descend_disc (a : List ℕ) :
    Disc (C := Option (FanCaller (ST1.representative y.1))) (fun u : Seeds => descendCaller (y,u) c a) := by
  induction a generalizing c with
  | nil => exact Disc.const (Ω := Seeds) (some c)
  | cons i a ih =>
    have hi : Disc (C := Option (FanCaller (ST1.representative y.1)))
        (fun u : Seeds => (callerChildren (y,u) c)[i]?) :=
      (children_disc y c).comp (fun l => l[i]?)
    refine hi.bind
      (D := Option (FanCaller (ST1.representative y.1)))
      (g := fun o (u : Seeds) => o.bind fun d => descendCaller (y,u) d a) ?_
    intro o
    cases o with
    | none => exact Disc.const _
    | some d => exact ih d

end CriticalFK.P962
