import CriticalFK.P505Discrete

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P505
open I01

theorem firstNat_measurable {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ℕ → Prop)
    (hp : ∀ j, MeasurableSet {x | p x j}) :
    Measurable (fun x => if h : ∃ j, p x j then some (Nat.find h) else none) := by
  have hs : MeasurableSet {x | ∃ j, p x j} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion hp
  have hf : Measurable (fun x : {x | ∃ j, p x j} => some (Nat.find x.2)) :=
    (measurable_of_countable some).comp
      (measurable_find (fun x => x.2) (fun j => (hp j).preimage measurable_subtype_coe))
  have h := Measurable.dite (s := {x | ∃ j, p x j}) hf
    (measurable_const : Measurable fun _ : ↥({x | ∃ j, p x j}ᶜ) => (none : Option ℕ)) hs
  exact h

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem freshCaller_measurable (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    Measurable (β := FanCaller (ST1.representative y.1)) (fun u : Seeds => freshCaller (k := k) (y,u) D b) := by
  let f := fun i : Option (Fin D.filling.1) =>
    (⟨D, D.key, D.boundary.rotate ((i.map Fin.val).getD 0), D.boundary,
      (i.map Fin.val).getD 0, true, b⟩ : FanCaller (ST1.representative y.1))
  exact (measurable_of_countable f).comp
    ((cyclicSlot_measurable _).comp (measurable_pi_apply (1,D.key,0)))

theorem targetAt_measurable (c : FanCaller (ST1.representative y.1)) (j : ℕ) :
    Measurable (fun u : Seeds => c.targetAt (y,u) j) := by
  exact (measurable_of_countable (fun i : Option (Fin c.originalRim.length) =>
    i.bind (fun v => c.originalRim[v.val]?))).comp
      ((cyclicSlot_measurable _).comp (measurable_pi_apply (2,c.poolKey,j)))

theorem target_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (fun u : Seeds => c.target (y,u)) := by
  let p := fun u j => ∃ t, c.targetAt (y,u) j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  have hp (j) : MeasurableSet {u | p u j} := by
    change MeasurableSet {u | c.targetAt (y,u) j ∈
      {v | ∃ t, v = some t ∧ t ∈ c.eligible ∧ t ≠ c.active}}
    exact (targetAt_measurable y c j) (MeasurableSet.of_discrete)
  have hm := measurable_varying (f := fun u (o : Option ℕ) =>
    o.bind (fun j => c.targetAt (y,u) j))
    (fun o => by cases o with
      | none => exact measurable_const
      | some j => exact targetAt_measurable y c j) (firstNat_measurable p hp)
  convert hm using 1
  funext u
  unfold FanCaller.target
  split_ifs with h
  · simp only [Option.bind_some]
    congr!
  · rfl

/-- The readers below with the map fixed, as functions of the tape only. -/
def peelTape (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (u : Seeds) :
    List (PeelEvent (ST1.representative y.1)) := peelTrace (k := k) (y,u) fuel z

def callerTape (c : FanCaller (ST1.representative y.1)) (u : Seeds) :
    List (PeelEvent (ST1.representative y.1)) := callerTrace (k := k) (y,u) c

def descendTape (a : List ℕ) (c : FanCaller (ST1.representative y.1)) (u : Seeds) :
    Option (FanCaller (ST1.representative y.1)) := descendCaller (k := k) (y,u) c a

theorem peelTrace_measurable (fuel : ℕ) (z : PeelState (ST1.representative y.1)) :
    Measurable (peelTape y fuel z) := by
  induction fuel generalizing z with
  | zero =>
    have h : peelTape y 0 z = fun _ => [] := by
      funext u
      simp only [peelTape, peelTrace]
    rw [h]
    exact measurable_const
  | succ fuel ih =>
    let F : Seeds → Option (PeelEvent (ST1.representative y.1)) →
        List (PeelEvent (ST1.representative y.1)) := fun u o =>
      o.elim [] (fun a => a :: peelTape y fuel a.after u)
    have h : peelTape y (fuel+1) z = fun u => F u (nextPeelTape y z u) := by
      funext u
      simp only [peelTape, peelTrace, F, nextPeelTape]
      cases nextPeel (k := k) (y,u) z <;> rfl
    rw [h]
    refine measurable_varying (f := F) (fun o => ?_) (nextPeel_measurable y z)
    cases o with
    | none => exact measurable_const
    | some a => exact (measurable_of_countable (List.cons a)).comp (ih a.after)

theorem callerTrace_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (callerTape y c) := by
  let F : Seeds → Option ℕ → List (PeelEvent (ST1.representative y.1)) := fun u o =>
    o.elim [] (fun t => peelTape y (6 * (k+1) + 1)
      ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ u)
  have h : callerTape y c = fun u => F u (c.target (y,u)) := by
    funext u
    simp only [callerTape, callerTrace, F]
    cases c.target (y,u) <;> rfl
  rw [h]
  refine measurable_varying (f := F) (fun o => ?_) (target_measurable y c)
  cases o with
  | none => exact measurable_const
  | some t => exact peelTrace_measurable y _ _

theorem detachedCaller_measurable (c : FanCaller (ST1.representative y.1)) 
    (a : PeelEvent (ST1.representative y.1)) :
    Measurable (β := FanCaller (ST1.representative y.1)) (fun u : Seeds => detachedCaller (k := k) (y,u) c a) := by
  obtain ⟨step, ins, child, after⟩ := a
  cases step with
  | face _ _ => exact freshCaller_measurable y child true
  | bridge _ _ =>
    by_cases h : c.eligible.filter (· ∈ child.boundary) = []
    · convert freshCaller_measurable y child false using 1
      funext u
      simp only [detachedCaller, h, if_true]
    · let d : FanCaller (ST1.representative y.1) := ⟨child, c.poolKey, c.originalRim,
        c.eligible.filter (· ∈ child.boundary), 0, false, false⟩
      convert (measurable_const : Measurable fun _ : Seeds => d) using 1
      funext u
      simp only [detachedCaller, h, if_false, d]

theorem terminalCaller_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := Option (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => terminalCaller (k := k) (y,u) c) := by
  let f := fun q : Option ℕ × List (PeelEvent (ST1.representative y.1)) => do
    let t ← q.1
    let last := q.2.getLast?
    let D := (last.map (fun e : PeelEvent (ST1.representative y.1) => e.after.disk)).getD c.disk
    let active := (last.map (fun e : PeelEvent (ST1.representative y.1) => e.after.frame.active)).getD c.active
    let eligible := c.eligible.filter (fun u => u ≠ t ∧ u ∈ D.boundary)
    if eligible = [] then none else
      some (⟨D,c.poolKey,c.originalRim,eligible,D.boundary.idxOf active,false,false⟩ :
        FanCaller (ST1.representative y.1))
  exact (measurable_of_countable f).comp
    ((target_measurable y c).prodMk (callerTrace_measurable y c))

theorem callerChildren_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := List (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => callerChildren (k := k) (y,u) c) := by
  have hmap (l : List (PeelEvent (ST1.representative y.1))) :
      Measurable (β := List (FanCaller (ST1.representative y.1)))
        (fun u : Seeds => l.map (detachedCaller (k := k) (y,u) c)) := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
      exact (measurable_of_countable (fun q => q.1 :: q.2)).comp
        ((detachedCaller_measurable y c a).prodMk ih)
  exact (measurable_of_countable (fun q : List (FanCaller (ST1.representative y.1)) ×
      Option (FanCaller (ST1.representative y.1)) =>
    (q.1 ++ q.2.toList).mergeSort (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))).comp
    ((measurable_varying hmap (callerTrace_measurable y c)).prodMk
      (terminalCaller_measurable y c))

theorem descendCaller_measurable (a : List ℕ) (c : FanCaller (ST1.representative y.1)) :
    Measurable (descendTape y a c) := by
  induction a generalizing c with
  | nil =>
    have h : descendTape y [] c = fun _ => some c := by
      funext u
      simp only [descendTape, descendCaller]
    rw [h]
    exact measurable_const
  | cons i a ih =>
    let F : Seeds → Option (FanCaller (ST1.representative y.1)) →
        Option (FanCaller (ST1.representative y.1)) := fun u o =>
      o.bind (fun d => descendTape y a d u)
    let G : List (FanCaller (ST1.representative y.1)) →
        Option (FanCaller (ST1.representative y.1)) := fun l => l[i]?
    have h : descendTape y (i :: a) c = fun u => F u (G (callerChildren (k := k) (y,u) c)) := by
      funext u
      simp only [descendTape, descendCaller, F, G]
    rw [h]
    refine measurable_varying (f := F) (fun o => ?_)
      ((measurable_of_countable G).comp (callerChildren_measurable y c))
    cases o with
    | none => exact measurable_const
    | some d => exact ih d

def finiteTape (t : ST1.Flag (ST4.size k)) (a : List ℕ) (u : Seeds) :
    Option (FanCaller (ST1.representative y.1)) := finiteCaller ⟨k,(y,u),t⟩ a

theorem finiteCaller_measurable (t : ST1.Flag (ST4.size k)) (a : List ℕ) :
    Measurable (finiteTape y t a) := by
  let r (D : EmbeddedDisk (ST1.representative y.1)) (u : Seeds) :
    FanCaller (ST1.representative y.1) := freshCaller (k := k) (y,u) D true
  let F : Seeds → Option (EmbeddedDisk (ST1.representative y.1) ×
      EmbeddedDisk (ST1.representative y.1)) → Option (FanCaller (ST1.representative y.1)) :=
    fun u o => o.bind fun pair => match a with
      | [] => some (r pair.1 u)
      | 0 :: tail => descendTape y tail (r pair.2 u) u
      | (i+1) :: tail => descendTape y (i :: tail) (r pair.1 u) u
  change Measurable (fun u => F u (embeddedCut (markedLoop ⟨k,(y,fun _ => 0),t⟩)))
  cases embeddedCut (markedLoop ⟨k,(y,fun _ => 0),t⟩) with
  | none => exact measurable_const
  | some pair =>
    have hr (D) : Measurable (r D) := freshCaller_measurable y D true
    cases a with
    | nil => exact (measurable_of_countable some).comp (hr pair.1)
    | cons i a =>
      cases i with
      | zero =>
        exact measurable_varying (f := fun u c => descendTape y a c u)
          (descendCaller_measurable y a) (hr pair.2)
      | succ i =>
        exact measurable_varying (f := fun u c => descendTape y (i :: a) c u)
          (descendCaller_measurable y (i :: a)) (hr pair.1)

end CriticalFK.P505
