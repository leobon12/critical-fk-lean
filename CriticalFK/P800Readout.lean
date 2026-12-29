import CriticalFK.P657Root
import Mathlib.MeasureTheory.Function.Floor

/-! P800: measurable finite readouts, including all junk inputs.
Adapted from the P798/P505 readout arguments, with explicit handling of
the two decidability instances in the first-hit selector.
The trace factors through finitely many physical signs. This avoids putting
a countability instance on embedded disks or choosing a measurable cap. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P800
open I01 S48

local instance (p : ℕ) : MeasurableSpace (Option (Fin p)) := ⊤
local instance (p : ℕ) : DiscreteMeasurableSpace (Option (Fin p)) := ⟨fun _ => trivial⟩

theorem measurable_varying {Ω C B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B]
    {f : Ω → C → B} (hf : ∀ c, Measurable (fun x => f x c))
    {g : Ω → C} (hg : Measurable g) : Measurable (fun x => f x (g x)) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × C => f p.1 p.2) hf).comp
    (measurable_id.prodMk hg)

theorem measurable_fibres {Ω C B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace B] [Nonempty B] (f : Ω → B) {g : Ω → C} (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : Measurable f := by
  let F : C → B := fun c => if hc : ∃ x, g x = c then f hc.choose
    else Classical.choice inferInstance
  have he : f = F ∘ g := by
    funext x
    have hx : ∃ y, g y = g x := ⟨x,rfl⟩
    simp only [Function.comp_apply, F, dite_eq_left hx]
    exact h _ _ hx.choose_spec.symm
  rw [he]
  exact (measurable_of_countable F).comp hg

theorem cyclicSlot_measurable (p : ℕ) : Measurable (cyclicSlot p) := by
  unfold cyclicSlot
  split
  · rename_i hp
    exact (measurable_of_countable (fun j : ℕ => some (⟨j % p, Nat.mod_lt _ hp⟩ : Fin p))).comp
      ((measurable_id.mul_const (p : ℝ)).nat_floor)
  · exact measurable_const

theorem firstNat_measurable {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ℕ → Prop)
    (hp : ∀ j, MeasurableSet {x | p x j}) :
    Measurable (fun x => if h : ∃ j, p x j then some (Nat.find h) else none) := by
  have hs : MeasurableSet {x | ∃ j, p x j} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion hp
  have hm : Measurable (fun x : {x // ∃ j, p x j} => some (Nat.find x.property)) :=
    (measurable_of_countable some).comp
      (measurable_find (fun x => x.property) (fun j => (hp j).preimage measurable_subtype_coe))
  exact hm.dite (measurable_const (a := (none : Option ℕ))) hs

theorem find_irrel {p : ℕ → Prop} (d e : DecidablePred p) (h h' : ∃ n, p n) :
    @Nat.find p d h = @Nat.find p e h' := by
  have he : d = e := Subsingleton.elim _ _
  cases he
  rfl

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem physicalDirection_measurable (t : ST1.Flag (ST4.size k)) :
    Measurable (fun u : Seeds => physicalDirection (y,u) t) := by
  classical
  change Measurable (fun u : Seeds => decide (u (0,[],physicalLoopKey (ST1.representative y.1) t) < 1/2))
  have hm : MeasurableSet {u : Seeds |
      u (0,[],physicalLoopKey (ST1.representative y.1) t) < 1/2} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  apply measurable_to_countable'
  intro b
  cases b
  · simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_false_iff_not,Set.compl_ofPred]
      using hm.compl
  · simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using hm

theorem nextPeel_congr (u v : Seeds)
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t)
    (z : PeelState (ST1.representative y.1)) :
    nextPeel (y,u) z = nextPeel (y,v) z := by
  have he : IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := by
    funext a
    unfold IsPeelEvent EmbeddedFace
    simp only [h]
  unfold nextPeel
  rw [he]

theorem peelTrace_congr (u v : Seeds)
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t)
    (fuel : ℕ) (z : PeelState (ST1.representative y.1)) :
    peelTrace (y,u) fuel z = peelTrace (y,v) fuel z := by
  induction fuel generalizing z with
  | zero => rfl
  | succ fuel ih =>
    simp only [peelTrace, nextPeel_congr y u v h]
    cases nextPeel (y,v) z with
    | none => rfl
    | some a => exact congrArg (List.cons a) (ih a.after)

theorem targetAt_measurable (c : FanCaller (ST1.representative y.1)) (j : ℕ) :
    Measurable (fun u : Seeds => c.targetAt (y,u) j) :=
  (measurable_of_countable (fun i : Option (Fin c.originalRim.length) =>
    i.bind (fun v => c.originalRim[v.val]?))).comp
      ((cyclicSlot_measurable _).comp (measurable_pi_apply (2,c.poolKey,j)))

theorem target_measurable (c : FanCaller (ST1.representative y.1)) :
    Measurable (fun u : Seeds => c.target (y,u)) := by
  let p := fun u j => ∃ t, c.targetAt (y,u) j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  have hp (j) : MeasurableSet {u | p u j} := by
    exact (targetAt_measurable y c j) (t :=
      {v | ∃ t, v = some t ∧ t ∈ c.eligible ∧ t ≠ c.active}) .of_discrete
  have hm := measurable_varying (f := fun u (o : Option ℕ) =>
    o.bind (fun j => c.targetAt (y,u) j))
    (fun o => by cases o with
      | none => exact measurable_const
      | some j => exact targetAt_measurable y c j) (firstNat_measurable p hp)
  convert hm using 1
  funext u
  unfold FanCaller.target
  split <;> simp_all only [p,Option.bind_some,Option.bind_none,dite_true,dite_false]
  congr 1
  apply find_irrel

theorem trace_readout_measurable {B : Type*} [MeasurableSpace B] [Nonempty B]
    (c : FanCaller (ST1.representative y.1))
    (f : List (PeelEvent (ST1.representative y.1)) → B) :
    Measurable (fun u : Seeds => f (callerTrace (y,u) c)) := by
  have hm : Measurable (fun u : Seeds =>
      (c.target (y,u), fun t => physicalDirection (y,u) t)) :=
    (target_measurable y c).prodMk (measurable_pi_iff.2 (physicalDirection_measurable y))
  apply measurable_fibres _ hm
  intro u v h
  obtain ⟨ht,hs⟩ := Prod.mk.inj h
  unfold callerTrace
  rw [ht]
  cases c.target (y,v) with
  | none => rfl
  | some t =>
    exact congrArg f (peelTrace_congr y u v (congrFun hs) _ _)

def callerRecord (key : List ℕ) (c : FanCaller (ST1.representative y.1)) (u : Seeds) :
    S08.SideLengths × List F14.Step × ℝ × (ℕ → ℕ) :=
  (callerSplit (y,u) c, callerSteps (y,u) c, sourceSeed u key, fun j =>
    sInf {i | ∃ i' ev t, i = i' + 1 ∧ (callerTrace (y,u) c)[i']? = some ev ∧
      c.targetAt (y,u) j = some t ∧ t ∈ ev.child.boundary})

theorem callerRecord_measurable (key : List ℕ) (c : FanCaller (ST1.representative y.1)) :
    Measurable (callerRecord y key c) := by
  have hsplit : Measurable (fun u : Seeds => callerSplit (y,u) c) :=
    (measurable_of_countable (fun o : Option ℕ =>
      (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf (o.getD c.active))).lengths)).comp
      (target_measurable y c)
  have hword : Measurable (fun u : Seeds => callerSteps (y,u) c) :=
    trace_readout_measurable y c (List.map (·.step))
  refine hsplit.prodMk (hword.prodMk ((measurable_pi_apply (1,key,0)).prodMk ?_))
  apply measurable_pi_iff.2
  intro j
  exact measurable_varying (fun o : Option ℕ =>
    trace_readout_measurable y c (fun tr =>
      sInf {i | ∃ i' ev t, i = i' + 1 ∧ tr[i']? = some ev ∧
        o = some t ∧ t ∈ ev.child.boundary})) (targetAt_measurable y c j)

def startWithSlot {D : S08.Filling} (J : JoinedDisk D.1 D.2)
    (w : Option (ℕ × ℕ)) (o : Option (Fin J.interior.filling.1)) :
    FanCaller (ST1.representative J.sample.1) :=
  match w with
  | none => ⟨J.interior, J.interior.key,
      J.interior.boundary.rotate ((o.map Fin.val).getD 0), J.interior.boundary,
      (o.map Fin.val).getD 0, true, true⟩
  | some p => ⟨J.interior, J.interior.key, J.interior.boundary,
      (J.interior.boundary.take p.2).drop p.1, 0, false, false⟩

theorem startCaller_eq {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w) :
    startCaller J u w = startWithSlot J w
      (cyclicSlot J.interior.filling.1 (sourceSeed u J.interior.key)) := by
  cases w <;> rfl

/-- No validity, positive perimeter, or almost-everywhere restriction is needed. -/
theorem rootRecord_measurable (w) : Measurable (rootRecord w) := by
  apply measurable_from_prod_countable_right
  intro D
  cases hJ : joinedDisk D.2 with
  | none => simpa only [rootRecord,hJ] using
      (measurable_const : Measurable (fun _ : Seeds =>
        ((⟨0,0⟩ : S08.SideLengths), ([] : List F14.Step), (0 : ℝ), fun _ : ℕ => (0 : ℕ))))
  | some J =>
    have hm := measurable_varying (fun o =>
      callerRecord_measurable J.sample J.interior.key (startWithSlot J w o))
      ((cyclicSlot_measurable _).comp (measurable_pi_apply (1,J.interior.key,0)))
    simpa only [rootRecord,hJ,callerRecord,Function.comp_apply,
      seeded,startCaller_eq,sourceSeed] using hm

end CriticalFK.P800

#print axioms CriticalFK.P800.rootRecord_measurable
