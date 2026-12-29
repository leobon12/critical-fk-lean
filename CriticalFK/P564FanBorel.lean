import CriticalFK.I01DefsMosaicRequests
import Mathlib.MeasureTheory.Function.Floor

/-! The fan interpreter and the callers of a mosaic at a fixed map are Borel functions of the tape.
The countability facts and the first proofs follow `P505Discrete`, `P505Measurable` and
`P532Discrete`, with the repair of `P800Measurable` for the peeling step. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

instance finiteDarts {p : ℕ} (D : S03.Disk p) : Finite (S03.DiskDart D) := by
  cases D <;> dsimp [S03.DiskDart] <;> infer_instance

instance countableDisk {n : ℕ+} (M : ST1.Decorated n) : Countable (EmbeddedDisk M) :=
  Function.Injective.countable
    (f := fun D : EmbeddedDisk M => ((⟨D.filling, D.dart⟩ : Σ D : S08.Filling,
      S03.DiskDart D.2 → S03.TutteSide M), D.anchor, D.blue))
    (by rintro ⟨D,d,a,b⟩ ⟨E,e,c,f⟩ h; simpa [and_assoc] using h)

instance countableFrame : Countable S08.SlotFrame :=
  Function.Injective.countable (f := fun c : S08.SlotFrame => (c.target,c.active,c.left,c.right))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he)

instance countableState {n : ℕ+} (M : ST1.Decorated n) : Countable (PeelState M) :=
  Function.Injective.countable (f := fun z : PeelState M => (z.disk,z.frame))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)

instance countableSide : Countable F14.Side :=
  Function.Injective.countable (f := fun s : F14.Side => match s with | .left => false | .right => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)

instance countableStep : Countable F14.Step := by
  let f : F14.Step → Bool × F14.Side × ℕ × List ℕ
    | .bridge s j => (false,s,j,[])
    | .face s r => (true,s,0,r)
  exact Function.Injective.countable (f := f) (by
    intro a b h
    cases a <;> cases b <;> simp_all [f])

instance countableInstruction : Countable S08.SlotInstruction := by
  let f : S08.SlotInstruction → (Bool × F14.Side × ℕ × ℕ × List ℕ × Bool)
    | .bridge s j p => (false,s,j,p,[],false)
    | .face s d r c => (true,s,d,0,r,c)
  exact Function.Injective.countable (f := f) (by
    intro a b h
    cases a <;> cases b <;> simp_all [f])

instance countableEvent {n : ℕ+} (M : ST1.Decorated n) : Countable (PeelEvent M) :=
  Function.Injective.countable (f := fun a : PeelEvent M => (a.step,a.instruction,a.child,a.after))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he)

instance countableCaller {n : ℕ+} (M : ST1.Decorated n) : Countable (FanCaller M) :=
  Function.Injective.countable (f := fun c : FanCaller M =>
    (c.disk,c.poolKey,c.originalRim,c.eligible,c.sourceIndex,c.fresh,c.positive))
    (by rintro ⟨a,b,c,d,e,f,g⟩ ⟨h,i,j,k,l,m,n⟩ he; simpa using he)

instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (FanCaller M) := ⊤
instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (FanCaller M) :=
  ⟨fun _ => trivial⟩
instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (PeelState M) := ⊤
instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (PeelState M) :=
  ⟨fun _ => trivial⟩
instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (PeelEvent M) := ⊤
instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (PeelEvent M) :=
  ⟨fun _ => trivial⟩

/-- Options and finite lists over a countable discrete type are discrete (as in `P360Survey`). -/
instance discrete_option {C : Type} [MeasurableSpace C] [DiscreteMeasurableSpace C] [Countable C] :
    DiscreteMeasurableSpace (Option C) := by
  refine ⟨fun s => ?_⟩
  rw [← biUnion_of_singleton s]
  refine MeasurableSet.biUnion s.to_countable fun o _ => ?_
  apply MeasurableSpace.measurableSet_generateFrom
  cases o with
  | none => exact .inl rfl
  | some c => exact .inr ⟨{c}, .of_discrete, by simp⟩

instance discrete_list {C : Type} [MeasurableSpace C] [DiscreteMeasurableSpace C] [Countable C] :
    DiscreteMeasurableSpace (List C) := by
  refine ⟨fun s => ?_⟩
  rw [← biUnion_of_singleton s]
  refine MeasurableSet.biUnion s.to_countable fun l _ => ?_
  have : ({l} : Set (List C)) = ⋂ i : ℕ, (fun m : List C => m[i]?) ⁻¹' {l[i]?} := by
    ext m
    simp only [mem_singleton_iff, mem_iInter, mem_preimage]
    exact ⟨fun h _ => by rw [h], fun h => List.ext_getElem? h⟩
  rw [this]
  exact MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i).comp (comap_measurable _)) (MeasurableSet.of_discrete)

theorem measurable_varying {Ω C B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B]
    {f : Ω → C → B} (hf : ∀ c, Measurable (fun x => f x c))
    {g : Ω → C} (hg : Measurable g) : Measurable (fun x => f x (g x)) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × C => f p.1 p.2) hf).comp (measurable_id.prodMk hg)

theorem measurable_fibres {Ω C B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace B] [Nonempty B] (f : Ω → B) {g : Ω → C} (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : Measurable f := by
  let F : C → B := fun c => if hc : ∃ x, g x = c then f hc.choose else Classical.choice inferInstance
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

theorem physicalDirection_measurable {k : ℕ} (y : ST1.Sample (ST4.size k))
    (t : ST1.Flag (ST4.size k)) : Measurable (fun u : Seeds => physicalDirection (y,u) t) :=
  by
  let coin : ℝ → Bool := fun r => decide (r < 1/2)
  have hc : Measurable coin := by
    refine measurable_to_bool ?_
    have : coin ⁻¹' {true} = Iio (1/2) := by ext r; simp [coin]
    rw [this]
    exact measurableSet_Iio
  have h1 := hc.comp (measurable_pi_apply (X := fun _ : SeedKey => ℝ)
    (0,[],physicalLoopKey (ST1.representative y.1) t))
  convert h1 using 1
  funext u
  simp [coin, physicalDirection, loopSign]

theorem nextPeel_congr {k : ℕ} (y : ST1.Sample (ST4.size k)) (u v : Seeds)
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t) (z : PeelState (ST1.representative y.1)) :
    nextPeel (y,u) z = nextPeel (y,v) z := by
  have he : IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := by
    funext a
    unfold IsPeelEvent EmbeddedFace
    simp only [h]
  unfold nextPeel
  rw [he]

theorem nextPeel_measurable {k : ℕ} (y : ST1.Sample (ST4.size k)) (z : PeelState (ST1.representative y.1)) :
    Measurable (β := Option (PeelEvent (ST1.representative y.1))) (fun u : Seeds => nextPeel (k := k) (y,u) z) := by
  apply measurable_fibres _
    (show Measurable (fun u : Seeds => fun t => physicalDirection (y,u) t) from
      Measurable.of_eval (physicalDirection_measurable y))
  intro u v h
  exact nextPeel_congr y u v (congrFun h) z


theorem firstNat_measurable {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ℕ → Prop)
    (hp : ∀ j, MeasurableSet {x | p x j}) :
    Measurable (fun x => if h : ∃ j, p x j then some (Nat.find h) else none) := by
  have hs : MeasurableSet {x | ∃ j, p x j} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion hp
  refine Measurable.dite (s := {x | ∃ j, p x j})
    (f := fun x => some (Nat.find x.property)) (g := fun _ => none) ?_ measurable_const hs
  exact (measurable_of_countable some).comp
    (measurable_find (fun x => x.property) (fun j => (hp j).preimage measurable_subtype_coe))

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
      ((cyclicSlot_measurable c.originalRim.length).comp (measurable_pi_apply (2,c.poolKey,j)))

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
  by_cases h : ∃ j, ∃ t, c.targetAt (y,u) j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  · have h' : ∃ j, p u j := h
    simp only [h, h', dite_true, Option.bind_some]
    congr!
  · have h' : ¬ ∃ j, p u j := h
    simp only [h, h', dite_false, Option.bind_none]

/-- Types of one step and of one caller at a fixed map. -/
abbrev Ev := PeelEvent (ST1.representative y.1)
abbrev Cl := FanCaller (ST1.representative y.1)

theorem peelTrace_measurable (fuel : ℕ) (z : PeelState (ST1.representative y.1)) :
    Measurable (β := List (Ev y)) (fun u : Seeds => peelTrace (k := k) (y,u) fuel z) := by
  induction fuel generalizing z with
  | zero =>
    simp only [peelTrace]
    exact measurable_const
  | succ fuel ih =>
    have := measurable_varying (B := List (Ev y)) (f := fun u (o : Option (Ev y)) =>
      match o with
      | none => []
      | some a => a :: peelTrace (y,u) fuel a.after)
      (fun o => by
        cases o with
        | none => exact measurable_const
        | some a => exact (measurable_of_countable (List.cons a)).comp (ih a.after))
      (nextPeel_measurable y z)
    simp only [peelTrace]
    convert this using 1
    funext u
    cases h : nextPeel (k := k) (y,u) z <;> rfl

theorem callerTrace_measurable (c : Cl y) :
    Measurable (β := List (Ev y)) (fun u : Seeds => callerTrace (k := k) (y,u) c) := by
  have := measurable_varying (B := List (Ev y)) (f := fun u (o : Option ℕ) => match o with
    | none => []
    | some t => routeTrace (k := k) (y,u) c.disk c.sourceIndex (c.disk.boundary.idxOf t))
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some t =>
        simp only [routeTrace]
        exact peelTrace_measurable y _ _)
    (target_measurable y c)
  convert this using 1
  funext u
  unfold callerTrace
  cases FanCaller.target (k := k) (y,u) c <;> rfl

theorem detachedCaller_measurable (c : Cl y) (a : Ev y) :
    Measurable (β := Cl y) (fun u : Seeds => detachedCaller (k := k) (y,u) c a) := by
  obtain ⟨s,i,D,z⟩ := a
  cases s with
  | face _ _ => exact freshCaller_measurable y _ _
  | bridge _ _ =>
    by_cases h : c.eligible.filter (· ∈ D.boundary) = []
    · simp only [detachedCaller, h, ite_true]
      exact freshCaller_measurable y _ _
    · simp only [detachedCaller, h, ite_false]
      exact measurable_const (a := (⟨D, c.poolKey, c.originalRim,
        c.eligible.filter (· ∈ D.boundary), 0, false, false⟩ : Cl y))

/-- The jump which a selector of a mosaic address names on a trace; `B` is the blue perimeter. -/
def pick (B : ℕ) (i : ℕ) (tr : List (Ev y)) : Option (Ev y) :=
  match Encodable.decode (α := Bool × ℚ × ℕ) i with
  | none => none
  | some (face, cutoff, rank) => if cutoff ≤ 0 then none else
      (((List.range tr.length).filter fun j =>
        match ((tr[j]?).map (fun e => e.step) : Option F14.Step) with
        | some (.bridge _ k) => !face ∧ (cutoff:ℝ) * B < k
        | some (.face _ runs) => face ∧ (cutoff:ℝ) * B < max runs.length runs.sum
        | none => false)[rank]?).bind fun j => tr[j]?

theorem descendMosaic_cons (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1))
    (i : ℕ) (a : List ℕ) : descendMosaicCaller x c (i :: a) =
      (pick x.2.1.1 (palmBlue x) i (callerTrace x.2.1 c)).bind
        fun e => descendMosaicCaller x (detachedCaller x.2.1 c e) a := by
  simp only [descendMosaicCaller, pick]
  cases Encodable.decode (α := Bool × ℚ × ℕ) i with
  | none => rfl
  | some q =>
    obtain ⟨face,cutoff,rank⟩ := q
    by_cases hc : cutoff ≤ 0
    · simp [hc]
    · simp only [hc, ite_false, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc]
      rfl

theorem descendMosaic_measurable (t : ST1.Flag (ST4.size k)) (a : List ℕ) (c : Cl y) :
    Measurable (β := Option (Cl y)) (fun u : Seeds => descendMosaicCaller ⟨k,((y,u),t)⟩ c a) := by
  induction a generalizing c with
  | nil =>
    simp only [descendMosaicCaller]
    exact (measurable_const : Measurable fun _ : Seeds => (some c : Option (Cl y)))
  | cons i a ih =>
    simp only [descendMosaic_cons]
    have h1 := (measurable_of_countable (pick y (palmBlue ⟨k,((y,fun _ => 0),t)⟩) i)).comp
      (callerTrace_measurable y c)
    refine measurable_varying (B := Option (Cl y)) (f := fun (u : Seeds) (o : Option (Ev y)) =>
      o.bind fun e => descendMosaicCaller ⟨k,((y,u),t)⟩ (detachedCaller (k := k) (y,u) c e) a)
      (fun o => ?_) h1
    cases o with
    | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (Cl y)))
    | some e => exact measurable_varying (B := Option (Cl y)) ih (detachedCaller_measurable y c e)

theorem mosaicCaller_measurable (t : ST1.Flag (ST4.size k)) (a : List ℕ) :
    Measurable (β := Option (Cl y)) (fun u : Seeds => mosaicCaller ⟨k,((y,u),t)⟩ a) := by
  let F : EmbeddedDisk (ST1.representative y.1) × EmbeddedDisk (ST1.representative y.1) →
      Seeds → Option (Cl y) := fun pair u => match a with
    | [] => some (freshCaller (k := k) (y,u) pair.1 true)
    | 0 :: tail => descendMosaicCaller ⟨k,((y,u),t)⟩ (freshCaller (k := k) (y,u) pair.2 true) tail
    | (i+1) :: tail =>
      descendMosaicCaller ⟨k,((y,u),t)⟩ (freshCaller (k := k) (y,u) pair.1 true) (i :: tail)
  have hF : ∀ pair, Measurable (F pair) := by
    intro pair
    cases a with
    | nil =>
      have h1 := (measurable_of_countable (some : Cl y → Option (Cl y))).comp
        (freshCaller_measurable y pair.1 true)
      exact h1
    | cons i a =>
      cases i with
      | zero =>
        have h1 := measurable_varying (B := Option (Cl y)) (descendMosaic_measurable y t a)
          (freshCaller_measurable y pair.2 true)
        exact h1
      | succ i =>
        have h1 := measurable_varying (B := Option (Cl y)) (descendMosaic_measurable y t (i :: a))
          (freshCaller_measurable y pair.1 true)
        exact h1
  have he : ∀ u : Seeds, mosaicCaller ⟨k,((y,u),t)⟩ a =
      (embeddedCut (markedLoop ⟨k,((y,fun _ => 0),t)⟩)).bind fun pair => F pair u := by
    intro u
    change (embeddedCut (markedLoop ⟨k,((y,fun _ => 0),t)⟩)).bind _ = _
    congr 1
  simp only [he]
  cases embeddedCut (markedLoop ⟨k,((y,fun _ => 0),t)⟩) with
  | none => exact measurable_const
  | some pair => exact hF pair

end CriticalFK.P564
