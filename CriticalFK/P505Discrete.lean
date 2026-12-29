import CriticalFK.I01DefsFan
import CriticalFK.P191MarkedBundle
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P505
open I01

instance {p : ℕ} (D : S03.Disk p) : Finite (S03.DiskDart D) := by
  cases D <;> dsimp [S03.DiskDart] <;> infer_instance

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (EmbeddedDisk M) :=
  Function.Injective.countable
    (f := fun D : EmbeddedDisk M => ((⟨D.filling, D.dart⟩ : Σ D : S08.Filling,
      S03.DiskDart D.2 → S03.TutteSide M), D.anchor, D.blue))
    (by rintro ⟨D,d,a,b⟩ ⟨E,e,c,f⟩ h; simpa [and_assoc] using h)

scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (EmbeddedDisk M) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (EmbeddedDisk M) :=
  ⟨fun _ => trivial⟩

instance : Countable S08.SlotFrame :=
  Function.Injective.countable (f := fun c : S08.SlotFrame => (c.target,c.active,c.left,c.right))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he)

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (PeelState M) :=
  Function.Injective.countable (f := fun z : PeelState M => (z.disk,z.frame))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (PeelState M) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (PeelState M) :=
  ⟨fun _ => trivial⟩

deriving instance Countable for F14.Side
deriving instance Countable for F14.Step

instance : Countable S08.SlotInstruction := by
  let f : S08.SlotInstruction → (Bool × F14.Side × ℕ × ℕ × List ℕ × Bool)
    | .bridge s j p => (false,s,j,p,[],false)
    | .face s d r c => (true,s,d,0,r,c)
  exact Function.Injective.countable (f := f) (by
    intro a b h
    cases a <;> cases b <;> simpa [f] using h)

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (PeelEvent M) :=
  Function.Injective.countable (f := fun a : PeelEvent M => (a.step,a.instruction,a.child,a.after))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he)
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (PeelEvent M) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (PeelEvent M) :=
  ⟨fun _ => trivial⟩

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (FanCaller M) :=
  Function.Injective.countable (f := fun c : FanCaller M =>
    (c.disk,c.poolKey,c.originalRim,c.eligible,c.sourceIndex,c.fresh,c.positive))
    (by rintro ⟨a,b,c,d,e,f,g⟩ ⟨h,i,j,k,l,m,n⟩ he; simpa using he)
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (FanCaller M) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (FanCaller M) :=
  ⟨fun _ => trivial⟩

scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (List (PeelEvent M)) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (List (PeelEvent M)) :=
  ⟨fun _ => trivial⟩
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (Option (PeelEvent M)) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (Option (PeelEvent M)) :=
  ⟨fun _ => trivial⟩
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (List (FanCaller M)) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (List (FanCaller M)) :=
  ⟨fun _ => trivial⟩
scoped instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (Option (FanCaller M)) := ⊤
scoped instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (Option (FanCaller M)) :=
  ⟨fun _ => trivial⟩

scoped instance (p : ℕ) : MeasurableSpace (Option (Fin p)) := ⊤
scoped instance (p : ℕ) : DiscreteMeasurableSpace (Option (Fin p)) := ⟨fun _ => trivial⟩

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
    simp only [Function.comp_apply, F, dif_pos hx]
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
    (t : ST1.Flag (ST4.size k)) : Measurable (fun u : Seeds => physicalDirection (y,u) t) := by
  change Measurable (fun u : Seeds => decide (u (0,[],physicalLoopKey (ST1.representative y.1) t) < 1/2))
  have hm : MeasurableSet {u : Seeds |
      u (0,[],physicalLoopKey (ST1.representative y.1) t) < 1/2} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  exact measurable_to_bool (by simpa [preimage, setOf_eq_eq_singleton] using hm)

/-- The step selector with the map fixed, as a function of the tape only. -/
def nextPeelTape {k : ℕ} (y : ST1.Sample (ST4.size k)) (z : PeelState (ST1.representative y.1))
    (u : Seeds) : Option (PeelEvent (ST1.representative y.1)) := nextPeel (k := k) (y,u) z

theorem nextPeel_congr {k : ℕ} (y : ST1.Sample (ST4.size k)) (u v : Seeds)
    (h : ∀ t, physicalDirection (y,u) t = physicalDirection (y,v) t) (z : PeelState (ST1.representative y.1)) :
    nextPeelTape y z u = nextPeelTape y z v := by
  have he : IsPeelEvent (k := k) (y,u) z = IsPeelEvent (k := k) (y,v) z := by
    funext a
    unfold IsPeelEvent EmbeddedFace
    simp only [h]
  unfold nextPeelTape nextPeel
  rw [he]

theorem nextPeel_measurable {k : ℕ} (y : ST1.Sample (ST4.size k)) (z : PeelState (ST1.representative y.1)) :
    Measurable (nextPeelTape y z) := by
  apply measurable_fibres _
    (show Measurable (fun u : Seeds => fun t => physicalDirection (y,u) t) from
      Measurable.of_eval (physicalDirection_measurable y))
  intro u v h
  exact nextPeel_congr y u v (congrFun h) z

end CriticalFK.P505
