import CriticalFK.I01StatementsMosaics
import CriticalFK.P191MarkedBundle
import Mathlib.MeasureTheory.Function.Floor

/-! Discrete raw pieces and their dependence on the auxiliary marks.
The geometry of a piece is a fixed reader of this countable raw data. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P532
open I01

instance {p : ℕ} (D : S03.Disk p) : Finite (S03.DiskDart D) := by
  cases D <;> dsimp [S03.DiskDart] <;> infer_instance

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (EmbeddedDisk M) :=
  Function.Injective.countable
    (f := fun D : EmbeddedDisk M => ((⟨D.filling, D.dart⟩ : Σ D : S08.Filling,
      S03.DiskDart D.2 → S03.TutteSide M), D.anchor, D.blue))
    (by rintro ⟨D,d,a,b⟩ ⟨E,e,c,f⟩ h; simpa [and_assoc] using h)

instance : Countable S08.SlotFrame :=
  Function.Injective.countable (f := fun c : S08.SlotFrame => (c.target,c.active,c.left,c.right))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he)

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (PeelState M) :=
  Function.Injective.countable (f := fun z : PeelState M => (z.disk,z.frame))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)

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

instance (x : PalmSample) : Countable (MosaicPiece x) :=
  Function.Injective.countable (f := fun p : MosaicPiece x =>
    (p.request,p.first,p.last,p.before,p.after,p.events,p.outerStart,p.outerStop))
    (by rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨i,j,k,l,m,n,o,p⟩ he; simpa using he)

instance (x : PalmSample) : MeasurableSpace (MosaicPiece x) := ⊤
instance (x : PalmSample) : DiscreteMeasurableSpace (MosaicPiece x) := ⟨fun _ => trivial⟩

/-- Evaluate a countable family of measurable readers at a measurable index. -/
theorem measurable_varying {Ω C B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B]
    {f : Ω → C → B} (hf : ∀ c, Measurable (fun x => f x c))
    {g : Ω → C} (hg : Measurable g) : Measurable (fun x => f x (g x)) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × C => f p.1 p.2) hf).comp
    (measurable_id.prodMk hg)

/-- A reader constant on the fibres of a countable measurable map is measurable. -/
theorem measurable_fibres {Ω C B : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace B] (f : Ω → B) {g : Ω → C} (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : Measurable f := by
  let F : C → B := fun c => if hc : ∃ x, g x = c then f hc.choose
    else f (Classical.choice inferInstance)
  have he : f = F ∘ g := by
    funext x
    have hx : ∃ y, g y = g x := ⟨x,rfl⟩
    simp only [Function.comp_apply, F, dite_eq_left hx]
    exact h _ _ hx.choose_spec.symm
  rw [he]
  exact (measurable_of_countable F).comp hg

@[fun_prop] theorem mosaicTime_measurable (t : MosaicTime) :
    Measurable fun m => mosaicTime m t := by
  cases t <;> simp only [mosaicTime] <;> fun_prop

@[fun_prop] theorem timeInterior_measurable (t : MosaicTime) :
    Measurable fun m => t.Interior m := by
  cases t <;> simp only [MosaicTime.Interior] <;> fun_prop

@[fun_prop] theorem designatedStep_measurable (x : PalmSample) (P : ℝ)
    (q : MosaicRequests) (a : S12.Address) (i : ℕ) :
    Measurable fun m => designatedStep x P q m a i := by
  exact (measurable_of_countable (fun ranks : List ℕ =>
    designatedStep x P q (0,ranks) a i)).comp measurable_snd

@[fun_prop] theorem requestStep_measurable (x : PalmSample) (P : ℝ)
    (q : MosaicRequests) (a : S12.Address) (t : MosaicTime) :
    Measurable fun m => requestStep x P q m a t := by
  cases t with
  | start | stop => exact measurable_const
  | beforeJump i =>
    exact (measurable_of_countable (fun n : Option ℕ => n.getD 0)).comp
      (designatedStep_measurable x P q a i)
  | afterJump i =>
    exact (measurable_of_countable (fun n : Option ℕ => (n.map (· + 1)).getD 0)).comp
      (designatedStep_measurable x P q a i)
  | mark lo hi k =>
    exact (measurable_const.mul (mosaicTime_measurable (.mark lo hi k))).nat_floor

@[fun_prop] theorem validTime_measurable (x : PalmSample) (P : ℝ)
    (q : MosaicRequests) (a : S12.Address) (t : MosaicTime) :
    Measurable fun m => ValidTime x P q m a t := by
  unfold ValidTime
  apply Measurable.and (timeInterior_measurable t)
  apply Measurable.and measurable_const
  apply Measurable.forall
  intro i
  apply Measurable.imp measurable_const
  exact (measurable_of_countable (fun n : Option ℕ => (n.isSome : Prop))).comp
    (designatedStep_measurable x P q a i)

@[fun_prop] theorem readMosaicPiece_measurable (x : PalmSample) (P : ℝ)
    (qs : MosaicRequests) (i : ℕ) (q : MosaicRequest) :
    Measurable fun m => readMosaicPiece x P qs m i q := by
  cases q with
  | fresh a => exact measurable_const
  | sweep a t u =>
    apply measurable_fibres _ ((requestStep_measurable x P qs a t).prodMk
      (requestStep_measurable x P qs a u))
    intro m m' he
    obtain ⟨ht, hu⟩ := Prod.mk.inj he
    simp only [readMosaicPiece, MosaicRequest.address, ht, hu]
  | terminal a t =>
    apply measurable_fibres _ (requestStep_measurable x P qs a t)
    intro m m' he
    simp only [readMosaicPiece, MosaicRequest.address, he]
  | central t u =>
    apply measurable_fibres _
      ((((measurable_const : Measurable fun _ : MosaicMarks => (palmBlue x : ℝ))).mul (mosaicTime_measurable t)).nat_floor.prodMk
        (((measurable_const : Measurable fun _ : MosaicMarks => (palmBlue x : ℝ))).mul (mosaicTime_measurable u)).nat_floor)
    intro m m' he
    obtain ⟨ht, hu⟩ := Prod.mk.inj he
    dsimp only [Pi.mul_apply, Function.comp_apply] at ht hu
    simp only [readMosaicPiece, MosaicRequest.address, ht, hu]
  | bridge a ε =>
    exact (measurable_of_countable (fun ranks : List ℕ =>
      readMosaicPiece x P qs (0,ranks) i (.bridge a ε))).comp measurable_snd
  | face a ε =>
    exact (measurable_of_countable (fun ranks : List ℕ =>
      readMosaicPiece x P qs (0,ranks) i (.face a ε))).comp measurable_snd
  | chunk a ε t u =>
    change Measurable fun m : MosaicMarks =>
      (fun m ranks => readMosaicPiece x P qs (m.1,ranks) i (.chunk a ε t u)) m m.2
    refine measurable_varying (f := fun (m : MosaicMarks) ranks =>
      readMosaicPiece x P qs (m.1,ranks) i (.chunk a ε t u)) ?_ measurable_snd
    intro ranks
    unfold readMosaicPiece
    dsimp only [MosaicRequest.address]
    split
    · exact measurable_const
    · rename_i j e hz
      let runs := match e.step with | .face _ v => v | _ => []
      apply measurable_fibres _
        (((((measurable_const : Measurable fun _ : MosaicMarks => (runs.length : ℝ))).mul ((mosaicTime_measurable t).comp
          (measurable_fst.prodMk ((measurable_const : Measurable fun _ : MosaicMarks => ranks))))).nat_floor).prodMk
          ((((measurable_const : Measurable fun _ : MosaicMarks => (runs.length : ℝ))).mul ((mosaicTime_measurable u).comp
          (measurable_fst.prodMk ((measurable_const : Measurable fun _ : MosaicMarks => ranks))))).nat_floor))
      intro m m' he
      obtain ⟨ht, hu⟩ := Prod.mk.inj he
      dsimp only [Pi.mul_apply, Function.comp_apply] at ht hu
      congr 1

end CriticalFK.P532
