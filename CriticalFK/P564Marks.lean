import CriticalFK.P564FanBorel
import CriticalFK.I01DefsMosaics

/-! For a fixed sample the list of raw pieces is a Borel function of the marks. The proofs follow
`P532Discrete` and `P532Measurability`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

instance countablePiece (x : PalmSample) : Countable (MosaicPiece x) :=
  Function.Injective.countable (f := fun p : MosaicPiece x =>
    (p.request,p.first,p.last,p.before,p.after,p.events,p.outerStart,p.outerStop))
    (by rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨i,j,k,l,m,n,o,p⟩ he; simpa using he)

instance (x : PalmSample) : MeasurableSpace (MosaicPiece x) := ⊤
instance (x : PalmSample) : DiscreteMeasurableSpace (MosaicPiece x) := ⟨fun _ => trivial⟩

/-- A reader constant on the fibres of a countable measurable map is measurable. -/
theorem marks_fibres {Ω C B : Type*} [MeasurableSpace Ω] [Nonempty Ω]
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

@[fun_prop] theorem readMosaicPiece_measurable (x : PalmSample) (P : ℝ)
    (qs : MosaicRequests) (i : ℕ) (q : MosaicRequest) :
    Measurable fun m => readMosaicPiece x P qs m i q := by
  cases q with
  | fresh a => exact measurable_const
  | sweep a t u =>
    apply marks_fibres _ ((requestStep_measurable x P qs a t).prodMk
      (requestStep_measurable x P qs a u))
    intro m m' he
    obtain ⟨ht, hu⟩ := Prod.mk.inj he
    simp only [readMosaicPiece, MosaicRequest.address, ht, hu]
  | terminal a t =>
    apply marks_fibres _ (requestStep_measurable x P qs a t)
    intro m m' he
    simp only [readMosaicPiece, MosaicRequest.address, he]
  | central t u =>
    apply marks_fibres _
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
      apply marks_fibres _
        (((((measurable_const : Measurable fun _ : MosaicMarks => (runs.length : ℝ))).mul ((mosaicTime_measurable t).comp
          (measurable_fst.prodMk ((measurable_const : Measurable fun _ : MosaicMarks => ranks))))).nat_floor).prodMk
          ((((measurable_const : Measurable fun _ : MosaicMarks => (runs.length : ℝ))).mul ((mosaicTime_measurable u).comp
          (measurable_fst.prodMk ((measurable_const : Measurable fun _ : MosaicMarks => ranks))))).nat_floor))
      intro m m' he
      obtain ⟨ht, hu⟩ := Prod.mk.inj he
      dsimp only [Pi.mul_apply, Function.comp_apply] at ht hu
      congr 1


/-- A fixed finite list of discrete readers is measurable jointly. -/
theorem pieceList_measurable {A Ω : Type*} [MeasurableSpace Ω] (x : PalmSample)
    (l : List A) (f : A → Ω → MosaicPiece x) (hf : ∀ a, Measurable (f a)) :
    Measurable fun m => l.map (fun a => f a m) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_of_countable (fun z : MosaicPiece x × List (MosaicPiece x) =>
      z.1 :: z.2)).comp ((hf a).prodMk ih)

theorem finiteMosaicPieces_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable (finiteMosaicPieces x P h) :=
  pieceList_measurable x (mosaicRequests h).zipIdx _
    (fun qi => readMosaicPiece_measurable x P (mosaicRequests h) qi.2 qi.1)

end CriticalFK.P564
