import CriticalFK.P959Side
import CriticalFK.P804Loops
import CriticalFK.P656Halt
import CriticalFK.P659Located

/-! P959: one step of the physical route reads one loop, and this loop does not
touch the surviving disk afterwards. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P959
open I01 S03 S08 S48 P490 P656 P659 F14

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- The loop which the next face reads, seen from the active dart `d`. -/
def ringKey (z : PeelState (ST1.representative y.1)) (d : DiskDart z.disk.filling.2) : ℕ :=
  sideLoop (ST1.representative y.1) (z.disk.dart (diskNext _ (diskFlip _ d)))

/-- No crossed dart of the disk belongs to the loop `i`. -/
def Avoids (D : EmbeddedDisk (ST1.representative y.1)) (i : ℕ) : Prop :=
  ∀ a t, D.dart a = .inl t → physicalLoopKey (ST1.representative y.1) t ≠ i

/-- All crossed darts of the ring at the active dart have the key `ringKey`. -/
theorem ring_key {z : PeelState (ST1.representative y.1)} (hz : Located z.disk) (hv : z.Valid)
    {d : DiskDart z.disk.filling.2} (hd : sideNumber (z.disk.dart d) = z.frame.active)
    {s : Side} {runs : List ℕ} {A B : Filling}
    {e : FaceDart A.2 B.2 (runWord s runs).length ≃ DiskDart z.disk.filling.2}
    (hk : 0 < runs.length) (hsum : runs.sum = A.1) (hper : B.1 + 2 = z.disk.filling.1 + runs.length)
    (hm : ActiveModel z (faceFlip A.2 B.2) (faceNext A.2 B.2 (runWord s runs))
      (faceCrossed A.2 B.2) (.inl (.inr false)) e) (i : Fin (runWord s runs).length) (b : Bool) :
    sideLoop (ST1.representative y.1) (z.disk.dart (e (.inr (i,b)))) = ringKey z d := by
  have H := run_RW A.2 B.2 s hk hsum.symm (by
    have hp := valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hp
    omega)
  obtain ⟨j,hj,_,hn⟩ := H.next_flipRoot
  have hr : e (.inl (.inr false)) = d := hv.1 (sideNumber_injective (hm.2.2.2.trans hd.symm))
  have h1 := face_ring_keys (x := (y,fun _ => 0)) hz hm i b j true
  refine h1.trans ?_
  unfold ringKey
  rw [← hr,← hm.1,← hm.2.1]
  change _ = sideLoop _ (z.disk.dart (e (faceNext _ _ _ (.inl (.inr true)))))
  rw [hn]

/-- The side of a physical face is the sign of the loop `ringKey`. -/
theorem face_side {u : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    (hv : z.Valid) {d : DiskDart z.disk.filling.2}
    (hd : sideNumber (z.disk.dart d) = z.frame.active) {s : Side} {runs : List ℕ} {C R}
    (h : EmbeddedFace (y,u) z s runs C R) : s = sd (loopSign u (ringKey z d)) := by
  obtain ⟨hk,hsum,hper,e,hm,_,_,_,_,i,t,ht,hs,_⟩ := h
  have he := ring_key hz hv hd hk hsum hper hm i ((runWord s runs)[i])
  rw [ht] at he
  change physicalLoopKey _ t = _ at he
  rw [← he]
  exact hs

/-- An event survives a change of the signs if its own loop keeps its sign. -/
theorem event_transfer {u v : Seeds} {z : PeelState (ST1.representative y.1)}
    {a : PeelEvent (ST1.representative y.1)}
    (h : ∀ s runs, a.step = .face s runs → ∀ c t, z.disk.dart c = .inl t →
      s = (if physicalDirection (y,u) t then .right else .left) →
      EmbeddedFace (y,u) z s runs a.child a.after.disk →
      (∃ (e : FaceDart a.child.filling.2 a.after.disk.filling.2 (runWord s runs).length ≃
          DiskDart z.disk.filling.2) (i : _) (b : Bool),
        ActiveModel z (faceFlip _ _) (faceNext _ _ (runWord s runs)) (faceCrossed _ _)
          (.inl (.inr false)) e ∧ e (.inr (i,b)) = c) →
      s = (if physicalDirection (y,v) t then .right else .left))
    (ha : IsPeelEvent (y,u) z a) : IsPeelEvent (y,v) z a := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  refine ⟨hz,hZ,hs,hl,?_⟩
  dsimp only at hm h ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p => exact hm
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree xs co =>
      obtain ⟨h1,h2,hF,h3⟩ := hm
      refine ⟨h1,h2,?_,h3⟩
      have hF' := hF
      obtain ⟨hk,hsum,hper,e,he,hC,hR,hc,hr,i,t,ht,hside,hp⟩ := hF
      exact ⟨hk,hsum,hper,e,he,hC,hR,hc,hr,i,t,ht,
        h s runs rfl _ t ht hside hF' ⟨e,i,_,he,rfl⟩,hp⟩

theorem nextPeel_of_iff {u v : Seeds} {z : PeelState (ST1.representative y.1)}
    (h : ∀ a, IsPeelEvent (y,u) z a ↔ IsPeelEvent (y,v) z a) :
    nextPeel (y,u) z = nextPeel (y,v) z := by
  have he : IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := funext fun a => propext (h a)
  unfold nextPeel
  rw [he]

theorem event_same_sign {u v : Seeds} {z : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) (hv : z.Valid) {d : DiskDart z.disk.filling.2}
    (hd : sideNumber (z.disk.dart d) = z.frame.active)
    {a : PeelEvent (ST1.representative y.1)}
    (h : ∀ s runs, a.step = .face s runs → loopSign u (ringKey z d) = loopSign v (ringKey z d))
    (ha : IsPeelEvent (y,u) z a) : IsPeelEvent (y,v) z a := by
  apply event_transfer _ ha
  rintro s runs hs c t hc hside ⟨hk,hsum,hper,_⟩ ⟨e,i,b,hm,rfl⟩
  have he := ring_key hz hv hd hk hsum hper hm i b
  rw [hc] at he
  change physicalLoopKey _ t = _ at he
  have hh := h s runs hs
  rw [← he] at hh
  have hp : physicalDirection (y,u) t = physicalDirection (y,v) t := hh
  rw [hp] at hside
  exact hside

/-- After a face its loop does not touch the survivor. -/
theorem face_avoids {u : Seeds} {z : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) {d : DiskDart z.disk.filling.2}
    (hd : sideNumber (z.disk.dart d) = z.frame.active)
    {a : PeelEvent (ST1.representative y.1)} {s : Side} {runs : List ℕ}
    (hs : a.step = .face s runs) (ha : IsPeelEvent (y,u) z a) :
    Avoids a.after.disk (ringKey z d) := by
  have hloc := (event_located hz ha).2
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,hZ,_,_,hm⟩ := ha
  dsimp only at hs hm hloc ⊢
  subst hs
  cases inst with
  | bridge => cases hm
  | face s' degree xs co =>
    obtain ⟨_,_,⟨hk,hsum,hper,e,hm,_,hR,_,_,i,t,ht,_⟩,_⟩ := hm
    have he := ring_key hz hv hd hk hsum hper hm i ((runWord s runs)[i])
    rw [ht] at he
    change physicalLoopKey _ t = _ at he
    intro b w hb hw
    obtain ⟨c,hc⟩ := P804.located_whole hloc hb (hw.trans he.symm)
    have hh := e.injective (hv.1 ((hR c).symm.trans (hc.trans ht.symm)))
    simp at hh

/-- The trace does not read a loop which the disk avoids. -/
theorem trace_avoids {u v : Seeds} {i : ℕ} (h : ∀ j, j ≠ i → loopSign u j = loopSign v j)
    (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (hz : Avoids z.disk i) :
    peelTrace (y,u) fuel z = peelTrace (y,v) fuel z := by
  induction fuel generalizing z with
  | zero => rfl
  | succ fuel ih =>
    have hn : nextPeel (y,u) z = nextPeel (y,v) z := by
      apply nextPeel_of_iff
      intro a
      have hp : ∀ c t, z.disk.dart c = .inl t →
          physicalDirection (y,u) t = physicalDirection (y,v) t := fun c t hc => h _ (hz c t hc)
      constructor <;> refine event_transfer ?_ <;> rintro s runs - c t hc hs - -
      · rw [hp c t hc] at hs; exact hs
      · rw [← hp c t hc] at hs; exact hs
    simp only [peelTrace,hn]
    cases ha : nextPeel (y,v) z with
    | none => rfl
    | some a =>
      refine congrArg (List.cons a) (ih a.after ?_)
      obtain ⟨_,f,_,hf⟩ := event_sub (nextPeel_some ha)
      intro b t hb
      exact hz (f b) t ((hf b).symm.trans hb)

/-- A rooted disk without an event halts, for the coin `s` read at the root. -/
theorem halt_core {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)} {b : SlotFrame}
    (hvalid : (PeelState.mk D b).Valid) (hplaced : Placed D) (hrim : D.boundary = frameRim b)
    (hbad : ¬ ∃ a, IsPeelEvent x ⟨D,b⟩ a) {s : Side}
    (hside : ∀ q, sideNumber (D.dart q) = b.active → ∀ t,
      D.dart (diskNext _ (diskFlip _ q)) = .inl t →
        s = if physicalDirection x t then .right else .left) :
    P480.HaltS s b.lengths D.filling := by
  intro step C F hA hs
  by_contra hnstep
  obtain ⟨c,hstep⟩ := Option.ne_none_iff_exists'.mp hnstep
  have hnum := P480.step_perimeter hstep
  apply hbad
  cases step with
  | bridge t j =>
    cases t with
    | left =>
      obtain ⟨hC,B,_,hper,e,hjoin⟩ := (P480.fatt_left D.filling C F j).mp hA
      apply complete_bridge_left (x := x) hvalid hplaced hrim hjoin hper
      have hh : j+2 ≤ b.left.length := hnum.1
      omega
    | right =>
      obtain ⟨hC,B,_,hper,e,hjoin⟩ := (P480.fatt_right D.filling C F j).mp hA
      apply complete_bridge_right (x := x) hvalid hplaced hrim hjoin hper
      exact hC ▸ hnum.1
  | face t runs =>
    obtain ⟨hk,hC,B,_,hper,e,hjoin⟩ := (P480.fatt_face D.filling C F t runs).mp hA
    apply complete_face (x := x) hvalid hplaced hrim hk hC hjoin hper hnum.2.1
    intro flag hf
    have hs : t = s := hs
    rw [hs]
    exact hside _ (active_join (x := x) hjoin hrim).2.2.2 flag hf

/-- The stopping rule, with the physical sign as the coin. -/
theorem halt_side {u : Seeds} {z : PeelState (ST1.representative y.1)}
    (hz : z.Valid) (h : Placed z.disk) {E : Filling} {r}
    (hr : Rooted z E r) {d : DiskDart z.disk.filling.2}
    (hd : sideNumber (z.disk.dart d) = z.frame.active) (hn : nextPeel (y,u) z = none) :
    P480.HaltS (sd (loopSign u (ringKey z d))) z.frame.lengths E := by
  obtain ⟨i,hi⟩ := hr.1
  have hrim := hr.rim hz
  have hvalid : (PeelState.mk (atRoot z.disk E r) z.frame).Valid :=
    valid_from_rim (x := (y,u)) (hz.1.comp r.injective) (j := 0) ((List.rotate_zero _).trans hrim)
  apply halt_core (x := (y,u)) hvalid (h.reroot hi) hrim
  · rintro ⟨a,ha⟩
    exact nextPeel_none hn ⟨a,event_unroot (x := (y,u)) hz hi ha⟩
  · intro q hq t ht
    have he : r q = d := hz.1 (sideNumber_injective (Eq.trans hq hd.symm))
    have h1 : r (diskNext E.2 (diskFlip E.2 q)) = diskNext _ (diskFlip _ d) :=
      (hi.2.2.1 _).trans (congrArg (diskNext _) ((hi.2.1 q).trans (congrArg (diskFlip _) he)))
    have h2 : z.disk.dart (diskNext _ (diskFlip _ d)) = .inl t :=
      (congrArg z.disk.dart h1).symm.trans ht
    unfold ringKey
    rw [h2]
    rfl

end CriticalFK.P959
