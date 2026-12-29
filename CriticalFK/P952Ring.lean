import CriticalFK.P659RootCoin
import CriticalFK.P659Loops

/-! P952: an exposed ring is a complete physical loop, so its coin is not read by the survivor. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P952
open I01 S03 S08 S48 P490 P656 P659 F14

/-- The loop next to the root of a disk (a dummy value beside an uncrossed dart). -/
def rootKey {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : ℕ :=
  ((boundaryDart D.filling.2 0).map
    (fun a => sideLoop M (D.dart (diskNext _ (diskFlip _ a))))).getD 0

/-- The side given by the coin of one physical loop. -/
def dirOf (u : Seeds) (K : ℕ) : Side := if loopSign u K then .right else .left

theorem rootKey_join {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}
    {α : Type} {f g : α → α} {c : α → Prop} {root : α} {e}
    (hp : 0<D.filling.1) (h : IsJoin D.filling f g c root e) :
    rootKey D=sideLoop M (D.dart (diskNext _ (diskFlip _ (e root)))) := by
  simp only [rootKey,h.2.2.2 0 hp,Function.iterate_zero,Function.id_def,
    Option.map_some,Option.getD_some]

/-- A family of flags closed under the two loop moves contains whole loops. -/
theorem closed_loop {n : ℕ+} (M : ST1.Decorated n) (S : Set (ST1.Flag n))
    (hl : ∀ t ∈ S, ST1.across M.1.val 1 t ∈ S) (hs : ∀ t ∈ S, seam M t ∈ S)
    {t v : ST1.Flag n} (ht : t ∈ S) (h : physicalLoopKey M t=physicalLoopKey M v) : v ∈ S := by
  have hr := SimpleGraph.ConnectedComponent.exact ((loopKey_iff M _ _).mp h)
  have he : (t ∈ S)=(v ∈ S) := P70.reachable_invariant _ (fun a => a ∈ S) (fun a b hab => by
    have h1 : ∀ c, ST1.across M.1.val 1 c ∈ S ↔ c ∈ S := fun c =>
      ⟨fun hc => by have := hl _ hc; rwa [P70.across_involutive] at this,hl c⟩
    have h2 : ∀ c, seam M c ∈ S ↔ c ∈ S := fun c =>
      ⟨fun hc => by have := hs _ hc; rwa [P70.seam_involutive] at this,hs c⟩
    rcases hab.2 with (h | h) | (h | h)
    · rw [← h]; exact propext (h1 a).symm
    · rw [← h]; exact propext (h2 a).symm
    · rw [← h]; exact propext (h1 b)
    · rw [← h]; exact propext (h2 b)) hr
  exact he ▸ ht

/-- The ring darts of a face contain every flag of their loop. -/
theorem ring_complete {n : ℕ+} {m : ℕ} {M : ST1.Decorated n} (f : Fin m × Bool → TutteSide M)
    (w : Fin m → Bool) (hc : ∀ i b, ∃ t, f (i,b)=.inl t)
    (hf : ∀ i b, ∃ q, tutteFlip M (f (i,b))=f q)
    (hn : ∀ i, tutteNext M (f (i,w i))=f (i,!w i))
    {i b} {v t : ST1.Flag n} (hv : f (i,b)=.inl v)
    (h : physicalLoopKey M v=physicalLoopKey M t) : ∃ q, f q=.inl t := by
  have hseam : ∀ i t v, f (i,w i)=.inl t → f (i,!w i)=.inl v → v=seam M t := by
    intro i t v h1 h2
    have h3 := hn i
    rw [h1,h2] at h3
    rcases P84.next_cases M t with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] at h3
    · exact (Sum.inl.inj h3).symm
    · cases h3
  refine closed_loop M {t | ∃ q, f q=.inl t} ?_ ?_ ⟨_,hv⟩ h
  · rintro t ⟨⟨i,b⟩,ht⟩
    obtain ⟨q,hq⟩ := hf i b
    rw [ht] at hq
    exact ⟨q,hq.symm⟩
  · rintro t ⟨⟨i,b⟩,ht⟩
    by_cases hb : b=w i
    · subst hb
      obtain ⟨v,hv⟩ := hc i (!w i)
      exact ⟨(i,!w i),by rw [← hseam i t v ht hv]; exact hv⟩
    · obtain rfl : b=!w i := by
        revert hb; cases b <;> cases w i <;> simp
      obtain ⟨v,hv⟩ := hc i (w i)
      refine ⟨(i,w i),?_⟩
      rw [hseam i v t hv ht,P70.seam_involutive]
      exact hv

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u : Seeds}

theorem face_root {z : PeelState (ST1.representative y.1)} (hz : Located z.disk) (hv : z.Valid)
    {D : Filling} {r} (hr : Rooted z D r)
    {s : Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative y.1)}
    (h : EmbeddedFace (k:=k) (y,u) z s runs C R) :
    (∀ d t, R.dart d=.inl t → physicalLoopKey (ST1.representative y.1) t ≠ rootKey (atRoot z.disk D r)) ∧
    s=dirOf u (rootKey (atRoot z.disk D r)) ∧
    ∀ u' : Seeds, s=dirOf u' (rootKey (atRoot z.disk D r)) →
      EmbeddedFace (k:=k) (y,u') z s runs C R := by
  obtain ⟨hk,hsum,hper,e,hm,hC,hR,hbC,hbR,i,v,hi,hs,hpt⟩ := h
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hp := valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hp
    omega)
  obtain ⟨j,hj,_,hn⟩ := H.next_flipRoot
  have hring := face_ring_keys (x:=(y,u)) hz hm
  have hcross : ∀ i b, ∃ t, z.disk.dart (e (.inr (i,b)))=.inl t :=
    fun i b => (hz.cross _).1 ((hm.2.2.1 _).1 trivial)
  have hp : 0<(atRoot z.disk D r).filling.1 := by
    change 0<D.1
    rw [hr.per,valid_perimeter hv]; simp [SideLengths.perimeter]
  have hK : rootKey (atRoot z.disk D r)=
      sideLoop _ (z.disk.dart (e (.inr (j,true)))) := by
    rw [rootKey_join hp (hr.join hv.1 hm)]
    change sideLoop _ (z.disk.dart (r (diskNext D.2 (diskFlip D.2 (r.symm (e (.inl (.inr false))))))))=_
    rw [hr.1.choose_spec.2.2.1,hr.1.choose_spec.2.1,r.apply_symm_apply,← hm.1,← hm.2.1]
    exact congrArg (fun q => sideLoop _ (z.disk.dart (e q))) hn
  have hv' : physicalLoopKey (ST1.representative y.1) v=rootKey (atRoot z.disk D r) := by
    have := hring i ((runWord s runs)[i]) j true
    rw [hi] at this
    exact this.trans hK.symm
  have hside : ∀ w : Seeds, physicalDirection (k:=k) (y,w) v=
      loopSign w (rootKey (atRoot z.disk D r)) := fun w => congrArg (loopSign w) hv'
  refine ⟨?_,?_,?_⟩
  · intro d t ht he
    obtain ⟨q,hq⟩ := ring_complete (fun q => z.disk.dart (e (.inr q)))
      (fun i => (runWord s runs)[i]) hcross (fun i b => by
        have hf := hz.flip (e (.inr (i,b)))
        rw [← hm.1] at hf
        cases b
        · exact ⟨_,hf.symm⟩
        · exact ⟨_,hf.symm⟩) (fun i => by
        have hc : diskCrossed z.disk.filling.2 (e (.inr (i,(runWord s runs)[i]))) :=
          (hm.2.2.1 _).1 trivial
        rw [← hz.next _ (fun h => h.uncrossed hc),← hm.2.1,next_ring,ite_eq_left rfl])
      hi (hv'.trans he.symm)
    rw [hR] at ht
    have := e.injective (hv.1 (ht.trans hq.symm))
    cases this
  · simpa only [dirOf,hside] using hs
  · intro u' hu
    refine ⟨hk,hsum,hper,e,hm,hC,hR,hbC,hbR,i,v,hi,?_,hpt⟩
    simpa only [dirOf,hside] using hu

/-- Events read only the coin beside the root. -/
theorem event_fits {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {D : Filling} {r} (hr : Rooted z D r) {a : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (k:=k) (y,u) z a) :
    P480.Fits (dirOf u (rootKey (atRoot z.disk D r))) a.step := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,_,_,_,hm⟩ := ha
  dsimp only at hm ⊢
  cases step with
  | bridge s j => trivial
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement co => exact (face_root hz hv hr hm.2.2.1).2.1

theorem event_transfer {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {D : Filling} {r} (hr : Rooted z D r) {a : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (k:=k) (y,u) z a) {u' : Seeds}
    (hu : P480.Fits (dirOf u' (rootKey (atRoot z.disk D r))) a.step) :
    IsPeelEvent (k:=k) (y,u') z a := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,h1,h2,h3,hm⟩ := ha
  refine ⟨hv,h1,h2,h3,?_⟩
  dsimp only at hm hu ⊢
  cases step with
  | bridge s j => cases inst <;> exact hm
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement co =>
      exact ⟨hm.1,hm.2.1,(face_root hz hv hr hm.2.2.1).2.2 u' hu,hm.2.2.2⟩

theorem face_fresh {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {D : Filling} {r} (hr : Rooted z D r) {a : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (k:=k) (y,u) z a) {s runs} (hs : a.step=.face s runs) :
    ∀ d t, a.after.disk.dart d=.inl t →
      physicalLoopKey (ST1.representative y.1) t ≠ rootKey (atRoot z.disk D r) := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,_,_,_,hm⟩ := ha
  dsimp only at hm hs ⊢
  subst hs
  cases inst with
  | bridge => cases hm
  | face s' degree replacement co => exact (face_root hz hv hr hm.2.2.1).1

end CriticalFK.P952
