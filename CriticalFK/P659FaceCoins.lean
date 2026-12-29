import CriticalFK.P659Located

/-! P659: one exposed ring uses one physical coin, independently of its witness. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P490 P656 P84

def sideLoop {n : ℕ+} (M : ST1.Decorated n) : TutteSide M → ℕ
  | .inl t => physicalLoopKey M t
  | .inr _ => 0

theorem sideLoop_flip {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) :
    sideLoop M (tutteFlip M (.inl t))=sideLoop M (.inl t) :=
  physicalLoopKey_eq M _ _ (P70.link_component M t)

theorem sideLoop_next {n : ℕ+} (M : ST1.Decorated n) {t u : ST1.Flag n}
    (h : tutteNext M (.inl t)=.inl u) :
    sideLoop M (.inl t)=sideLoop M (.inl u) := by
  rcases next_cases M t with ⟨h1,_⟩ | ⟨h1,_⟩
  · obtain rfl := Sum.inl.inj (h.symm.trans h1)
    exact (physicalLoopKey_eq M _ _ (P70.seam_component M t)).symm
  · rw [h1] at h
    cases h

theorem ring_sideLoop {n : ℕ+} {m : ℕ} {M : ST1.Decorated n}
    (f : Fin m × Bool → TutteSide M) (w : Fin m → Bool)
    (hc : ∀ i b, ∃ t, f (i,b)=.inl t)
    (hf : ∀ i, f (cyclicNext i,false)=tutteFlip M (f (i,true)))
    (hn : ∀ i, tutteNext M (f (i,w i))=f (i,!w i)) :
    ∀ i b j c, sideLoop M (f (i,b))=sideLoop M (f (j,c)) := by
  have hb : ∀ i, sideLoop M (f (i,false))=sideLoop M (f (i,true)) := by
    intro i
    obtain ⟨t,ht⟩ := hc i (w i)
    obtain ⟨u,hu⟩ := hc i (!w i)
    have hh := hn i
    rw [ht,hu] at hh
    have hk := sideLoop_next M hh
    rw [← ht,← hu] at hk
    cases hw : w i <;> simp only [hw,Bool.not_false,Bool.not_true] at hk
    · exact hk
    · exact hk.symm
  have hs : ∀ i, sideLoop M (f (cyclicNext i,true))=sideLoop M (f (i,true)) := by
    intro i
    rw [← hb,hf]
    obtain ⟨t,ht⟩ := hc i true
    rw [ht,sideLoop_flip]
  have he : ∀ i j, sideLoop M (f (i,true))=sideLoop M (f (j,true)) := by
    intro i j
    exact sameCycle_inv (cycP m) (fun i => sideLoop M (f (i,true))) hs (cycP_trans i j)
  intro i b j c
  cases b <;> cases c <;> simp only [hb,he i j]

theorem face_ring_keys {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk)
    {p q : ℕ} {A : Disk p} {B : Disk q} {w : List Bool}
    {e : FaceDart A B w.length ≃ DiskDart z.disk.filling.2}
    (hm : ActiveModel z (faceFlip A B) (faceNext A B w) (faceCrossed A B)
      (.inl (.inr false)) e) :
    ∀ i b j c, sideLoop (ST1.representative x.1.1) (z.disk.dart (e (.inr (i,b))))=
      sideLoop (ST1.representative x.1.1) (z.disk.dart (e (.inr (j,c)))) := by
  have hc : ∀ i b, diskCrossed z.disk.filling.2 (e (.inr (i,b))) :=
    fun i b => (hm.2.2.1 _).1 trivial
  apply ring_sideLoop (fun y => z.disk.dart (e (.inr y))) (fun i => w[i])
  · intro i b
    exact (hz.cross _).1 (hc i b)
  · intro i
    rw [← hz.flip,← hm.1]
    rfl
  · intro i
    rw [← hz.next _ (fun h => h.uncrossed (hc i (w[i]))),← hm.2.1,next_ring,if_pos rfl]

theorem face_physical_side {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk) (hv : z.Valid)
    {s : F14.Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative x.1.1)}
    (h : EmbeddedFace x z s runs C R) :
    ∃ e : FaceDart C.filling.2 R.filling.2 (runWord s runs).length ≃ DiskDart z.disk.filling.2,
      ActiveModel z (faceFlip C.filling.2 R.filling.2) (faceNext C.filling.2 R.filling.2 (runWord s runs))
        (faceCrossed C.filling.2 R.filling.2) (.inl (.inr false)) e ∧
      ∃ t, z.disk.dart (diskNext _ (diskFlip _ (e (.inl (.inr false)))))=.inl t ∧
        s=if physicalDirection x t then .right else .left := by
  obtain ⟨hk,hsum,hper,e,hm,_,_,_,_,i,u,hu,hs,_⟩ := h
  refine ⟨e,hm,?_⟩
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hp := valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hp
    omega)
  obtain ⟨j,hj,_,hn⟩ := H.next_flipRoot
  obtain ⟨t,ht⟩ := (hz.cross (e (.inr (j,true)))).1 ((hm.2.2.1 _).1 trivial)
  refine ⟨t,?_,?_⟩
  · rw [← hm.1,← hm.2.1]
    change z.disk.dart (e (faceNext _ _ _ (.inl (.inr true))))=.inl t
    rw [hn,ht]
  have he := face_ring_keys hz hm i ((runWord s runs)[i]) j true
  rw [hu,ht] at he
  change physicalLoopKey _ u=physicalLoopKey _ t at he
  unfold physicalDirection at hs ⊢
  rw [he] at hs
  exact hs

#print axioms face_physical_side
end CriticalFK.P659
