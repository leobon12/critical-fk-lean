import CriticalFK.P491RingFlags
import CriticalFK.P491LoopPerimeters

/-! Flag coordinates on a discovered central ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84

section
variable {D E B X : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
  {f : DiskDart B.2 → DiskDart X.2} (hf : DiskEmbedding B X f)
  (H : Frame X) (k : Fin w.length)

def centralFlag (i : Fin w.length) (b : Bool) : Flag (ST4.size H.cap.index) :=
  (cap_flag H _ ((hf.cross _).mp (ring_crossed he i b))).choose

lemma centralFlag_spec (i : Fin w.length) (b : Bool) :
    H.cap.darts (.inl (centralFlag he hf H i b)) = .inl (.inl (f (e (.inr (i,b))))) :=
  (cap_flag H _ ((hf.cross _).mp (ring_crossed he i b))).choose_spec

lemma centralFlag_unique {i : Fin w.length} {b : Bool} {t : Flag (ST4.size H.cap.index)}
    (ht : H.cap.darts (.inl t) = .inl (.inl (f (e (.inr (i,b)))))) :
    t = centralFlag he hf H i b :=
  Sum.inl.inj (H.cap.darts.injective (ht.trans (centralFlag_spec he hf H i b).symm))

def centralFlags : (Fin w.length × Bool) ≃
    LoopFlags (representative H.cap.sample.1) (centralLoop he hf H k) :=
  Equiv.ofBijective (fun ib => ⟨centralFlag he hf H ib.1 ib.2,
    centralLoop_flag he hf H k (centralFlag_spec he hf H ib.1 ib.2)⟩) ⟨by
      intro a b hab
      have ht := congrArg (fun t : LoopFlags (representative H.cap.sample.1)
        (centralLoop he hf H k) => H.cap.darts (.inl t.val)) hab
      simp only [centralFlag_spec] at ht
      exact Sum.inr.inj (e.injective (hf.inj (Sum.inl.inj (Sum.inl.inj ht)))), by
      intro t
      obtain ⟨i,b,ht⟩ := centralLoop_flag_fiber he hf H k t.property
      exact ⟨(i,b), Subtype.ext (centralFlag_unique he hf H ht).symm⟩⟩

lemma centralFlag_link (i : Fin w.length) :
    across (representative H.cap.sample.1).1.val 1 (centralFlag he hf H i true) =
      centralFlag he hf H (cyclicNext i) false := by
  apply centralFlag_unique he hf H
  have ht := H.exact.2.1 (.inl (centralFlag he hf H i true))
  change H.cap.darts (.inl (across _ 1 _)) = _ at ht
  rw [centralFlag_spec] at ht
  change H.cap.darts (.inl (across _ 1 _)) = .inl (.inl (diskFlip X.2 _)) at ht
  rw [← hf.flip, ← he.1] at ht
  exact ht

lemma centralFlag_seam_first (i : Fin w.length) :
    seam (representative H.cap.sample.1) (centralFlag he hf H i w[i]) =
      centralFlag he hf H i (!w[i]) := by
  have hfirst := (centralLoop_first he hf H (centralFlag_spec he hf H i w[i])).mpr rfl
  have ht := cap_inner_next H (hf.inner (inner_of_crossed (ring_crossed he i w[i]))) _
    (centralFlag_spec he hf H i w[i])
  rw [tutteNext_first _ _ hfirst, ← hf.next _ (inner_of_crossed (ring_crossed he i w[i])),
    ← he.2.1] at ht
  simp only [I01.faceNext, ite_true] at ht
  exact centralFlag_unique he hf H ht

lemma centralFlag_seam (i : Fin w.length) (b : Bool) :
    seam (representative H.cap.sample.1) (centralFlag he hf H i b) =
      centralFlag he hf H i (!b) := by
  have h := centralFlag_seam_first he hf H i
  have h' := congrArg (seam (representative H.cap.sample.1)) h
  rw [seam_involutive] at h'
  cases hw : w[i] <;> cases b <;>
    simp only [hw, Bool.not_false, Bool.not_true] at h h' ⊢
  · exact h
  · exact h'.symm
  · exact h'.symm
  · exact h

lemma centralFlag_bits (i j : Fin w.length) (b c : Bool) :
    ((centralFlag he hf H i b).2 ^^ b) = ((centralFlag he hf H j c).2 ^^ c) := by
  let q : Fin w.length → Bool → Bool := fun i b => (centralFlag he hf H i b).2 ^^ b
  have hb : ∀ i, q i true = q i false := by
    intro i
    have h := congrArg Prod.snd (centralFlag_seam he hf H i false)
    rw [seam_bit] at h
    simp only [Bool.not_false] at h
    change ((centralFlag he hf H i true).2 ^^ true) = ((centralFlag he hf H i false).2 ^^ false)
    rw [← h]; simp
  have hn : ∀ i, q i true = q (cyclicNext i) true := by
    intro i
    rw [hb (cyclicNext i)]
    have h := congrArg Prod.snd (centralFlag_link he hf H i)
    rw [across_bit] at h
    change ((centralFlag he hf H i true).2 ^^ true) = ((centralFlag he hf H (cyclicNext i) false).2 ^^ false)
    rw [← h]; simp
  have hh : q i true = q j true :=
    same_forward (p := cycP w.length) (fun j => q i true = q j true)
      (fun j hj => hj.trans (hn j)) (cycP_trans i j) rfl
  change q i b = q j c
  cases b <;> cases c <;> simpa only [← hb] using hh

include k in
lemma centralFlag_colour : ∃ b : Bool, ∀ i c,
    (centralFlag he hf H i c).1.1 ∈ (representative H.cap.sample.1).2 ↔ w[i] = b := by
  refine ⟨(centralFlag he hf H k false).2, ?_⟩
  intro i c
  have hb := centralFlag_bits he hf H i k c false
  have hh := centralLoop_first he hf H (centralFlag_spec he hf H i c)
  unfold firstFlag at hh
  cases hc : c <;> cases hi : (centralFlag he hf H i c).2 <;>
    cases hk : (centralFlag he hf H k false).2 <;> cases hw : w[i] <;>
    by_cases hm : (centralFlag he hf H i c).1.1 ∈ (representative H.cap.sample.1).2 <;>
    simp_all

end
end CriticalFK.P491
