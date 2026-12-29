import CriticalFK.P503FaceOutside

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv S03 ST1 P73

variable {l q k : ℕ} (D : Disk l) (E : Disk q)
  (hk : 0 < k) (hle : k ≤ q+1) (w : RingWord k l)
  (word : List Bool) (hlen : word.length = k+l)
  (hw : ∀ i : Fin (k+l), word[finCongr hlen.symm i] = w.val i)

theorem faceLabels_flip (a : (faceRing E D k hk hle w).Y) :
    faceLabels D E hk hle w word hlen ((faceRing E D k hk hle w).gFlip a) =
      I01.faceFlip D E (faceLabels D E hk hle w word hlen a) := by
  rcases a with a | ⟨i,b⟩
  · exact congrArg Sum.inl (outerLabels_flip D E a)
  · cases b
    · change (Sum.inr (finCongr hlen.symm (cyclicPrev i),true) : I01.FaceDart D E word.length) =
        .inr (cyclicPrev (finCongr hlen.symm i),true)
      congr 2
      apply Fin.ext
      simp only [cyclicPrev,finCongr_apply,Fin.val_cast,hlen]
    · change (Sum.inr (finCongr hlen.symm (cyclicNext i),false) : I01.FaceDart D E word.length) =
        .inr (cyclicNext (finCongr hlen.symm i),false)
      congr 2
      apply Fin.ext
      simp only [cyclicNext,finCongr_apply,Fin.val_cast,hlen]

include hk hle hw in
theorem faceBase_injective : Function.Injective (I01.faceBase D E word) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := (finCongr hlen.symm).surjective i
  obtain ⟨j,rfl⟩ := (finCongr hlen.symm).surjective j
  rw [faceLabels_base D E hk hle w word hlen hw,
    faceLabels_base D E hk hle w word hlen hw] at hij
  exact congrArg (finCongr hlen.symm) ((faceRing E D k hk hle w).inj
    ((outerLabels D E).injective (Sum.inl.inj (Option.some.inj hij))))

include hw in
theorem faceNext_base (i : Fin (k+l)) :
    I01.faceNext D E word (.inl (outerLabels D E ((faceRing E D k hk hle w).base i))) =
      .inr (finCongr hlen.symm i,w.val i) := by
  have hb := faceLabels_base D E hk hle w word hlen hw i
  have H : ∃ j, I01.faceBase D E word j =
      some (.inl (outerLabels D E ((faceRing E D k hk hle w).base i))) := ⟨_,hb⟩
  have he : H.choose = finCongr hlen.symm i :=
    faceBase_injective D E hk hle w word hlen hw (H.choose_spec.trans hb.symm)
  rw [I01.faceNext,dif_pos H]
  simp only [he,hw]

theorem faceNext_out (a : I01.BridgeDart D E)
    (h : ¬ ∃ i, I01.faceBase D E word i = some (.inl a)) :
    I01.faceNext D E word (.inl a) =
      faceFallback D E (word.filter id).length word.length a := by
  rcases a with (d | d) | (_ | _) <;>
    simp only [I01.faceNext,dif_neg h,faceFallback]

include hw in
theorem faceLabels_next (a : (faceRing E D k hk hle w).Y) :
    faceLabels D E hk hle w word hlen ((faceRing E D k hk hle w).gNext a) =
      I01.faceNext D E word (faceLabels D E hk hle w word hlen a) := by
  let G := faceRing E D k hk hle w
  rcases a with a | ⟨i,b⟩
  · by_cases ha : ∃ i, G.base i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [G.gNext_base]
      exact (faceNext_base D E hk hle w word hlen hw i).symm
    · have hx : ∀ i, G.base i ≠ a := fun i hi => ha ⟨i,hi⟩
      have hn : ¬ ∃ i, I01.faceBase D E word i = some (.inl (outerLabels D E a)) := by
        rintro ⟨i,hi⟩
        obtain ⟨j,rfl⟩ := (finCongr hlen.symm).surjective i
        rw [faceLabels_base D E hk hle w word hlen hw] at hi
        exact hx j ((outerLabels D E).injective (Sum.inl.inj (Option.some.inj hi)))
      rw [G.gNext_out a hx]
      change Sum.inl (outerLabels D E (faceOuterPerm E D k a)) =
        I01.faceNext D E word (.inl (outerLabels D E a))
      rw [faceNext_out D E word _ hn]
      have hc := word_blue_count (q := q) w word hlen hw
      rw [hc]
      exact outerLabels_outside D E hk hle w word.length a hx
  · change faceLabels D E hk hle w word hlen
        (if b = w.val i then .inr (i,!b) else .inl (G.base i)) =
      (if b = word[finCongr hlen.symm i] then .inr (finCongr hlen.symm i,!b)
        else (I01.faceBase D E word (finCongr hlen.symm i)).getD
          (.inr (finCongr hlen.symm i,b)))
    rw [hw]
    split_ifs with h
    · rfl
    · rw [faceLabels_base D E hk hle w word hlen hw]
      rfl

theorem faceLabels_crossed (a : (faceRing E D k hk hle w).Y) :
    (Sum.elim (faceOuterCrossed E D) (fun _ => True)) a ↔
      I01.faceCrossed D E (faceLabels D E hk hle w word hlen a) := by
  cases a with
  | inl a => exact outerLabels_crossed D E a
  | inr a => rfl

end CriticalFK.P503
