import CriticalFK.P491RingFlagEquiv
import Mathlib.Data.Fintype.Fin

/-! The two perimeters of a central loop are the two letter counts of its ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84

lemma word_count_flags (w : List Bool) (b : Bool) :
    (Finset.univ.filter (fun ib : Fin w.length × Bool => w[ib.1] = b)).card =
      w.count b * 2 := by
  have he : (Finset.univ.filter (fun ib : Fin w.length × Bool => w[ib.1] = b)) =
      (Finset.univ.filter (fun i : Fin w.length => w[i] = b)) ×ˢ (Finset.univ : Finset Bool) := by
    ext ib
    simp
  rw [he, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_bool]
  have hc := Fin.card_filter_univ_eq_vector_get_eq_count b (⟨w,rfl⟩ : List.Vector Bool w.length)
  exact congrArg (fun n => n * 2) hc

section
variable {D E B X : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
  {f : DiskDart B.2 → DiskDart X.2} (hf : DiskEmbedding B X f)
  (H : Frame X) (k : Fin w.length)

lemma centralLoop_count (Q : Flag (ST4.size H.cap.index) → Prop) (b : Bool)
    (hQ : ∀ i c, Q (centralFlag he hf H i c) ↔ w[i] = b) :
    (Finset.univ.filter (fun t => comp (representative H.cap.sample.1) t =
      centralLoop he hf H k ∧ Q t)).card = w.count b * 2 := by
  rw [← word_count_flags w b]
  symm
  apply Finset.card_bij (fun ib _ => centralFlag he hf H ib.1 ib.2)
  · intro ib hib
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hib ⊢
    exact ⟨centralLoop_flag he hf H k (centralFlag_spec he hf H ib.1 ib.2),
      (hQ ib.1 ib.2).mpr hib⟩
  · intro a ha b hb hab
    exact (centralFlags he hf H k).injective (Subtype.ext hab)
  · intro t ht
    obtain ⟨ht,hQ'⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨i,c,hi⟩ := centralLoop_flag_fiber he hf H k ht
    have heq := centralFlag_unique he hf H hi
    refine ⟨(i,c), ?_, heq.symm⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (hQ i c).mp (heq ▸ hQ')

lemma centralLoop_perimeters :
    (bluePerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count true ∧
      redPerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count false) ∨
    (bluePerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count false ∧
      redPerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count true) := by
  obtain ⟨b,hb⟩ := centralFlag_colour he hf H k
  have hblue := centralLoop_count he hf H k (fun t => t.1.1 ∈ (representative H.cap.sample.1).2) b hb
  have hred := centralLoop_count he hf H k (fun t => t.1.1 ∉ (representative H.cap.sample.1).2) (!b)
    (fun i c => by rw [not_congr (hb i c)]; cases b <;> cases h : w[i] <;> simp [h])
  have hb' : bluePerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count b := by
    unfold bluePerimeter
    simpa [comp] using congrArg (fun n : ℕ => n / 2) hblue
  have hr' : redPerimeter (representative H.cap.sample.1) (centralLoop he hf H k) = w.count (!b) := by
    unfold redPerimeter
    simpa [comp] using congrArg (fun n : ℕ => n / 2) hred
  cases b
  · exact Or.inr ⟨hb',hr'⟩
  · exact Or.inl ⟨hb',hr'⟩

end

lemma runWord_count (s : F14.Side) (runs : List ℕ) :
    (I01.runWord s runs).count true = runs.length ∧
      (I01.runWord s runs).count false = runs.sum := by
  have h : ∀ l : List ℕ,
      (l.map (fun r => true :: List.replicate r false)).flatten.count true = l.length ∧
      (l.map (fun r => true :: List.replicate r false)).flatten.count false = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih => simp [List.count_replicate, ih.1, ih.2]
  unfold I01.runWord
  split_ifs
  · exact h runs
  · simpa using h runs.reverse

end CriticalFK.P491
