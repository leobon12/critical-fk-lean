import CriticalFK.P468SeamMeasure
import MoT.S13VF

/-! The seam measure is independent of the charts used for its pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P468
open S41 P291 MoT.S13V

theorem goodCut_lists {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) : ∀ s, Lst p s (d s) :=
  fun s => lst ⟨hg.1, hg.2.1⟩ ((hg.2.2.2 d hd).2.null 0 0 p.1 _ (raw_zero p)) (hd s)

theorem Lst.tm_piece {p : Cut} {s : Side} {e : CutData} (hl : Lst p s e)
    {m : ℕ} (hm : (e.out m).isSome) :
    (tm e s).restrict (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp)) = tb e s m := by
  ext A hA
  rw [Measure.restrict_apply hA, tm_apply (hA.inter measurableSet_Ioo)]
  rw [tsum_eq_single m]
  · rw [ite_eq_left hm]
    refine measure_congr ?_
    have hs : ∀ᵐ t ∂tb e s m,
        t ∈ Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) :=
      hl.tb_compl hm measurableSet_Ioo.compl (disjoint_left.2 fun _ hx hy => hx hy)
    filter_upwards [hs] with t ht
    simp only [mem_inter_iff, ht, and_true]
  · intro j hj
    split_ifs with ho
    · apply hl.tb_compl ho (hA.inter measurableSet_Ioo)
      refine disjoint_left.2 fun t ht ht' => hj ?_
      exact hl.list.inj j m ho hm ((hl.idx j ho).trans (hl.idx m hm).symm)
        (overlap hl.good (hl.piece j ho) (hl.piece m hm) ht' ht.2)
    · rfl

theorem seam_redo_eq {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {α : ℕ → ℝ} (hα : ∀ m, 0 < α m) :
    tm (redo 2 (d s) α) s = tm (d s) s := by
  let d' : Side → CutData := fun t => if t = s then redo 2 (d s) α else d t
  have hd' : S41.IsCut 2 p.raw d' := by
    intro t
    by_cases ht : t = s
    · subst t
      simpa [d'] using (show (redo 2 (d s) α).Of 2 half (walls (sideOf s)) p.raw from redo_of (hd s) hα)
    · simpa [d', ht] using hd t
  have h1 := seam_measure_eq (goodCut_lists hg hd) (hg.2.2.2 d hd).2.seam
  have h2 := seam_measure_eq (goodCut_lists hg hd') (hg.2.2.2 d' hd').2.seam
  cases s
  · simpa [d'] using h2.trans h1.symm
  · simpa [d'] using h2.symm.trans h1

theorem piece_time_redo_eq {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {α : ℕ → ℝ} (hα : ∀ m, 0 < α m)
    {m : ℕ} (hm : ((d s).out m).isSome) : tb (redo 2 (d s) α) s m = tb (d s) s m := by
  have hl := goodCut_lists hg hd s
  have hr : Lst p s (redo 2 (d s) α) :=
    lst hl.good hl.null (redo_of (hd s) hα)
  rw [← Lst.tm_piece hl hm, ← Lst.tm_piece hr (by simpa only [redo_isSome] using hm)]
  rw [seam_redo_eq hg hd s hα]
  rfl

theorem Lst.tb_image {p : Cut} {s : Side} {e : CutData} (hl : Lst p s e)
    {m : ℕ} (hm : (e.out m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    tb e s m ((e.piece m).u s.opp '' B) = bank 2 (fieldAt e.out m) s.opp B := by
  have hu := runs_in (hl.piece m hm)
  rw [hl.tb_apply hm (hBm.image_of_continuousOn_injOn
    (hu.2.2.2.1.mono hB) (hu.2.2.2.2.1.injOn.mono hB))]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, y, hy, he⟩
    have := hu.2.2.2.2.1.injOn (hB hy) hx he
    exact this ▸ hy
  · intro hx
    exact ⟨hB hx, mem_image_of_mem _ hx⟩

theorem goodCut_inner_dil {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome)
    {a : ℝ} (ha : 0 < a) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out m)) s.opp B =
      bank 2 (fieldAt (d s).out m) s.opp ((fun x => a * x) '' B) := by
  have hl := goodCut_lists hg hd s
  have hr : Lst p s (redo 2 (d s) (fun _ => a)) :=
    lst hl.good hl.null (redo_of (hd s) (fun _ => ha))
  have hm' : ((redo 2 (d s) (fun _ => a)).out m).isSome := by rwa [redo_isSome]
  rw [← redo_field (d s) (fun _ => a) hm, ← Lst.tb_image hr hm' hB hBm,
    piece_time_redo_eq hg hd s (fun _ => ha) hm]
  change tb (d s) s m ((fun x => ((d s).piece m).u s.opp (a * x)) '' B) = _
  rw [show (fun x => ((d s).piece m).u s.opp (a * x)) '' B =
      ((d s).piece m).u s.opp '' ((fun x => a * x) '' B) from image_comp _ _ _]
  exact Lst.tb_image hl hm (by rintro _ ⟨x, hx, rfl⟩; exact mul_pos ha (hB hx))
    ((Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding.measurableSet_image.2 hBm)

end CriticalFK.P468

#print axioms CriticalFK.P468.goodCut_inner_dil
