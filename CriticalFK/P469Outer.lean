import CriticalFK.P469Seam
import MoT.S13ME

/-! Critical lengths at points of an outer bank of a cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 MoT.S13M MoT.Anc

theorem bank_apply_lenM (h : HField) (s : Side) {B : Set ℝ}
    (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bank 2 h s B = lenM 2 h ((fun x => s.sign * x) '' B) := by
  rw [P291.bank_apply h s hB hm, P291.lenM_two, Measure.smul_apply, smul_eq_mul]

theorem critical_pos_parts {r : RawChain HField} {m : ℕ}
    (hm : (r m).isSome) (s : Side) (x : ℝ) :
    chainPos 2 r s m x = ∑' j, bank 2 (fieldAt r j) s (part r m x j) := by
  unfold chainPos
  rw [← tsum_ite_eq m (fun _ => bank 2 (fieldAt r m) s (Ioc 0 x)), ← ENNReal.tsum_add]
  apply tsum_congr
  intro j
  by_cases hj : (r j).isSome
  swap
  · have hne : j ≠ m := by rintro rfl; exact hj hm
    simp [hj, hne, part_empty x hj]
  by_cases hne : j = m
  · subst j
    have he : part r m x m = Ioc 0 x := by
      ext y
      simp [part, S13M.upTo, hm]
    simp [he]
  by_cases hlt : lab r j < lab r m
  · have he : part r m x j = Ioi 0 := by
      ext y
      simp [part, S13M.upTo, hj, hlt]
    simp only [hj, hlt, and_self, ite_true, hne, ite_false, add_zero, he]
    rw [P291.len_bank, P291.bank_restrict, Measure.restrict_apply_univ,
      Measure.restrict_apply_self]
  · have he : part r m x j = ∅ := by
      ext y
      simp [part, S13M.upTo, hlt, hne]
    simp [hlt, hne, he]

theorem critical_piece_part {p : Cut} {d : CutData} {s : Side} {G : ℕ → ℝ → ℝ}
    (hR : Rays d s G)
    (ho : ∀ m, (d.out m).isSome → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank 2 (fieldAt d.out m) s B = lenM 2 p.1 (Anc.outerImage (d.piece m).F s B))
    {m : ℕ} (hm : (d.out m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hc : B.OrdConnected) :
    MeasurableSet (G m '' B) ∧
      bank 2 (fieldAt d.out m) s B = bank 2 p.1 s (G m '' B) := by
  have hmeas : MeasurableSet (G m '' B) :=
    (hc.isPreconnected.image _ ((hR.cont m hm).mono hB)).ordConnected.measurableSet
  have hpos : G m '' B ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hR.pos m hm x (hB hx)
  refine ⟨hmeas, ?_⟩
  rw [ho m hm B hB hc.measurableSet, bank_apply_lenM p.1 s hpos hmeas]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    rw [hR.eq m hm x (hB hx)] at he
    exact ⟨_, ⟨x, hx, rfl⟩, S13O.realPt_inj he⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hR.eq m hm x (hB hx)⟩

theorem critical_touch_null {p : Cut} {s : Side}
    (h0 : lenM 2 p.1 p.2.realTrace = 0) :
    bank 2 p.1 s {y | 0 < y ∧ realPt (s.sign * y) ∈ p.2.trace} = 0 := by
  have hm : MeasurableSet {y : ℝ | 0 < y ∧ realPt (s.sign * y) ∈ p.2.trace} :=
    measurableSet_Ioi.inter ((IGBlueprint.Lib.N9_8.isClosed_trace _).preimage
      (S13O.isInducing_realPt.continuous.comp (continuous_const.mul continuous_id))).measurableSet
  rw [bank_apply_lenM p.1 s (fun _ h => h.1) hm]
  exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) h0

theorem critical_outer_pos {p : Cut} {d : CutData} {s : Side}
    (hd : Lists 2 p.raw s d) (hL : P291.Lst p s d)
    (h0 : lenM 2 p.1 p.2.realTrace = 0)
    (ho : ∀ m, (d.out m).isSome → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank 2 (fieldAt d.out m) s B = lenM 2 p.1 (Anc.outerImage (d.piece m).F s B))
    {m : ℕ} {x y : ℝ} (hm : (d.out m).isSome) (hx : 0 < x)
    (he : (d.piece m).F (realPt (s.sign * x)) = realPt (s.sign * y)) :
    chainPos 2 d.out s m x = bank 2 p.1 s (Ioc 0 y) := by
  have hl := S13C0.labelled_single (p.1, fun _ : Fin 1 => p.2)
  have hg : Chords p.raw := by
    intro i l h c hc
    obtain ⟨-, -, -, rfl⟩ := P291.raw_some hc
    exact hL.good
  obtain ⟨G, hR⟩ := hd.rays
  have ex : G m x = y := sign_real_inj ((hR.eq m hm x hx).symm.trans he)
  let A : ℕ → Set ℝ := fun j => G j '' part d.out m x j
  have hA : ∀ j, MeasurableSet (A j) ∧
      bank 2 (fieldAt d.out j) s (part d.out m x j) = bank 2 p.1 s (A j) := by
    intro j
    by_cases hj : (d.out j).isSome
    · exact critical_piece_part hR ho hj (part_pos _ _ _ _) (part_ord _ _ _ _)
    · simp only [A, part_empty x hj, image_empty, measure_empty]
      exact ⟨MeasurableSet.empty, trivial⟩
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro z ⟨a, ha, hea⟩ ⟨b, hb, heb⟩
    have hi : d.idx i = d.idx j := (hL.idx i ha.2.1).trans (hL.idx j hb.2.1).symm
    have hab : G i a = G j b := hea.trans heb.symm
    rcases hd.tri hl hg ha.2.1 hb.2.1 with h | h | h
    · exact hij h
    · exact hd.clash hl hg hR hb.2.1 ha.2.1 hb.1 ha.1 hi.symm hab.ge
        (hd.lab_of_bef ha.2.1 hb.2.1 h)
    · exact hd.clash hl hg hR ha.2.1 hb.2.1 ha.1 hb.1 hi hab.le
        (hd.lab_of_bef hb.2.1 ha.2.1 h)
  rw [critical_pos_parts hm, tsum_congr (fun j => (hA j).2),
    ← measure_iUnion hdis (fun j => (hA j).1)]
  apply le_antisymm
  · apply measure_mono
    intro z hz
    obtain ⟨j, a, ha, rfl⟩ := mem_iUnion.1 hz
    refine ⟨hR.pos j ha.2.1 a ha.1, ?_⟩
    rw [← ex]
    rcases ha.2.2 with hbefore | ⟨hjm, ha_le⟩
    · exact not_lt.1 fun h => hd.clash hl hg hR hm ha.2.1 hx ha.1
        ((hL.idx m hm).trans (hL.idx j ha.2.1).symm) h.le hbefore
    · change j = m at hjm
      subst j
      exact (hR.mono m hm).monotoneOn ha.1 hx ha_le
  · refine (measure_mono (t := (⋃ j, A j) ∪
        {a | 0 < a ∧ realPt (s.sign * a) ∈ p.2.trace}) fun z hz => ?_).trans
      ((measure_union_le _ _).trans (by rw [critical_touch_null h0, add_zero]))
    by_cases hzt : realPt (s.sign * z) ∈ p.2.trace
    · exact .inr ⟨hz.1, hzt⟩
    obtain ⟨j, a, hj, ha, hi, hza⟩ := hd.reach hg hR (P291.raw_zero p) hz.1 hzt
    refine .inl (mem_iUnion.2 ⟨j, a, ⟨ha, hj, ?_⟩, hza⟩)
    have hle : G j a ≤ G m x := by rw [hza, ex]; exact hz.2
    rcases hd.tri hl hg hj hm with hjm | h | h
    · subst j
      exact .inr ⟨rfl, ((hR.mono m hm).le_iff_le ha hx).1 hle⟩
    · exact .inl (hd.lab_of_bef hj hm h)
    · exact (hd.clash hl hg hR hj hm ha hx
        (hi.trans (hL.idx m hm).symm) hle (hd.lab_of_bef hm hj h)).elim

end CriticalFK.P469

#print axioms CriticalFK.P469.critical_outer_pos
