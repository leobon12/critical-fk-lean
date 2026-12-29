import CriticalFK.P291Piece
import MoT.S13VC

/-! P291, part 7: the length on one curve, as a measure on the times of the curve, seen from the side `s`. Port of `MoT.S13VB` to the
units of S04 for one bead. If the two sides give the same finite measure, the lengths on the two sides of every arc agree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V

variable {p : Cut} {e : CutData} {s : Side}

theorem raw_some {p : Cut} {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (H : p.raw i = some (l, h, c)) :
    i = 0 ∧ l = 0 ∧ h = p.1 ∧ c = fun _ => p.2 := by
  unfold Cut.raw RawChain.single at H
  split_ifs at H with hi
  simp only [Option.some.injEq, Prod.mk.injEq] at H
  exact ⟨hi, H.1.symm, H.2.1.symm, H.2.2.symm⟩

theorem raw_zero (p : Cut) : p.raw 0 = some (0, p.1, fun _ => p.2) := by simp [Cut.raw, RawChain.single]

theorem raw_crv (p : Cut) {i : ℕ} (hi : (p.raw i).isSome) : i = 0 ∧ crv p.raw i = p.2 := by
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨h1, -, -, h2⟩ := raw_some e
  exact ⟨h1, by rw [← congrFun h2 0, ← congrFun (crv_eq e) 0]⟩

/-- What is used of a list of the pieces of one curve on the side `s`. -/
structure Lst (p : Cut) (s : Side) (e : CutData) : Prop where
  good : Good p.2
  null : volume p.2.realTrace = 0
  list : Listed p.raw s e
  idx : ∀ m, (e.out m).isSome → e.idx m = 0
  piece : ∀ m, (e.out m).isSome → PieceOn p.2 s (e.piece m)
  fld : ∀ m, (e.out m).isSome → fieldAt e.out m = chg 2 hWin (localCoord (e.piece m).F) p.1
  ord : ∀ m m', (e.out m).isSome → (e.out m').isSome → (lab e.out m < lab e.out m' ↔ (e.piece m).a s.opp < (e.piece m').a s.opp)

theorem lst (hc : Good p.2) (h0 : volume p.2.realTrace = 0) (h : e.Of 2 half (walls (sideOf s)) p.raw) : Lst p s e := by
  have hL : Listed p.raw s e := listed (fun i hi => by rw [(raw_crv p hi).2]; exact ⟨hc, h0⟩) h
  have hi : ∀ m, (e.out m).isSome → e.idx m = 0 := fun m hm => (raw_crv p (hL.piece m hm).1).1
  refine ⟨hc, h0, hL, hi, fun m hm => ?_, fun m hm => ?_, fun m m' hm hm' => ?_⟩
  · have := (hL.piece m hm).2
    rwa [(raw_crv p (hL.piece m hm).1).2] at this
  · obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', h1, -, h2⟩ := h.1 m l g hg
    rw [fieldAt_eq hg, h2, (raw_some h1).2.2.1]
  · rw [hL.ord m m' hm hm', hi m hm, hi m' hm']
    simp

/-! ## The measure -/

/-- The length of the trunk side of the piece `m`, on the times of the curve. -/
def tb (e : CutData) (s : Side) (m : ℕ) : Measure ℝ := (bank 2 (fieldAt e.out m) s.opp).map ((e.piece m).u s.opp)

/-- The length on the curve, from the pieces on the side `s`. -/
def tm (e : CutData) (s : Side) : Measure ℝ := Measure.sum fun m => if (e.out m).isSome then tb e s m else 0

theorem bank_restrict (h : HField) (t : Side) : bank 2 h t = (bank 2 h t).restrict (Ioi 0) := by
  unfold S41.bank; rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]

theorem bank_pos (h : HField) (t : Side) : ∀ᵐ x ∂bank 2 h t, x ∈ Ioi (0 : ℝ) := by
  rw [bank_restrict]; exact ae_restrict_mem measurableSet_Ioi

variable {m : ℕ} (hL : Lst p s e)
include hL

theorem Lst.aem (hm : (e.out m).isSome) : AEMeasurable ((e.piece m).u s.opp) (bank 2 (fieldAt e.out m) s.opp) := by
  rw [bank_restrict]; exact (runs_in (hL.piece m hm)).2.2.2.1.aemeasurable measurableSet_Ioi

theorem Lst.mem (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    (e.piece m).u s.opp x ∈ Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) :=
  (runs_in (hL.piece m hm)).2.2.2.2.2.1 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)

theorem Lst.tb_apply (hm : (e.out m).isSome) {A : Set ℝ} (hA : MeasurableSet A) :
    tb e s m A = bank 2 (fieldAt e.out m) s.opp {x | 0 < x ∧ (e.piece m).u s.opp x ∈ A} := by
  unfold tb
  rw [Measure.map_apply_of_aemeasurable (hL.aem hm) hA]
  refine measure_congr ?_
  filter_upwards [bank_pos (fieldAt e.out m) s.opp] with x hx
  exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem Lst.tb_univ (hm : (e.out m).isSome) : tb e s m univ = len 2 s.opp (fieldAt e.out m) := by
  unfold tb
  rw [Measure.map_apply_of_aemeasurable (hL.aem hm) MeasurableSet.univ, preimage_univ, len_bank]

theorem Lst.tb_compl (hm : (e.out m).isSome) {A : Set ℝ} (hA : MeasurableSet A)
    (h : Disjoint A (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp))) : tb e s m A = 0 := by
  rw [hL.tb_apply hm hA]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro x ⟨hx, hx'⟩
  exact disjoint_left.1 h hx' (hL.mem hm hx)

theorem Lst.tb_all (hm : (e.out m).isSome) {A : Set ℝ} (hA : MeasurableSet A)
    (h : Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) ⊆ A) : tb e s m A = len 2 s.opp (fieldAt e.out m) := by
  rw [← hL.tb_univ hm, ← measure_add_measure_compl hA (μ := tb e s m),
    hL.tb_compl hm hA.compl (disjoint_left.2 fun x h1 h2 => h1 (h h2)), add_zero]

theorem Lst.tb_Iic (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    tb e s m (Iic ((e.piece m).u s.opp x)) = bank 2 (fieldAt e.out m) s.opp (Ioc 0 x) := by
  rw [hL.tb_apply hm measurableSet_Iic]
  congr 1; ext y
  exact and_congr_right fun hy => (runs_in (hL.piece m hm)).2.2.2.2.1.le_iff_le hy hx

omit hL in
theorem tm_apply {A : Set ℝ} (hA : MeasurableSet A) : tm e s A = ∑' m, if (e.out m).isSome then tb e s m A else 0 := by
  unfold tm
  rw [Measure.sum_apply _ hA]
  exact tsum_congr fun m => by split_ifs <;> rfl

theorem Lst.tm_univ : tm e s univ = chainLen 2 s.opp e.out := by
  rw [tm_apply MeasurableSet.univ]
  unfold chainLen
  refine tsum_congr fun m => ?_
  by_cases hm : (e.out m).isSome
  · rw [ite_eq_left hm, hL.tb_univ hm]
    obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
    rw [fieldAt_eq hl, hl]; rfl
  · rw [ite_eq_right hm, Option.not_isSome_iff_eq_none.1 hm]; rfl

theorem Lst.tm_out : tm e s (Ioo 0 1)ᶜ = 0 := by
  rw [tm_apply measurableSet_Ioo.compl]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  split_ifs with hm
  · refine hL.tb_compl hm measurableSet_Ioo.compl (disjoint_left.2 fun t ht ht' => ht ?_)
    obtain ⟨h0, -, h1⟩ := times (hL.piece m hm) s.opp
    exact ⟨h0.trans_lt ht'.1, ht'.2.trans_le h1⟩
  · rfl

/-- **The position on the trunk** is the mass of the times before. -/
theorem Lst.pos_eq (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) : chainPos 2 e.out s.opp m x = tm e s (Iic ((e.piece m).u s.opp x)) := by
  unfold chainPos
  rw [tm_apply measurableSet_Iic, ← hL.tb_Iic hm hx, ← tsum_ite_eq m (fun _ => tb e s m (Iic ((e.piece m).u s.opp x))), ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  have hp := hL.piece m hm
  have hu := hL.mem hm hx
  by_cases hj : (e.out j).isSome
  swap
  · have h1 : j ≠ m := by rintro rfl; exact hj hm
    rw [ite_eq_right (fun h => hj h.1), ite_eq_right h1, ite_eq_right hj, add_zero]
  rw [ite_eq_left hj]
  have hq := hL.piece j hj
  rcases eq_or_ne j m with rfl | hne
  · simp
  rw [ite_eq_right hne, add_zero]
  rcases lt_trichotomy ((e.piece j).a s.opp) ((e.piece m).a s.opp) with h | h | h
  · rw [ite_eq_left ⟨hj, (hL.ord j m hj hm).2 h⟩]
    exact (hL.tb_all hj measurableSet_Iic fun v hv => ((hv.2.trans_le (before hL.good hq hp h)).trans hu.1).le).symm
  · exfalso
    obtain ⟨v, hv⟩ := nonempty_Ioo.2 (lt_min (times hp s.opp).2.1 (h ▸ (times hq s.opp).2.1))
    exact hne (hL.list.inj j m hj hm ((hL.idx j hj).trans (hL.idx m hm).symm)
      (overlap hL.good hq hp ⟨h ▸ hv.1, hv.2.trans_le (min_le_right _ _)⟩ ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩))
  · rw [ite_eq_right fun h' => ((hL.ord j m hj hm).1 h'.2).not_gt h]
    exact (hL.tb_compl hj measurableSet_Iic
      (disjoint_left.2 fun v hv hv' => ((show v ≤ _ from hv).trans (hu.2.le.trans (before hL.good hp hq h))).not_gt hv'.1)).symm

/-- The mass is positive on every interval of times. -/
theorem Lst.tm_pos (hN : ∀ m, (e.out m).isSome → ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ Ioi 0 → 0 < bank 2 (fieldAt e.out m) s.opp O)
    {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) : 0 < tm e s (Ioo t u) := by
  obtain ⟨v, hv, hv'⟩ := off_dense hL.good hL.null s ht htu hu
  have h0 : (p.raw 0).isSome := by rw [raw_zero]; rfl
  obtain ⟨m, x, hm, -, hx, e1⟩ := hL.list.at h0 (t := v) (by rw [(raw_crv p h0).2]; exact hv')
  have hc := (runs_in (hL.piece m hm)).2.2.2.1
  have hO := hc.isOpen_inter_preimage isOpen_Ioi (isOpen_Ioo (a := t) (b := u))
  have h1 := hN m hm _ hO ⟨x, hx, by rw [mem_preimage, e1]; exact hv⟩ inter_subset_left
  have h2 : tb e s m (Ioo t u) ≤ tm e s (Ioo t u) := by
    rw [tm_apply measurableSet_Ioo]
    refine le_of_eq_of_le (ite_eq_left hm).symm (ENNReal.le_tsum (f := fun m => if (e.out m).isSome then tb e s m (Ioo t u) else 0) m)
  refine lt_of_lt_of_le ?_ h2
  rw [hL.tb_apply hm measurableSet_Ioo]
  exact h1

omit hL in
/-- **From equal measures to the matching of the two sides.** -/
theorem seam_of {d : Side → CutData} (hl : ∀ s, Lst p s (d s)) (heq : tm (d .left) .left = tm (d .right) .right)
    (hfin : tm (d .left) .left univ < ⊤)
    (hN : ∀ m, ((d .left).out m).isSome → ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ Ioi 0 → 0 < bank 2 (fieldAt (d .left).out m) .right O) :
    SeamMatched 2 (d .left) .right (d .right) .left := by
  have p1 : ∀ m x, ((d .left).out m).isSome → 0 < x → chainPos 2 (d .left).out .right m x = tm (d .left) .left (Iic (((d .left).piece m).u .right x)) :=
    fun m x hm hx => (hl .left).pos_eq hm hx
  have p2 : ∀ m x, ((d .right).out m).isSome → 0 < x → chainPos 2 (d .right).out .left m x = tm (d .left) .left (Iic (((d .right).piece m).u .left x)) :=
    fun m x hm hx => by rw [heq]; exact (hl .right).pos_eq hm hx
  have key : ∀ {t u : ℝ}, t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 → t < u → tm (d .left) .left (Iic t) ≠ tm (d .left) .left (Iic u) := fun {t u} ht hu h he => by
    have h1 := (hl .left).tm_pos hN ht.1.le h hu.2.le
    have h2 : tm (d .left) .left (Iic t) + tm (d .left) .left (Ioo t u) ≤ tm (d .left) .left (Iic u) := by
      have hd : Disjoint (Iic t) (Ioo t u) := disjoint_left.2 fun x hx hx' => (show x ≤ t from hx).not_gt hx'.1
      refine (measure_union hd measurableSet_Ioo).symm.le.trans ?_
      exact measure_mono (union_subset (Iic_subset_Iic.2 h.le) fun x hx => hx.2.le)
    rw [← he] at h2
    have h3 : tm (d .left) .left (Iic t) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt hfin).ne
    exact h1.ne' (le_antisymm (ENNReal.le_of_add_le_add_left h3 (by simpa using h2)) bot_le)
  have u1 : ∀ m x, ((d .left).out m).isSome → 0 < x → ((d .left).piece m).u .right x ∈ Ioo (0 : ℝ) 1 := fun m x hm hx =>
    runs_time ((hl .left).piece m hm) hx
  have u2 : ∀ m x, ((d .right).out m).isSome → 0 < x → ((d .right).piece m).u .left x ∈ Ioo (0 : ℝ) 1 := fun m x hm hx =>
    runs_time ((hl .right).piece m hm) hx
  refine ⟨fun m x hm hx => ?_, fun m x hm hx => ?_, fun m m' x y hm hm' hx hy => ?_⟩
  · rw [p1 m x hm hx]; exact (measure_mono (subset_univ _)).trans_lt hfin
  · rw [p2 m x hm hx]; exact (measure_mono (subset_univ _)).trans_lt hfin
  · rw [p1 m x hm hx, p2 m' y hm' hy]
    refine ⟨fun h => by rw [h.2], fun h => ⟨((hl .left).idx m hm).trans ((hl .right).idx m' hm').symm, ?_⟩⟩
    rcases lt_trichotomy (((d .left).piece m).u .right x) (((d .right).piece m').u .left y) with h1 | h1 | h1
    · exact absurd h (key (u1 m x hm hx) (u2 m' y hm' hy) h1)
    · exact h1
    · exact absurd h.symm (key (u2 m' y hm' hy) (u1 m x hm hx) h1)

end CriticalFK.P291
