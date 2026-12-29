import CriticalFK.P291Match
import CriticalFK.P432Lists
import CriticalFK.P438Side
import CriticalFK.S41DefsLaws

/-! P432, part 7 (lengths): one surface with one curve whose pieces have the same length on both sides of every arc: outer lengths up to a point,
trunk lengths up to a time, and how they split at a bead of the list. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open CriticalFK.S41 (afterBead beforeBead consBead chainPos chainLen bank len lenM SeamMatched)
open CriticalFK.P291 (tm tb cr Nice lenM_two bank_apply len_bank bank_atom bank_full sgn_ne sgn raw_some raw_crv raw_zero)
open MoT.S13V (before)
open MoT.S13P1 (outer_measurable outer_disjoint outer_ray_sub outer_eq)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {s : Side}

/-! ## Lengths of the parts of a chain -/

theorem elim_len (r : RawChain HField) (s : Side) (m : ℕ) :
    ((r m).elim 0 fun p => len 2 s p.2) = if (r m).isSome then len 2 s (fieldAt r m) else 0 := by
  cases h : r m with
  | none => simp
  | some p => simp [fieldAt, h]

/-- The length before the bead `m`. -/
def pre (r : RawChain HField) (s : Side) (m : ℕ) : ℝ≥0∞ := ∑' j, if (r j).isSome ∧ lab r j < lab r m then len 2 s (fieldAt r j) else 0

theorem before_len (r : RawChain HField) (s : Side) (m : ℕ) : chainLen 2 s (beforeBead r m) = pre r s m := by
  unfold S41.chainLen pre
  refine tsum_congr fun j => ?_
  rw [elim_len]
  by_cases h : lab r j < lab r m
  · have e : beforeBead r m j = r j := ite_eq_left h
    have e' : fieldAt (beforeBead r m) j = fieldAt r j := by unfold fieldAt; rw [e]
    rw [e, e']; simp [h]
  · have e : beforeBead r m j = none := ite_eq_right h
    rw [e]; simp [h]

theorem after_len (r : RawChain HField) (s : Side) (m : ℕ) :
    chainLen 2 s (afterBead r m) = ∑' j, if (r j).isSome ∧ lab r m < lab r j then len 2 s (fieldAt r j) else 0 := by
  unfold S41.chainLen
  refine tsum_congr fun j => ?_
  rw [elim_len]
  by_cases h : lab r m < lab r j
  · have e : afterBead r m j = r j := ite_eq_left h
    have e' : fieldAt (afterBead r m) j = fieldAt r j := by unfold fieldAt; rw [e]
    rw [e, e']; simp [h]
  · have e : afterBead r m j = none := ite_eq_right h
    rw [e]; simp [h]

/-- The labels are different. -/
def Diff (r : RawChain HField) : Prop := ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j

theorem split_len {r : RawChain HField} (hr : Diff r) (s : Side) {m : ℕ} (hm : (r m).isSome) :
    chainLen 2 s r = pre r s m + len 2 s (fieldAt r m) + chainLen 2 s (afterBead r m) := by
  rw [after_len, ← tsum_ite_eq m (fun _ => len 2 s (fieldAt r m))]
  unfold pre S41.chainLen
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  rw [elim_len]
  by_cases hj : (r j).isSome
  swap
  · have h1 : j ≠ m := by rintro rfl; exact hj hm
    simp [hj, h1]
  rcases lt_trichotomy (lab r j) (lab r m) with h | h | h
  · have h1 : j ≠ m := by rintro rfl; exact lt_irrefl _ h
    simp [hj, h, h1, h.not_gt]
  · obtain rfl := hr j m hj hm h
    simp [hj]
  · have h1 : j ≠ m := by rintro rfl; exact lt_irrefl _ h
    simp [hj, h, h1, h.not_gt]

/-! ## One surface with one curve -/

/-- What is used of the surface `h` with the curve `c`. -/
structure Fit (G : Set HField) (h : HField) (c : Curve) : Prop where
  good : Good c
  null : volume c.realTrace = 0
  inG : h ∈ G
  con : cr h c.realTrace = 0
  list : ∃ d, S41.IsCut 2 (S41.Cut.raw (h, c)) d
  even : ∀ d, S41.IsCut 2 (S41.Cut.raw (h, c)) d → ∀ s m q, (d s).out m = some q → q.2 ∈ G
  seam : ∀ d, S41.IsCut 2 (S41.Cut.raw (h, c)) d → SeamMatched 2 (d .left) .right (d .right) .left

namespace Fit
variable {G : Set HField} {h : HField} {c : Curve} (H : Fit G h c) (hG : P291.Inv G) (hf : ∀ h ∈ G, ∀ s, len 2 s h < ⊤)
  {d : Side → CutData} (hd : S41.IsCut 2 (S41.Cut.raw (h, c)) d)
include H hd

theorem lst (s : Side) : P291.Lst (h, c) s (d s) := P291.lst H.good H.null (hd s)

theorem mine (s : Side) : Lst h c s (d s) := lst_of H.good (hd s)

theorem fieldG {s : Side} {m : ℕ} (hm : ((d s).out m).isSome) : fieldAt (d s).out m ∈ G := by
  obtain ⟨l, e⟩ := MoT.S13V.some_eq hm
  exact H.even d hd s m _ e

theorem diff (s : Side) : Diff (d s).out := fun i j hi hj h => by
  have L := H.lst hd s
  have h1 := (L.ord i j hi hj).not.1 (by rw [h]; exact lt_irrefl _)
  have h2 := (L.ord j i hj hi).not.1 (by rw [h]; exact lt_irrefl _)
  have h3 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  have k1 := times (L.piece i hi) s.opp
  have k2 := times (L.piece j hj) s.opp
  obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min k1.2.1 (h3 ▸ k2.2.1))
  exact L.list.inj i j hi hj ((L.idx i hi).trans (L.idx j hj).symm) (overlap L.good (L.piece i hi) (L.piece j hj) s.opp ⟨hv1, hv2.trans_le (min_le_left _ _)⟩
    ⟨h3 ▸ hv1, hv2.trans_le (min_le_right _ _)⟩)

include hG

/-- The outer length of a part of a bank is the length of the surface there. -/
theorem outer {s : Side} {m : ℕ} (hm : ((d s).out m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hB' : MeasurableSet B) :
    bank 2 (fieldAt (d s).out m) s B = lenM 2 h (outerImage ((d s).piece m).F s B) := by
  have L := H.lst hd s
  have h1 := (hG.nice _ (H.fieldG hd hm)).cg
  rw [L.fld m hm] at h1 ⊢
  exact P291.outer_rule (L.piece m hm) (hG.nice _ H.inG).cg h1 hB hB'

/-- **The outer lengths add up** to the length of the surface up to a point. -/
theorem outer_upto {s : Side} {m : ℕ} (hm : ((d s).out m).isSome) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : ((d s).piece m).F (realPt (s.sign * x)) = realPt (s.sign * y)) :
    pre (d s).out s m + bank 2 (fieldAt (d s).out m) s (Ioc 0 x) = bank 2 h s (Ioc 0 y) := by
  have L := H.lst hd s
  obtain ⟨Y, mY, hY⟩ := S13C0.ray_run s
  have hp := L.piece m hm
  have ou : ∀ {j : ℕ} (hj : ((d s).out j).isSome) {x : ℝ}, 0 < x → ((d s).piece j).u s x ∈ Ioo (((d s).piece j).a s) (((d s).piece j).b s) ∧
      ((d s).piece j).u s x ∈ Ioo (0 : ℝ) 1 ∧ ((d s).piece j).F (realPt (s.sign * x)) = realPt (s.sign * Y (((d s).piece j).u s x)) := by
    intro j hj x hx
    have hq := L.piece j hj
    obtain ⟨-, a0, -, b1, -, -, im, hr⟩ := S13G.out hq
    have k : ((d s).piece j).u s x ∈ Ioo (((d s).piece j).a s) (((d s).piece j).b s) := im ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)
    have k' : ((d s).piece j).u s x ∈ Ioo (0 : ℝ) 1 := ⟨a0.trans_lt k.1, k.2.trans_le b1⟩
    exact ⟨k, k', by rw [hr x hx, (hY _ k').2]⟩
  have sgi : ∀ {a b : ℝ}, realPt (s.sign * a) = realPt (s.sign * b) → a = b := fun h => mul_left_cancel₀ (sgn_ne s) (real_inj h)
  obtain ⟨k1, k2, k3⟩ := ou hm hx
  have ey : Y (((d s).piece m).u s x) = y := sgi (k3.symm.trans e)
  let A : ℕ → Set ℝ := fun j => if ((d s).out j).isSome ∧ lab (d s).out j < lab (d s).out m then outerImage ((d s).piece j).F s (Ioi 0) else
    if j = m then outerImage ((d s).piece m).F s (Ioc 0 x) else ∅
  have hsm : outerImage ((d s).piece m).F s (Ioc 0 x) = outerImage ((d s).piece m).F s (Ioi 0) ∩ (fun v => s.sign * v) ⁻¹' Iic y := by
    ext v; constructor
    · rintro ⟨x', hx', e'⟩
      refine ⟨⟨x', hx'.1, e'⟩, ?_⟩
      obtain ⟨-, j2, j3⟩ := ou hm hx'.1
      have : v = s.sign * Y (((d s).piece m).u s x') := (real_inj (j3.symm.trans e')).symm
      show s.sign * v ≤ y
      rw [this, sgn, ← ey]
      exact mY.monotoneOn j2 k2 ((S13G.out hp).2.2.2.2.2.1.monotoneOn hx'.1 hx hx'.2)
    · rintro ⟨⟨x', hx', e'⟩, hv⟩
      refine ⟨x', ⟨hx', not_lt.1 fun hlt => ?_⟩, e'⟩
      obtain ⟨-, j2, j3⟩ := ou hm hx'
      have : v = s.sign * Y (((d s).piece m).u s x') := (real_inj (j3.symm.trans e')).symm
      have hv : s.sign * v ≤ y := hv
      rw [this, sgn, ← ey] at hv
      exact absurd (mY k2 j2 ((S13G.out hp).2.2.2.2.2.1 hx hx' hlt)) hv.not_gt
  have hA : ∀ j, MeasurableSet (A j) := fun j => by
    dsimp only [A]
    split_ifs with h1 h2
    · exact outer_measurable (L.piece j h1.1)
    · rw [hsm]
      exact (outer_measurable hp).inter ((measurable_const_mul s.sign) measurableSet_Iic)
    · exact MeasurableSet.empty
  have hsub : ∀ j, A j ⊆ if ((d s).out j).isSome then outerImage ((d s).piece j).F s (Ioi 0) else ∅ := fun j => by
    dsimp only [A]
    by_cases h1 : ((d s).out j).isSome ∧ lab (d s).out j < lab (d s).out m
    · rw [ite_eq_left h1, ite_eq_left h1.1]
    · rw [ite_eq_right h1]
      by_cases h3 : j = m
      · subst h3; rw [ite_eq_left rfl, ite_eq_left hm, hsm]; exact inter_subset_left
      · rw [ite_eq_right h3]; exact empty_subset _
  have hD : Pairwise (Function.onFun Disjoint A) := fun j j' hne => by
    show Disjoint (A j) (A j')
    by_cases hj : ((d s).out j).isSome
    swap
    · have := hsub j; rw [ite_eq_right hj] at this; rw [subset_empty_iff.1 this]; exact empty_disjoint _
    by_cases hj' : ((d s).out j').isSome
    swap
    · have := hsub j'; rw [ite_eq_right hj'] at this; rw [subset_empty_iff.1 this]; exact disjoint_empty _
    have h1 := hsub j; have h2 := hsub j'
    rw [ite_eq_left hj] at h1; rw [ite_eq_left hj'] at h2
    exact (outer_disjoint L.good (L.piece j hj) (L.piece j' hj') fun hU =>
      hne (L.list.inj j j' hj hj' ((L.idx j hj).trans (L.idx j' hj').symm) hU)).mono h1 h2
  have h1 : pre (d s).out s m + bank 2 (fieldAt (d s).out m) s (Ioc 0 x) = lenM 2 h (⋃ j, A j) := by
    rw [measure_iUnion hD hA, ← tsum_ite_eq m (fun _ => bank 2 (fieldAt (d s).out m) s (Ioc 0 x))]
    unfold pre
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun j => ?_
    by_cases hj : ((d s).out j).isSome ∧ lab (d s).out j < lab (d s).out m
    · have hne : j ≠ m := by rintro rfl; exact lt_irrefl _ hj.2
      have eA : A j = outerImage ((d s).piece j).F s (Ioi 0) := ite_eq_left hj
      rw [ite_eq_left hj, ite_eq_right hne, add_zero, eA, ← H.outer hG hd hj.1 subset_rfl measurableSet_Ioi, len_bank, P291.bank_restrict,
        Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioi, inter_self]
    · rw [ite_eq_right hj, zero_add]
      by_cases hjm : j = m
      · have eA : A j = outerImage ((d s).piece m).F s (Ioc 0 x) := (ite_eq_right hj).trans (ite_eq_left hjm)
        rw [ite_eq_left hjm, eA, ← H.outer hG hd hm Ioc_subset_Ioi_self measurableSet_Ioc]
      · have eA : A j = ∅ := (ite_eq_right hj).trans (ite_eq_right hjm)
        rw [ite_eq_right hjm, eA, measure_empty]
  have h2 : bank 2 h s (Ioc 0 y) = lenM 2 h ((fun v => s.sign * v) '' Ioc 0 y) := by
    rw [bank_apply _ _ Ioc_subset_Ioi_self measurableSet_Ioc, lenM_two, Measure.smul_apply, smul_eq_mul]
  have tv : ∀ {j : ℕ} (hj : ((d s).out j).isSome) {x' v : ℝ}, 0 < x' → ((d s).piece j).F (realPt (s.sign * x')) = realPt v →
      0 < s.sign * v ∧ s.sign * v = Y (((d s).piece j).u s x') := by
    intro j hj x' v hx' e'
    obtain ⟨-, j2, j3⟩ := ou hj hx'
    have : v = s.sign * Y (((d s).piece j).u s x') := (real_inj (j3.symm.trans e')).symm
    rw [this, sgn]; exact ⟨(hY _ j2).1, rfl⟩
  rw [h1, h2]
  refine le_antisymm (measure_mono (iUnion_subset fun j v hv => ?_)) ?_
  · have key : ∀ v, 0 < s.sign * v → s.sign * v ≤ y → v ∈ (fun v => s.sign * v) '' Ioc 0 y := fun v h h' => ⟨s.sign * v, ⟨h, h'⟩, sgn s v⟩
    have hv : v ∈ ite _ _ _ := hv
    split_ifs at hv with i1 i2
    · obtain ⟨x', hx', e'⟩ := hv
      obtain ⟨i3, i4⟩ := tv i1.1 hx' e'
      refine key v i3 ?_
      rw [i4, ← ey]
      have i5 := before L.good (L.piece j i1.1) hp ((L.ord j m i1.1 hm).1 i1.2)
      have i6 : ((d s).piece j).b s ≤ ((d s).piece m).a s := by
        by_contra hlt
        have i7 : ((d s).piece j).a s < ((d s).piece m).a s := (order L.good (L.piece j i1.1) hp s.opp s).1 ((L.ord j m i1.1 hm).1 i1.2)
        obtain ⟨r, hr⟩ := exists_between (lt_min (not_le.1 hlt) (times hp s).2.1)
        have hU := overlap L.good (L.piece j i1.1) hp s ⟨i7.trans hr.1, hr.2.trans_le (min_le_left _ _)⟩ ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
        have := L.list.inj j m i1.1 hm ((L.idx j i1.1).trans (L.idx m hm).symm) hU
        subst this; exact lt_irrefl _ i1.2
      exact mY.monotoneOn (ou i1.1 hx').2.1 k2 ((ou i1.1 hx').1.2.le.trans (i6.trans k1.1.le))
    · rw [hsm] at hv
      obtain ⟨⟨x', hx', e'⟩, hv⟩ := hv
      exact key v (tv hm hx' e').1 hv
    · exact absurd hv (notMem_empty v)
  · have hcov : (fun v => s.sign * v) '' Ioc 0 y ⊆ (⋃ j, A j) ∪ c.realTrace := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases hn : s.sign * w ∈ c.realTrace
      · exact Or.inr hn
      have hray : s.sign * w ∈ s.ray := by show 0 < s.sign * (s.sign * w); rw [sgn]; exact hw.1
      obtain ⟨q, hq, hvq⟩ := P291.cover_outer L.good hray hn
      have hz : ((S41.Cut.raw (h, c)) 0).isSome := by rw [raw_zero]; rfl
      obtain ⟨j, hj, -, hU⟩ := L.list.all 0 hz q (by rw [(raw_crv (h, c) hz).2]; exact hq)
      have e1 := MoT.S13P1.outer_same L.good (L.piece j hj) hq hU
      rw [← e1] at hvq
      refine Or.inl (mem_iUnion.2 ⟨j, ?_⟩)
      show s.sign * w ∈ ite _ _ _
      obtain ⟨x', hx', e'⟩ := hvq
      have i4 := (tv hj hx' e').2
      rw [sgn] at i4
      split_ifs with i1 i2
      · exact ⟨x', hx', e'⟩
      · subst i2; rw [hsm]; exact ⟨⟨x', hx', e'⟩, by show s.sign * (s.sign * w) ≤ y; rw [sgn]; exact hw.2⟩
      · exfalso
        have i5 : ((d s).piece m).a s.opp < ((d s).piece j).a s.opp := by
          refine lt_of_le_of_ne (not_lt.1 fun h' => i1 ⟨hj, (L.ord j m hj hm).2 h'⟩) fun h' => i2 ?_
          exact H.diff hd s j m hj hm (le_antisymm (not_lt.1 fun h'' => ((L.ord m j hm hj).1 h'').ne h') (not_lt.1 fun h'' => ((L.ord j m hj hm).1 h'').ne' h'))
        have i7 : ((d s).piece m).a s < ((d s).piece j).a s := (order L.good hp (L.piece j hj) s.opp s).1 i5
        have i8 : ((d s).piece j).u s x' ≤ ((d s).piece m).u s x := by
          by_contra h'
          have := mY k2 (ou hj hx').2.1 (not_le.1 h')
          rw [ey, ← i4] at this; exact absurd hw.2 this.not_ge
        refine i2 (L.list.inj j m hj hm ((L.idx j hj).trans (L.idx m hm).symm) (overlap L.good (L.piece j hj) hp s (ou hj hx').1
          ⟨i7.trans (ou hj hx').1.1, i8.trans_lt k1.2⟩))
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [lenM_two h, Measure.smul_apply, Measure.smul_apply, H.con, smul_zero, add_zero]

/-- The total outer length. -/
theorem outer_all (s : Side) : chainLen 2 s (d s).out = len 2 s h := by
  have h0 : lenM 2 h c.realTrace = 0 := by rw [lenM_two, Measure.smul_apply, H.con, smul_zero]
  exact P291.outer_total (p := (h, c)) (e := d s) (H.lst hd s) h0 fun m hm => H.outer hG hd hm subset_rfl measurableSet_Ioi

/-! ## Lengths on the curve -/

/-- **The two length measures on the times of the curve agree.** -/
theorem tm_eq : tm (d .left) .left = tm (d .right) .right := by
  have hS : P438.Seamed 2 (S41.Cut.raw (h, c)) d := by
    refine ⟨fun s => (H.lst hd s).list, H.seam d hd, fun s m hm => ?_⟩
    have N := hG.nice _ (H.fieldG hd hm)
    exact ⟨fun x => bank_atom N _ x, fun B hB hO hBn => bank_full N _ hO hBn hB⟩
  have hz : ((S41.Cut.raw (h, c)) 0).isSome := by rw [raw_zero]; rfl
  have e : ∀ s, P438.beadTime 2 (d s) s 0 = tm (d s) s := fun s => by
    unfold P438.beadTime P291.tm
    congr 1; funext m
    by_cases hm : ((d s).out m).isSome
    · rw [ite_eq_left ⟨hm, (H.lst hd s).idx m hm⟩, ite_eq_left hm]; rfl
    · rw [ite_eq_right fun h => hm h.1, ite_eq_right hm]
  have := P438.time_eq hS hz
  rwa [e, e] at this

/-- **The length on the curve at the end of a right piece.** `x` on the trunk bank of the left piece `m` and the end of the right piece `n` are the same
point of the curve: `t + (left lengths after n) = (right lengths from m on)`. -/
theorem split_time (hf : ∀ h ∈ G, ∀ s, len 2 s h < ⊤) {m n : ℕ} (hm : ((d .left).out m).isSome) (hn : ((d .right).out n).isSome) {x : ℝ} (hx : 0 < x)
    (e : ((d .left).piece m).u .right x = ((d .right).piece n).b .left) (hfin : chainLen 2 .right (d .left).out < ⊤) :
    bank 2 (fieldAt (d .left).out m) .right (Ioc 0 x) + chainLen 2 .left (afterBead (d .right).out n) =
      len 2 .right (fieldAt (d .left).out m) + chainLen 2 .right (afterBead (d .left).out m) := by
  have L := H.lst hd .left
  have R := H.lst hd .right
  have h1 : pre (d .left).out .right m + bank 2 (fieldAt (d .left).out m) .right (Ioc 0 x) = tm (d .left) .left (Iic (((d .left).piece m).u .right x)) :=
    L.pos_eq (m := m) hm hx
  have h2 : tm (d .right) .right (Iic (((d .right).piece n).b .left)) = pre (d .right).out .left n + len 2 .left (fieldAt (d .right).out n) := by
    rw [P291.tm_apply measurableSet_Iic, ← tsum_ite_eq n (fun _ => len 2 .left (fieldAt (d .right).out n))]
    unfold pre
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun j => ?_
    have hp := R.piece n hn
    by_cases hj : ((d .right).out j).isSome
    swap
    · have h1 : j ≠ n := by rintro rfl; exact hj hn
      rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1), ite_eq_right h1, add_zero]
    rw [ite_eq_left hj]
    have hq := R.piece j hj
    rcases eq_or_ne j n with rfl | hne
    · rw [ite_eq_right fun h => lt_irrefl _ h.2, ite_eq_left rfl, zero_add]
      exact R.tb_all hj measurableSet_Iic fun v hv => hv.2.le
    rw [ite_eq_right hne, add_zero]
    rcases lt_trichotomy (((d .right).piece j).a .left) (((d .right).piece n).a .left) with h | h | h
    · rw [ite_eq_left ⟨hj, (R.ord j n hj hn).2 h⟩]
      exact R.tb_all hj measurableSet_Iic fun v hv => (hv.2.trans_le (before (s := .right) R.good hq hp h)).le.trans (times hp .left).2.1.le
    · exact absurd (H.diff hd .right j n hj hn (le_antisymm (not_lt.1 fun h'' => ((R.ord n j hn hj).1 h'').ne' h)
        (not_lt.1 fun h'' => ((R.ord j n hj hn).1 h'').ne h))) hne
    · rw [ite_eq_right fun h' => ((R.ord j n hj hn).1 h'.2).not_gt h]
      exact R.tb_compl hj measurableSet_Iic
        (disjoint_left.2 fun v hv hv' => ((show v ≤ _ from hv).trans (before (s := .right) R.good hp hq h)).not_gt hv'.1)
  have e0 := H.tm_eq hG hd
  have h3 : chainLen 2 .right (d .left).out = chainLen 2 .left (d .right).out := by
    have a1 := L.tm_univ; have a2 := R.tm_univ
    rw [e0, a2] at a1; exact a1.symm
  have s1 := split_len (H.diff hd .left) .right hm
  have s2 := split_len (H.diff hd .right) .left hn
  rw [e, e0, h2] at h1
  have fin : pre (d .left).out .right m ≠ ⊤ := ((le_self_add.trans (le_self_add.trans s1.ge)).trans_lt hfin).ne
  refine (ENNReal.add_right_inj fin).1 ?_
  rw [← add_assoc, h1, ← s2, ← h3, s1, add_assoc]

end Fit
end CriticalFK.P432
