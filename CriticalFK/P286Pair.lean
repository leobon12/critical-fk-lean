import CriticalFK.P286Bead
import CriticalFK.S41StatementsFirst

/-! P286, 30: units; the seam of one bead. Deterministic. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S13V MoT.S12E1
open CriticalFK.S41 (NearBelow lenM len bank chainPos SeamMatched)
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {i : ℕ} {s : Side}

theorem bank_eq (h : NearBelow γ) (g : HField) (s : Side) : bank γ g s = cu γ • bankLen γ g s := by
  unfold S41.bank bankLen
  rw [lenM_eq h, Measure.map_smul, Measure.restrict_smul]
  exact (measurable_const_mul _).aemeasurable

theorem chainPos_eq (h : NearBelow γ) (q : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) : chainPos γ q s m x = cu γ * bankPos γ q s m x := by
  unfold S41.chainPos bankPos
  rw [mul_add, ← ENNReal.tsum_mul_left, bank_eq h, Measure.smul_apply, smul_eq_mul]
  congr 1
  refine tsum_congr fun j => ?_
  split_ifs
  · exact len_eq h _ _
  · rw [mul_zero]

variable (hn : NearBelow γ) (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d) (hi : (r i).isSome)
include hg hall h hi

theorem pos_one {d' : Side → CutData} (h' : IsCut γ (one r i) d') (s : Side) {m : ℕ} (hm : ((d' s).out m).isSome) {x : ℝ} (hx : 0 < x) :
    bankPos γ (d' s).out s.opp m x = beadTime γ (d .left) .left i (Iic (((d' s).piece m).u s.opp x)) ∧
      ((d' s).piece m).u s.opp x ∈ Ioo (0 : ℝ) 1 := by
  have hL := listed (chords_one hg hi) (h' s)
  have h0 := idx_one hL hm
  have hq := (hL.piece m hm).2
  obtain ⟨a0, -, a1⟩ := times hq s.opp
  refine ⟨?_, Ioo_subset_Ioo a0 a1 (u_mem hq hx)⟩
  have hst : start γ (one r i) (d' s) s 0 = 0 :=
    ENNReal.tsum_eq_zero.2 fun j => ite_eq_right fun hj => by rw [one_some.1 hj.1] at hj; exact lt_irrefl _ hj.2
  rw [bankPos_eq hL hm hx, h0, hst, zero_add, time_one hg hall h hi h' s]

theorem time_inj {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    t = t' ↔ beadTime γ (d .left) .left i (Iic t) = beadTime γ (d .left) .left i (Iic t') := by
  have hS := seamed' hg hall h
  have key : ∀ {t t' : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → t < t' →
      beadTime γ (d .left) .left i (Iic t) < beadTime γ (d .left) .left i (Iic t') := fun {t t'} ht ht' hlt => by
    refine (ENNReal.lt_add_right (time_fin hS hi .left ht.2).ne (mass_pos hS hi ht.1.le hlt ht'.2.le).ne').trans_le ?_
    have hd : Disjoint (Iic t) (Ioo t t') := disjoint_left.2 fun x hx hx' => (show x ≤ t from hx).not_gt hx'.1
    rw [← measure_union hd measurableSet_Ioo]
    exact measure_mono (union_subset (Iic_subset_Iic.2 hlt.le) fun x hx => hx.2.le)
  refine ⟨fun e => e ▸ rfl, fun e => ?_⟩
  rcases lt_trichotomy t t' with hlt | he | hlt
  · exact absurd e (key ht ht' hlt).ne
  · exact he
  · exact absurd e (key ht' ht hlt).ne'

include hn in
/-- **The two banks of the curve of one bead.** -/
theorem seam_one {d' : Side → CutData} (h' : IsCut γ (one r i) d') : SeamMatched γ (d' .left) .right (d' .right) .left := by
  have hS := seamed' hg hall h
  obtain ⟨c0, c1⟩ := cu_pos hn
  have fin : ∀ (s : Side) m x, ((d' s).out m).isSome → 0 < x → chainPos γ (d' s).out s.opp m x < ⊤ := fun s m x hm hx => by
    obtain ⟨e, ht⟩ := pos_one hg hall h hi h' s hm hx
    rw [chainPos_eq hn, e]
    exact ENNReal.mul_lt_top c1.lt_top (time_fin hS hi .left ht.2)
  refine ⟨fin .left, fin .right, fun m m' x y hm hm' hx hy => ?_⟩
  obtain ⟨e, ht⟩ := pos_one hg hall h hi h' .left hm hx
  obtain ⟨e', ht'⟩ := pos_one hg hall h hi h' .right hm' hy
  have i0 := idx_one (listed (chords_one hg hi) (h' .left)) hm
  have i1 := idx_one (listed (chords_one hg hi) (h' .right)) hm'
  rw [chainPos_eq hn, chainPos_eq hn, ENNReal.mul_right_inj c0.ne' c1]
  refine Iff.trans ?_ ((time_inj hg hall h hi ht ht').trans (by rw [← e, ← e']; rfl))
  exact ⟨fun a => a.2, fun a => ⟨i0.trans i1.symm, a⟩⟩

end CriticalFK.P286
