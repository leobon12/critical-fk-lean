import CriticalFK.P1684Rim
import CriticalFK.P1345Tile

/-! P1684: the slices of a ring which lie in front of a cut are fair, and so are the places read from the two sides of a ring. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
open P865 hiding reqs
open P1345 (Tiled loAt hiAt loAt_eq hiAt_eq outerAt_cut)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Bases of the ring below `t`: how many, and their weight. -/
def outs (r : RingPanel (ST1.representative x.2.1.1.1)) (t : ℕ) : Crd := (t, fun w => ∑ o ∈ Finset.range t, cell r true w o)
def inns (r : RingPanel (ST1.representative x.2.1.1.1)) (t : ℕ) : Crd := (innerBefore r t, fun w => ∑ o ∈ Finset.range t, cell r false w o)

/-- Depth of the cuts. -/
def cutd (c : FiniteChartCode) : ℕ := (reqs c).length + 2

/-- **A cut of a ring** is the sum of the slices in front of it. -/
theorem cut_fair {R : Finset ℕ} {M : ℕ} {a : ℕ → ℝ} {r : RingPanel (ST1.representative x.2.1.1.1)}
    (H : Tiled R (loAt x P m (reqs c)) (hiAt x P m (reqs c)) M a) (hR : ∀ i ∈ R, ∃ q, (reqs c)[i]? = some q ∧ q.isChunk = true)
    (h1 : ∀ i ∈ R, ∀ b w, slots x P m (reqs c) i b w = ∑ o ∈ span x P m (reqs c) i, cell r b w o)
    (h2 : ∀ i ∈ R, innerAt x P m (reqs c) i = (innerBefore r (hiAt x P m (reqs c) i) : ℤ) - innerBefore r (loAt x P m (reqs c) i)) {i0} (h0 : i0 ∈ R) :
    (Fair c x P m (cutd c) (outs r (loAt x P m (reqs c) i0)) ∧ Fair c x P m (cutd c) (outs r (hiAt x P m (reqs c) i0))) ∧
      Fair c x P m (cutd c) (inns r (loAt x P m (reqs c) i0)) ∧ Fair c x P m (cutd c) (inns r (hiAt x P m (reqs c) i0)) := by
  have hs : ∀ i ∈ R, ∀ b w, slots x P m (reqs c) i b w =
      (∑ o ∈ Finset.range (hiAt x P m (reqs c) i), cell r b w o) - ∑ o ∈ Finset.range (loAt x P m (reqs c) i), cell r b w o := by
    intro i hi b w
    obtain ⟨q, hq, -⟩ := hR i hi
    rw [h1 i hi, span_eq hq, ← loAt_eq hq, ← hiAt_eq hq, Finset.sum_Ico_eq_sub _ (H.pos i hi).le]
  have ho : ∀ i ∈ R, outerAt x P m (reqs c) i = (hiAt x P m (reqs c) i : ℤ) - loAt x P m (reqs c) i := fun i hi => outerAt_cut i (H.pos i hi).le
  set S := R.filter fun i => a i < a i0 with hS
  have hSR : ∀ i ∈ S, i ∈ R := fun i hi => (Finset.mem_filter.1 hi).1
  obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m) (s := S) fun i hi => hR i (hSR i hi)
  have L1 : Fair c x P m ((reqs c).length + 1) (outs r (loAt x P m (reqs c) i0)) := by
    refine (fair_good G1).congr ?_ fun w _ => ?_
    · have := H.below h0 (fun t => (t : ℤ))
      simp only [Nat.cast_zero, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (ho i (hSR i hi)).symm)
    · have := H.below h0 (fun t => ∑ o ∈ Finset.range t, cell r true w o)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (hs i (hSR i hi) true w).symm)
  have L2 : Fair c x P m ((reqs c).length + 1) (inns r (loAt x P m (reqs c) i0)) := by
    refine (fair_good G2).congr ?_ fun w _ => ?_
    · have := H.below h0 (fun t => (innerBefore r t : ℤ))
      simp only [before_zero, Nat.cast_zero, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (h2 i (hSR i hi)).symm)
    · have := H.below h0 (fun t => ∑ o ∈ Finset.range t, cell r false w o)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (hs i (hSR i hi) false w).symm)
  obtain ⟨q, hq, hc⟩ := hR i0 h0
  refine ⟨⟨L1.mono (Nat.le_succ _), ?_⟩, L2.mono (Nat.le_succ _), ?_⟩
  · refine (L1.add ((fair_good (good_outer hq hc)).mono (Nat.zero_le _))).congr ?_ fun w _ => ?_
    · change (hiAt x P m (reqs c) i0 : ℤ) = loAt x P m (reqs c) i0 + outerAt x P m (reqs c) i0
      rw [ho i0 h0]; ring
    · change (∑ o ∈ Finset.range (hiAt x P m (reqs c) i0), cell r true w o) = (∑ o ∈ Finset.range (loAt x P m (reqs c) i0), cell r true w o) + slots x P m (reqs c) i0 true w
      rw [hs i0 h0]; ring
  · refine (L2.add ((fair_good (good_inner hq hc)).mono (by omega))).congr ?_ fun w _ => ?_
    · change (innerBefore r (hiAt x P m (reqs c) i0) : ℤ) = innerBefore r (loAt x P m (reqs c) i0) + innerAt x P m (reqs c) i0
      rw [h2 i0 h0]; ring
    · change (∑ o ∈ Finset.range (hiAt x P m (reqs c) i0), cell r false w o) = (∑ o ∈ Finset.range (loAt x P m (reqs c) i0), cell r false w o) + slots x P m (reqs c) i0 false w
      rw [hs i0 h0]; ring

section words
variable {r : RingPanel (ST1.representative x.2.1.1.1)} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ}

/-- Labels `f` below `T`. -/
def pre (f : ℕ → ℕ) (T : ℕ) : Crd := (T, fun w => ∑ r ∈ Finset.range T, w (f r))

theorem pre_split {u n : ℕ} (w : Weight) : (pre f (u + n)).2 w = (pre f u).2 w + total ((List.range' u n).map f) w := by
  change ∑ r ∈ Finset.range (u + n), w (f r) = ∑ r ∈ Finset.range u, w (f r) + _
  rw [Finset.sum_range_add, total_apply, List.map_map]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range'_concat, List.map_append, List.sum_append]; simp

theorem outs_pre (H : P1646.Ring r rev k l f g) {t : ℕ} (ht : t ≤ k) (w : Weight) :
    (outs r t).2 w = if rev then (pre f k).2 w - (pre f (k - t)).2 w else (pre f t).2 w := by
  change ∑ o ∈ Finset.range t, cell r true w o = _
  rw [Finset.range_eq_Ico, ← interface_total, H.outer (Nat.zero_le _) ht]
  cases rev with
  | false => exact total_range f t w
  | true =>
    have := pre_split (f := f) (u := k - t) (n := t) w
    rw [Nat.sub_add_cancel ht] at this
    simp only [ite_true, Nat.sub_zero]
    rw [this]; ring

theorem inns_pre (H : P1646.Ring r rev k l f g) (hk : 0 < k) {t : ℕ} (ht : t ≤ k) (w : Weight) :
    innerBefore r t ≤ l ∧ (inns r t).2 w = if rev then (pre g l).2 w - (pre g (l - innerBefore r t)).2 w else (pre g (innerBefore r t)).2 w := by
  have hle : innerBefore r t ≤ l := by
    rw [← H.before_all hk, P1646.before_eq, P1646.before_eq]
    refine (List.monotone_filter_right _ fun i hi => ?_).length_le
    simp only [decide_eq_true_eq] at hi ⊢
    exact ⟨by omega, hi.2⟩
  refine ⟨hle, ?_⟩
  change ∑ o ∈ Finset.range t, cell r false w o = _
  rw [Finset.range_eq_Ico, ← interface_total, H.inner, before_zero]
  cases rev with
  | false => exact total_range g _ w
  | true =>
    have := pre_split (f := g) (u := l - innerBefore r t) (n := innerBefore r t) w
    rw [Nat.sub_add_cancel hle] at this
    simp only [ite_true, Nat.sub_zero, Nat.sub_sub_self hle]
    rw [this]; ring

/-- Begin of the outer labels of a slice. -/
theorem outs_front (H : P1646.Ring r rev k l f g) {lo hi N : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) (F1 : Fair c x P m N (outs r lo)) (F2 : Fair c x P m N (outs r hi))
    (F : Fair c x P m N (pre f k)) : Fair c x P m (N + 2) (pre f (if rev then k - hi else lo)) := by
  cases rev with
  | false => exact (F1.mono (by omega)).congr rfl fun w _ => by rw [outs_pre H (h1.trans h2)]; rfl
  | true =>
    refine (F.sub F2).congr ?_ fun w _ => ?_
    · change ((k - hi : ℕ) : ℤ) = k - hi; omega
    · change _ = (pre f k).2 w - (outs r hi).2 w
      rw [outs_pre H h2]; simp

theorem inns_front (H : P1646.Ring r rev k l f g) (hk : 0 < k) {lo hi N : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) (F1 : Fair c x P m N (inns r lo)) (F2 : Fair c x P m N (inns r hi))
    (F : Fair c x P m N (pre g l)) : Fair c x P m (N + 2) (pre g (if rev then l - innerBefore r hi else innerBefore r lo)) := by
  cases rev with
  | false => exact (F1.mono (by omega)).congr rfl fun w _ => by rw [(inns_pre H hk (h1.trans h2) w).2]; rfl
  | true =>
    refine (F.sub F2).congr ?_ fun w _ => ?_
    · have := (inns_pre H hk h2 0).1
      change ((l - innerBefore r hi : ℕ) : ℤ) = l - innerBefore r hi; omega
    · change _ = (pre g l).2 w - (inns r hi).2 w
      rw [(inns_pre H hk h2 w).2]; simp
end words
end CriticalFK.P1684
