import CriticalFK.P799Defs

/-! P799: the interval arithmetic is independent of map surgery. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P799
open I01 S03 S08 S48 P490 P656 P657

theorem Prefix.take {e xs : List ℕ} {n : ℕ} (h : Prefix e xs n) (m : ℕ) :
    Prefix e (xs.take m) (min n m) := by
  have hn := h.1
  refine ⟨by simp only [List.length_take]; omega, ?_⟩
  intro i hi
  have hi' : i < xs.length := by simp only [List.length_take] at hi; omega
  simpa only [List.getElem_take, lt_min_iff, and_iff_left (show i < m by
    simp only [List.length_take] at hi; omega)] using h.2 i hi'

theorem Prefix.append {e xs ys : List ℕ} {n : ℕ} (h : Prefix e xs n)
    (hy : ∀ t ∈ ys, t ∉ e) : Prefix e (xs ++ ys) n := by
  have hn := h.1
  refine ⟨by simp; omega, ?_⟩
  intro i hi
  by_cases hx : i < xs.length
  · simpa only [List.getElem_append_left hx] using h.2 i hx
  · rw [List.getElem_append_right (by omega)]
    have hyi : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have hnot := hy _ (List.getElem_mem hyi)
    simp only [hnot, false_iff]
    omega

theorem interval_perm {e xs : List ℕ} (he : e.Nodup) (hx : xs.Nodup)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ xs.length)
    (hm : ∀ i (h : i < xs.length), xs[i] ∈ e ↔ lo ≤ i ∧ i < hi) :
    (e.filter (· ∈ xs)).Perm ((xs.take hi).drop lo) := by
  apply (List.perm_ext_iff_of_nodup (he.filter _) hx.take.drop).2
  intro t
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, htx⟩
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp htx
    obtain ⟨hloi, hihi⟩ := (hm i hi').1 ht
    apply List.mem_iff_getElem.mpr
    refine ⟨i-lo, ?_, ?_⟩
    · simp only [List.length_drop, List.length_take]
      omega
    · simp only [List.getElem_drop, List.getElem_take]
      congr 1
      omega
  · intro ht
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ht
    have hii : lo+i < xs.length := by
      simp only [List.length_drop, List.length_take] at hi'
      omega
    simp only [List.getElem_drop, List.getElem_take]
    refine ⟨(hm _ hii).2 ?_, List.getElem_mem hii⟩
    simp only [List.length_drop, List.length_take] at hi'
    omega

theorem bridgeList_length (b : SlotFrame) (s : F14.Side) {j : ℕ}
    (hj : j ≤ (b.sideList s).length) : (bridgeList b s j).length = j := by
  cases s <;> simp only [bridgeList, SlotFrame.sideList, List.length_reverse,
    List.length_drop] at * <;> omega

theorem bridge_interval {e : List ℕ} {b : SlotFrame} {s : F14.Side} {j n : ℕ}
    (he : e.Nodup) (hx : (bridgeList b s j).Nodup)
    (hj : j ≤ (b.sideList s).length) (hp : Prefix e (b.sideList s) n) :
    let c := n - ((b.sideList s).length-j)
    c ≤ j ∧ (e.filter (· ∈ bridgeList b s j)).Perm
      (match s with
       | .left => ((bridgeList b s j).take j).drop (j-c)
       | .right => ((bridgeList b s j).take c).drop 0) := by
  intro c
  have hn := hp.1
  have hc : c ≤ j := by dsimp [c]; have := hp.1; omega
  refine ⟨hc, ?_⟩
  have hlen := bridgeList_length b s hj
  cases s with
  | left =>
    apply interval_perm he hx (by omega) (by omega)
    intro i hi
    have hij : i < j := by rwa [hlen] at hi
    have hidx : (b.sideList .left).length - j + (j - 1 - i) <
        (b.sideList .left).length := by omega
    have hh := hp.2 _ hidx
    simp only [bridgeList, List.getElem_reverse, List.getElem_drop, List.length_drop]
    have hcancel : (b.sideList .left).length - ((b.sideList .left).length-j) = j := by omega
    simpa only [hcancel] using hh.trans (show
      (b.sideList .left).length-j+(j-1-i) < n ↔ j-c ≤ i ∧ i < j by dsimp [c]; omega)
  | right =>
    apply interval_perm he hx (by omega) (by omega)
    intro i hi
    have hij : i < j := by rwa [hlen] at hi
    have hidx : (b.sideList .right).length - j + i < (b.sideList .right).length := by
      omega
    have hh := hp.2 _ hidx
    simp only [bridgeList, List.getElem_drop]
    exact hh.trans (by dsimp [c]; omega)

end CriticalFK.P799
