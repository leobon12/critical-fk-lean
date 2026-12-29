import CriticalFK.P1684Ring
import CriticalFK.P1684List

/-! P1684: a label of a slice, read by its port, is near its place on the rim which the ring shows. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {u n a v N : ℕ}

theorem range_get {f : ℕ → ℕ} (h : ((List.range' u n).map f)[a]? = some v) : a < n ∧ v = f (u + a) ∧
    ((List.range' u n).map f).take a = (List.range' u a).map f := by
  have hl := (List.getElem?_eq_some_iff.1 h).1
  simp only [List.length_map, List.length_range'] at hl
  refine ⟨hl, ?_, ?_⟩
  · rw [List.getElem?_map, List.getElem?_range' hl] at h
    simpa using h.symm
  · rw [← List.map_take]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
    rw [← List.range'_append_1, List.take_left' (by simp)]

/-- **Inner side:** a list read backwards from its root. -/
theorem back_place {D : List ℕ} {g : ℕ → ℕ} (hg : ∀ r, g r = D[(D.length - r) % D.length]?.getD 0) (hun : u + n ≤ D.length)
    (ha : ((List.range' u n).map g)[a]? = some v) (h0 : ∀ w ∈ P1630.even c x P m, w (g 0) = 0) (F : Fair c x P m N (full D))
    (F1 : Fair c x P m N (pre g u)) : ∃ r, D[r]? = some v ∧ Near c x P m (N + 2) (crn D r) (ori 1 ((List.range' u n).map g) a v) := by
  obtain ⟨hl, hv, ht⟩ := range_get ha
  have hp : 0 < D.length := by omega
  rcases Nat.eq_zero_or_pos (u + a) with h | h
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ a = 0 := by omega
    refine ⟨0, ?_, near_of (by simp [ori]) fun w hw => ?_⟩
    · rw [hv, hg]; simp [hp]
    · have := h0 w hw
      simp only [Nat.add_zero] at hv
      simp [ori, crn, hv, this, total_nil]
  · have hlt : D.length - (u + a) < D.length := by omega
    refine ⟨D.length - (u + a), ?_, ?_⟩
    · rw [hv, hg, Nat.mod_eq_of_lt hlt, List.getElem?_eq_getElem hlt]; rfl
    refine (F.sub F1).congr ?_ fun w hw => ?_
    · change ((D.length - (u + a) : ℕ) : ℤ) - -(a : ℤ) = D.length - u; omega
    change total (D.take (D.length - (u + a))) w - -(total (((List.range' u n).map g).take a) w + w v) = total D w - (pre g u).2 w
    have e1 := pre_split (f := g) (u := u) (n := a) w
    have e2 : (pre g (u + a + 1)).2 w = (pre g (u + a)).2 w + w (g (u + a)) := Finset.sum_range_succ _ _
    have e3 : (pre g (u + a + 1)).2 w = total (D.reverse.take (u + a)) w + w (g 0) := by
      change ∑ r ∈ Finset.range (u + a + 1), w (g r) = _
      rw [Finset.sum_range_succ', total_take _ w _ (by simp; omega)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr := Finset.mem_range.1 hr
      rw [hg, Nat.mod_eq_of_lt (by omega), List.getElem?_reverse (by omega)]
      congr 3; omega
    rw [take_reverse_total (by omega), h0 w hw] at e3
    rw [ht, hv]
    linarith

/-- **Outer side:** the new slots of the survivor; `ρ` is the root of the ring. -/
theorem front_place {B : List ℕ} {f : ℕ → ℕ} {ρ : ℕ} (hf : ∀ r, f r = if r = 0 then ρ else B[r - 1]?.getD 0) (hρ : ρ ∉ B) (hun : u + n ≤ B.length + 1)
    (ha : ((List.range' u n).map f)[a]? = some v) (hvB : v ∈ B) (h0 : ∀ w ∈ P1630.even c x P m, w ρ = 0)
    (F1 : Fair c x P m N (pre f u)) : ∃ r, r + 1 = u + a ∧ B[r]? = some v ∧ Near c x P m (N + 2) (crn B r) (ori 0 ((List.range' u n).map f) a v) := by
  obtain ⟨hl, hv, ht⟩ := range_get ha
  have h : u + a ≠ 0 := by
    intro h
    rw [h, hf, if_pos rfl] at hv
    exact hρ (hv ▸ hvB)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hlt : r < B.length := by omega
  refine ⟨r, hr.symm, ?_, ?_⟩
  · rw [hv, hf, if_neg h, hr, Nat.succ_sub_one, List.getElem?_eq_getElem hlt]; rfl
  refine (F1.sub fair_one).congr ?_ fun w hw => ?_
  · change (r : ℤ) - a = u - 1; omega
  change total (B.take r) w - total (((List.range' u n).map f).take a) w = (pre f u).2 w - 0
  have e1 := pre_split (f := f) (u := u) (n := a) w
  have e3 : (pre f (r + 1)).2 w = total (B.take r) w + w ρ := by
    change ∑ r ∈ Finset.range (r + 1), w (f r) = _
    rw [Finset.sum_range_succ', total_take _ w _ hlt.le]
    congr 1
    · exact Finset.sum_congr rfl fun r hr => by rw [hf, if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]
    · rw [hf, if_pos rfl]
  rw [h0 w hw] at e3
  rw [hr, e3] at e1
  rw [ht]
  linarith

end CriticalFK.P1684
