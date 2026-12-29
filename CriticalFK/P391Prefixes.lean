import CriticalFK.P390ManyToOne

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19 F14

lemma nodeAt_append (a b : List ℕ) (t : RecursionTree) :
    nodeAt (a ++ b) t = (nodeAt a t).bind (nodeAt b) := by
  induction a generalizing t with
  | nil => simp [nodeAt]
  | cons i a ih =>
    cases t with
    | node p w ts =>
      simp only [List.cons_append, nodeAt]
      cases ts[i]? <;> simp [ih]

lemma before_take {P : ℝ} {t : RecursionTree} {a : List ℕ}
    (ha : BeforeCrossing P t a) (j : ℕ) : BeforeCrossing P t (a.take j) := by
  constructor
  · intro h
    have hh := nodeAt_append (a.take j) (a.drop j) t
    rw [List.take_append_drop, h] at hh
    exact ha.1 hh
  · intro i hi
    have hi' : i ≤ j ∧ i ≤ a.length := by simpa only [List.length_take, le_min_iff] using hi
    simpa only [List.take_take, min_eq_left hi'.1] using ha.2 i hi'.2

lemma visits_take {P : ℝ} {k : ℕ} (t : RecursionTree) (a : List ℕ) {j : ℕ}
    (hj : j ≤ a.length) : bandVisits P k t (a.take j) =
      P390.cnt (InPerimeterBand P k) (P390.pre j (fun i => nodePerimeter t (a.take i))) := by
  simp only [bandVisits, List.length_take, min_eq_left hj, P390.cnt, P390.pre,
    List.countP_eq_length_filter, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro i hi
  have hij : i ≤ j := by simpa only [List.mem_range, Nat.lt_succ_iff] using hi
  simp only [List.take_take, min_eq_left hij, Function.comp_apply]

lemma first_visit {I : ℕ → Prop} {x : ℕ → ℕ} {n m : ℕ}
    (hm : 0 < m) (hn : m ≤ P390.cnt I (P390.pre n x)) :
    ∃ j ≤ n, I (x j) ∧ P390.cnt I (P390.pre j x) = m := by
  have hex : ∃ j, m ≤ P390.cnt I (P390.pre j x) := ⟨n, hn⟩
  let j := Nat.find hex
  have h1 : m ≤ P390.cnt I (P390.pre j x) := Nat.find_spec hex
  have hmin : ∀ i < j, P390.cnt I (P390.pre i x) < m :=
    fun i hi => not_le.mp (Nat.find_min hex hi)
  refine ⟨j, Nat.find_min' hex hn, ?_⟩
  cases hj : j with
  | zero =>
    have he : P390.cnt I (P390.pre 0 x) = if I (x 0) then 1 else 0 := by
      simp [P390.cnt, P390.pre, List.countP_cons]
    rw [hj, he] at h1
    by_cases hi : I (x 0)
    · rw [ite_eq_left hi] at h1
      exact ⟨hi, by rw [he, ite_eq_left hi]; omega⟩
    · rw [ite_eq_right hi] at h1; omega
  | succ i =>
    have h2 := hmin i (by omega)
    rw [hj, P390.cnt_pre_succ] at h1
    by_cases hi : I (x (i + 1))
    · rw [ite_eq_left hi] at h1
      exact ⟨hi, by rw [P390.cnt_pre_succ, ite_eq_left hi]; omega⟩
    · rw [ite_eq_right hi] at h1; omega

lemma ancestry_has_first {P : ℝ} {k m : ℕ} {t : RecursionTree} {a : List ℕ}
    (ha : BeforeCrossing P t a) (hm : 0 < m) (hv : m ≤ bandVisits P k t a) :
    ∃ b, FirstBandVisit P k m t b := by
  have he := visits_take (P := P) (k := k) t a (j := a.length) le_rfl
  rw [List.take_length] at he
  obtain ⟨j, hj, hi, hc⟩ := first_visit hm (he ▸ hv)
  refine ⟨a.take j, before_take ha j, hi, ?_⟩
  rw [visits_take t a hj]
  exact hc

end CriticalFK.P391
