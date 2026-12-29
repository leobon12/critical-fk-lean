import CriticalFK.P390Lines
import CriticalFK.P390Visit

/-! P390: U10.6-manytoone, from the general many-to-one formula. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19 F14

/-- Being in the band after a path which never crossed. -/
def Occ (P : ℝ) (k : ℕ) (l : List ℕ) : Prop := InPerimeterBand P k (l.getLastD 0)

def Nth (P : ℝ) (k m : ℕ) (l : List ℕ) : Prop :=
  InPerimeterBand P k (l.getLastD 0) ∧ cnt (InPerimeterBand P k) l = m

theorem before_iff (P : ℝ) (t : RecursionTree) (a : List ℕ) :
    BeforeCrossing P t a ↔ nodeAt a t ≠ none ∧ ∀ q ∈ perims t a, (q : ℝ) ≤ P := by
  simp [BeforeCrossing, perims]

theorem last_perims (t : RecursionTree) (a : List ℕ) :
    (perims t a).getLastD 0 = nodePerimeter t a := by rw [perims_split]; simp

theorem bandVisits_eq (P : ℝ) (k : ℕ) (t : RecursionTree) (a : List ℕ) :
    bandVisits P k t a = cnt (InPerimeterBand P k) (perims t a) := by
  rw [bandVisits, cnt, perims, List.countP_map, List.countP_eq_length_filter]
  rfl

/-- Tree line of a path property on the band = its spine probability. -/
theorem line_eq_spine (h1 : CriticalFK.S19.U10_5_kernel) (h2 : CriticalFK.S19.U10_5_volume)
    {p : ℕ} (hp : 0 < p) {P : ℝ} (hP : (p : ℝ) ≤ P) (k : ℕ) (A : List ℕ → Prop)
    (hA : ∀ l, A l → InPerimeterBand P k (l.getLastD 0))
    (B : RecursionTree → List ℕ → Prop)
    (hB : ∀ t a, B t a ↔ BeforeCrossing P t a ∧ A (perims t a)) :
    (∫⁻ t, weightedLine meanVolume t (B t) / meanVolume p ∂ treeLaw p) =
      ∫⁻ x, ∑' n, (if A (pre n x) then 1 else 0) ∂ spineLaw (upperTransition K P) p := by
  obtain ⟨-, hsub, -, htree, -, -⟩ := h1
  obtain ⟨-, hV, -⟩ := h2
  have hst := upper_stochastic (fun p => (hsub p).2) P
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hV p hp).1.ne'),
    mean_line (hone_of htree) hV p hp B (fun l => (∀ q ∈ l, (q : ℝ) ≤ P) ∧ A l)
      (fun t a => by rw [hB, before_iff, and_assoc]),
    mul_right_comm, ENNReal.mul_inv_cancel (hV p hp).1.ne' (hV p hp).2.ne, one_mul,
    lintegral_tsum fun n => (measurable_pre n fun l => if A l then 1 else 0).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_spine hst p n fun l => if A l then 1 else 0,
    pathSum_gate (fun q => (q : ℝ) ≤ P) (upper_zero K P) (upper_pos K P) K_zero n _ ?_ p hp.ne' hP]
  · congr 1
    funext l
    by_cases h : ∀ q ∈ l, (q : ℝ) ≤ P
    · rw [ite_eq_left h]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
  · intro l
    refine ite_eq_right fun h => band_zero P k ?_
    simpa using hA _ h

/-- The `m`-th visit happens once, exactly if there are at least `m` visits. -/
theorem sum_nth (I : ℕ → Prop) (x : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    (∑' n, if I (x n) ∧ cnt I (pre n x) = m then (1 : ℝ≥0∞) else 0) =
      if (m : ℝ≥0∞) ≤ (∑' j, if I (x j) then 1 else 0) then 1 else 0 := by
  have hstep := fun n => cnt_pre_succ I n x
  by_cases h : (m : ℝ≥0∞) ≤ (∑' j, if I (x j) then 1 else 0)
  · rw [ite_eq_left h]
    have hex := (visits_iff I x hm).1 h
    set n := Nat.find hex with hn
    have h1 : m ≤ cnt I (pre n x) := Nat.find_spec hex
    have hmin : ∀ j < n, cnt I (pre j x) < m := fun j hj => not_le.1 (Nat.find_min hex hj)
    have hgood : I (x n) ∧ cnt I (pre n x) = m := by
      rcases hc : n with _ | j
      · rw [hc] at h1
        have h3 : cnt I (pre 0 x) = if I (x 0) then 1 else 0 := by
          simp [cnt, pre, List.countP_cons]
        by_cases hi : I (x 0)
        · rw [h3, ite_eq_left hi] at h1 ⊢; exact ⟨hi, by omega⟩
        · rw [h3, ite_eq_right hi] at h1; omega
      · have h2 := hmin j (by omega)
        rw [hc, hstep] at h1
        by_cases hi : I (x (j + 1))
        · rw [ite_eq_left hi] at h1; exact ⟨hi, by rw [hstep, ite_eq_left hi]; omega⟩
        · rw [ite_eq_right hi] at h1; omega
    rw [tsum_eq_single n, ite_eq_left hgood]
    intro n' hn'
    refine ite_eq_right fun h' => ?_
    rcases Nat.lt_or_gt_of_ne hn' with hlt | hgt
    · exact absurd h'.2 (hmin n' hlt).ne
    · obtain ⟨j, rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
      have h3 := cnt_pre_mono I x (show n ≤ j by omega)
      have h4 := hstep j
      rw [ite_eq_left h'.1] at h4
      have := hgood.2; have := h'.2
      omega
  · rw [ite_eq_right h, ENNReal.tsum_eq_zero]
    intro n
    exact ite_eq_right fun h' => h ((visits_iff I x hm).2 ⟨n, h'.2.ge⟩)

theorem U10_6_manytoone_of (h1 : CriticalFK.S19.U10_5_kernel)
    (h2 : CriticalFK.S19.U10_5_volume) : CriticalFK.S19.U10_6_manytoone := by
  intro p hp P hP k
  constructor
  · have := line_eq_spine h1 h2 hp hP k (Occ P k) (fun l h => h)
      (fun t a => BeforeCrossing P t a ∧ InPerimeterBand P k (nodePerimeter t a))
      (fun t a => by rw [Occ, last_perims])
    simp only [Occ, pre_last] at this
    exact this
  · intro m hm
    have := line_eq_spine h1 h2 hp hP k (Nth P k m) (fun l h => h.1)
      (fun t a => FirstBandVisit P k m t a)
      (fun t a => by rw [Nth, last_perims, ← bandVisits_eq]; rfl)
    rw [this]
    simp only [Nth, pre_last, sum_nth (InPerimeterBand P k) _ hm]
    have hmeas : MeasurableSet {x : ℕ → ℕ | (m : ℝ≥0∞) ≤ spineVisits P k x} := by
      refine measurableSet_le measurable_const (Measurable.tsum fun j => ?_)
      exact (measurable_of_countable fun q : ℕ =>
        if InPerimeterBand P k q then (1 : ℝ≥0∞) else 0).comp (measurable_pi_apply j)
    rw [← lintegral_indicator_one hmeas]
    refine lintegral_congr fun x => ?_
    by_cases hx : (m : ℝ≥0∞) ≤ spineVisits P k x
    · rw [indicator_of_mem (show x ∈ {x | (m : ℝ≥0∞) ≤ spineVisits P k x} from hx)]
      exact ite_eq_left hx
    · rw [indicator_of_notMem (show x ∉ {x | (m : ℝ≥0∞) ≤ spineVisits P k x} from hx)]
      exact ite_eq_right hx

end CriticalFK.P390
