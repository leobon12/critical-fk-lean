import CriticalFK.P70FlagHausdorff
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open Set Topology
namespace CriticalFK.P70

/-- Equal coordinates in a closed fundamental interval coincide except at its endpoints. -/
theorem circle_closed_interval {p : ℝ} (hp : 0 < p) {x y : ℝ}
    (hx : x ∈ Icc 0 p) (hy : y ∈ Icc 0 p)
    (h : (x : AddCircle p) = y) : x = y ∨ (x = 0 ∧ y = p) ∨ (x = p ∧ y = 0) := by
  letI : Fact (0 < p) := ⟨hp⟩
  by_cases hxp : x = p
  · subst x
    by_cases hyp : y = p
    · exact Or.inl hyp.symm
    · right; right
      refine ⟨rfl, ?_⟩
      rw [AddCircle.coe_period, ← AddCircle.coe_zero] at h
      exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
        (by simpa using (show (0 : ℝ) ∈ Ico 0 p from ⟨le_rfl, hp⟩))
        (by simpa using (show y ∈ Ico 0 p from ⟨hy.1, lt_of_le_of_ne hy.2 hyp⟩))).mp h).symm
  · by_cases hyp : y = p
    · subst y
      right; left
      refine ⟨?_, rfl⟩
      rw [AddCircle.coe_period, ← AddCircle.coe_zero] at h
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
        (by simpa using (show x ∈ Ico 0 p from ⟨hx.1, lt_of_le_of_ne hx.2 hxp⟩))
        (by simpa using (show (0 : ℝ) ∈ Ico 0 p from ⟨le_rfl, hp⟩))).mp h
    · left
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
        (by simpa using (show x ∈ Ico 0 p from ⟨hx.1, lt_of_le_of_ne hx.2 hxp⟩))
        (by simpa using (show y ∈ Ico 0 p from ⟨hy.1, lt_of_le_of_ne hy.2 hyp⟩))).mp h

def finiteSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def circleCoordinate {m : ℕ} (i : Fin m) (s : unitInterval) : AddCircle (m : ℝ) :=
  ↑((i.val : ℝ) + s.val)

theorem circleCoordinate_end {m : ℕ} (i : Fin m) :
    circleCoordinate i 1 = circleCoordinate (finiteSucc i) 0 := by
  change (((i.val : ℝ) + 1 : ℝ) : AddCircle (m : ℝ)) =
    (((((i.val + 1) % m : ℕ) : ℝ) + 0 : ℝ) : AddCircle (m : ℝ))
  rw [add_zero]
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one]
  · have he : i.val + 1 = m := by omega
    rw [he, Nat.mod_self, Nat.cast_zero]
    have hr : (i.val : ℝ) + 1 = m := by exact_mod_cast he
    rw [hr]
    exact (AddCircle.coe_period (p := (m : ℝ))).trans (AddCircle.coe_zero (p := (m : ℝ))).symm

theorem circleCoordinate_fibers {m : ℕ} (hm : 0 < m) (i j : Fin m) (s r : unitInterval)
    (h : circleCoordinate i s = circleCoordinate j r) :
    (i = j ∧ s = r) ∨ (s = 1 ∧ r = 0 ∧ j = finiteSucc i) ∨
      (s = 0 ∧ r = 1 ∧ i = finiteSucc j) := by
  have hs0 := s.property.1
  have hs1 := s.property.2
  have hr0 := r.property.1
  have hr1 := r.property.2
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hc := circle_closed_interval (p := (m : ℝ)) (by exact_mod_cast hm)
    (x := (i.val : ℝ) + s.val) (y := (j.val : ℝ) + r.val)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  rcases hc with he | ⟨he, hf⟩ | ⟨he, hf⟩
  · rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have hs : s.val = 1 := by linarith
      have hr : r.val = 0 := by linarith
      have hjv : j.val = i.val + 1 := by exact_mod_cast (show (j.val : ℝ) = i.val + 1 by linarith)
      right; left
      refine ⟨Subtype.ext hs, Subtype.ext hr, Fin.ext ?_⟩
      simp only [finiteSucc]
      rw [← hjv, Nat.mod_eq_of_lt j.isLt]
    · left
      refine ⟨Fin.ext hij, Subtype.ext ?_⟩
      rw [hij] at he
      linarith
    · have hij' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hij
      have hs : s.val = 0 := by linarith
      have hr : r.val = 1 := by linarith
      have hiv : i.val = j.val + 1 := by exact_mod_cast (show (i.val : ℝ) = j.val + 1 by linarith)
      right; right
      refine ⟨Subtype.ext hs, Subtype.ext hr, Fin.ext ?_⟩
      simp only [finiteSucc]
      rw [← hiv, Nat.mod_eq_of_lt i.isLt]
  · have hiv : i.val = 0 := by exact_mod_cast (show (i.val : ℝ) = 0 by linarith)
    have hjv : j.val + 1 = m := by exact_mod_cast (show (j.val : ℝ) + 1 = m by linarith)
    right; right
    refine ⟨Subtype.ext (by change s.val = 0; linarith), Subtype.ext (by change r.val = 1; linarith), Fin.ext ?_⟩
    simp only [finiteSucc, hiv, hjv, Nat.mod_self]
  · have hjv : j.val = 0 := by exact_mod_cast (show (j.val : ℝ) = 0 by linarith)
    have hiv : i.val + 1 = m := by exact_mod_cast (show (i.val : ℝ) + 1 = m by linarith)
    right; left
    refine ⟨Subtype.ext (by change s.val = 1; linarith), Subtype.ext (by change r.val = 0; linarith), Fin.ext ?_⟩
    simp only [finiteSucc, hjv, hiv, Nat.mod_self]

theorem circleCoordinate_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun x : Fin m × unitInterval => circleCoordinate x.1 x.2) := by
  letI : Fact (0 < (m : ℝ)) := ⟨by exact_mod_cast hm⟩
  intro z
  obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ico z
  have hf : ⌊x⌋₊ < m := (Nat.floor_lt hx.1).mpr hx.2
  refine ⟨(⟨⌊x⌋₊, hf⟩, ⟨x - ⌊x⌋₊, ?_⟩), ?_⟩
  · constructor
    · exact sub_nonneg.mpr (Nat.floor_le hx.1)
    · have h := Nat.lt_floor_add_one x
      linarith
  · change (((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊) : ℝ) : AddCircle (m : ℝ)) = z
    convert he using 1 <;> congr 1 <;> ring

#print axioms circleCoordinate_fibers
#print axioms circleCoordinate_surjective
end CriticalFK.P70
