import CriticalFK.F07Defs

namespace CriticalFK.F07

theorem triangular_unit_generators {n : ℕ} (v : Fin n → IntVec n)
    (hdiag : ∀ i, v i i = 1) (hzero : ∀ i j, j < i → v i j = 0) :
    Submodule.span ℤ (Set.range v) = ⊤ := by
  classical
  let L := Submodule.span ℤ (Set.range v)
  have unit (k : ℕ) : ∀ i : Fin n, n - i.val = k → Pi.single i (1 : ℤ) ∈ L := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      let tail : IntVec n := ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        v i j • Pi.single j (1 : ℤ)
      have htail : tail ∈ L := by
        apply Submodule.sum_mem
        intro j hj
        apply L.smul_mem
        have hij : i < j := (Finset.mem_filter.mp hj).2
        apply ih (n - j.val) ?_ j rfl
        have hjn := j.isLt
        have hij' : i.val < j.val := hij
        omega
      have hrepr : Pi.single i (1 : ℤ) = v i - tail := by
        funext j
        have ht : tail j = if i < j then v i j else 0 := by
          simp [tail, Finset.sum_apply, Pi.single_apply, mul_ite]
        change (Pi.single i (1 : ℤ) : IntVec n) j = v i j - tail j
        rw [ht]
        rcases lt_trichotomy j i with h | h | h
        · simp [Pi.single_eq_of_ne (ne_of_lt h), not_lt_of_gt h, hzero i j h]
        · subst j
          simp [hdiag]
        · simp [Pi.single_eq_of_ne (ne_of_gt h), h]
      rw [hrepr]
      exact L.sub_mem (Submodule.subset_span (Set.mem_range_self i)) htail
  apply top_unique
  intro x _
  rw [← LinearMap.sum_single_apply (fun _ : Fin n => ℤ) x]
  apply Submodule.sum_mem
  intro i _
  have h : (Pi.single i (x i) : IntVec n) = x i • Pi.single i (1 : ℤ) := by
    rw [← Pi.single_smul]
    simp
  rw [h]
  exact L.smul_mem (x i) (unit (n - i.val) i rfl)

end CriticalFK.F07
