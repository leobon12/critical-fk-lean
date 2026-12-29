import CriticalFK.P84Fiber
import CriticalFK.P71Disks
import CriticalFK.P85Loops

/-! The weighted sum over maps and link starts, as a sum over fillings. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P84
open ST1 S03

abbrev Filling (k l : ℕ) := RingWord k l × (Disk k × Disk l)

theorem volume_le_finite (p N : ℕ) : {D : Disk p | diskVolume D ≤ N}.Finite := by
  have h : {D : Disk p | diskVolume D ≤ N} = ⋃ j ∈ Finset.range (N+1), {D : Disk p | diskVolume D = j} := by
    ext D; simp
  rw [h]
  exact (Finset.range (N+1)).finite_toSet.biUnion fun j _ => P71.finite_volume p j

theorem constraint_iff {n k l : ℕ} (D : Disk k) (E : Disk l) : (D, E) ∈ volumeConstraint n k l ↔
    diskVolume D + diskVolume E + (k + l) = 2 * n := by
  change (diskVolume D : ℤ) + diskVolume E = 2 * (n:ℤ) - k - l ↔ _
  omega

theorem fillings_finite (n k l : ℕ) : {q : Filling k l | q.2 ∈ volumeConstraint n k l}.Finite := by
  refine ((Set.finite_univ (α := RingWord k l)).prod
    ((volume_le_finite k (2*n)).prod (volume_le_finite l (2*n)))).subset ?_
  rintro ⟨w, D, E⟩ h
  have := (constraint_iff D E).mp h
  exact ⟨trivial, by change diskVolume D ≤ _; omega, by change diskVolume E ≤ _; omega⟩

/-- The finite set of fillings of the right volume. -/
def Good (n k l : ℕ) : Finset (Filling k l) := (fillings_finite n k l).toFinset

theorem mem_good {n k l : ℕ} (q : Filling k l) : q ∈ Good n k l ↔ q.2 ∈ volumeConstraint n k l := by
  simp [Good]

def loopWeight {k l : ℕ} (q : Filling k l) : ℝ := 2 ^ (diskLoops q.2.1 + diskLoops q.2.2 + 1)

/-- The value of a test on the cut at one flag. -/
def cutValue {n : ℕ+} (k l : ℕ) (test : Filling k l → ℝ) (M : ST1.F n) (t : Flag n) : ℝ :=
  if t.2 = false then
    match selectedCut ⟨M, _, t, rfl⟩ k l with
    | some q => test q
    | none => 0
  else 0

theorem testedLoop_eq {n : ℕ+} (k l : ℕ) (test : Filling k l → ℝ) (M : ST1.F n) :
    testedLoop k l test M = 1 / (k + l : ℕ) * ∑ t : Flag n, cutValue k l test M t := by
  unfold testedLoop
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single ((interfaceGraph (representative M).1.val
    (representative M).2).connectedComponentMk t)]
  · unfold cutValue
    by_cases h : t.2 = false
    · rw [dite_eq_left ⟨rfl, h⟩, ite_eq_left h]; rfl
    · rw [dite_eq_right (fun h' => h h'.2), ite_eq_right h]
  · intro L _ hL
    exact dite_eq_right fun h => hL h.1.symm
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem cutValue_eq (ht : U3_tutte) {n : ℕ+} {k l : ℕ} (test : Filling k l → ℝ) (M : ST1.F n)
    (t : Flag n) : (FiniteModel.classWeight M : ℝ) * cutValue k l test M t =
      ∑ q ∈ Good n k l, if t.2 = false ∧ CutAt M t q.1 q.2.1 q.2.2 then
        loopWeight q * test q else 0 := by
  unfold cutValue
  by_cases hb : t.2 = false
  swap
  · rw [ite_eq_right hb, mul_zero, Finset.sum_eq_zero]
    exact fun q _ => ite_eq_right fun h => hb h.1
  rw [ite_eq_left hb]
  cases hs : selectedCut ⟨M, _, t, rfl⟩ k l with
  | none =>
    change _ * (0:ℝ) = _
    rw [mul_zero, Finset.sum_eq_zero]
    intro q _
    refine ite_eq_right fun h => ?_
    have h2 := (ringCut_iff' ht M t hb _ _ _).mpr h.2
    unfold selectedCut at hs
    rw [dite_eq_left ⟨q, h2⟩] at hs
    cases hs
  | some q =>
    change _ * test q = _
    have h1 := (ringCut_iff' ht M t hb _ _ _).mp (P85.selected_spec hs)
    obtain ⟨h2, h3⟩ := cut_counts ht h1
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left ⟨hb, h1⟩]
      congr 1
      unfold FiniteModel.classWeight weight loopWeight
      rw [h3]; push_cast; rfl
    · intro q' _ hq
      refine ite_eq_right fun h => hq ?_
      obtain ⟨e1, e2, e3⟩ := cut_unique h1 h.2
      exact Prod.ext e1.symm (Prod.ext e2.symm e3.symm)
    · intro h
      exact (h ((mem_good q).mpr ((constraint_iff _ _).mpr h2))).elim

/-- The weighted count over maps and starts. -/
theorem weighted_sum (ht : U3_tutte) (n : ℕ+) {k l : ℕ} (hkl : 0 < k + l) (test : Filling k l → ℝ) :
    ∑ M : ST1.F n, (FiniteModel.classWeight M : ℝ) * testedLoop k l test M =
      1 / (k + l : ℕ) * ∑ q ∈ Good n k l, 2 * (n : ℝ) * (loopWeight q * test q) := by
  simp_rw [testedLoop_eq]
  have e1 : ∀ M : ST1.F n, (FiniteModel.classWeight M : ℝ) * (1 / (k + l : ℕ) *
      ∑ t : Flag n, cutValue k l test M t) = 1 / (k + l : ℕ) * ∑ t : Flag n,
        ∑ q ∈ Good n k l, if t.2 = false ∧ CutAt M t q.1 q.2.1 q.2.2 then
          loopWeight q * test q else 0 := by
    intro M
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => cutValue_eq ht test M t
  simp_rw [e1]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type' (f := fun (M : ST1.F n) (t : Flag n) => ∑ q ∈ Good n k l,
    if t.2 = false ∧ CutAt M t q.1 q.2.1 q.2.2 then loopWeight q * test q else 0),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h := fiber_card ht n hkl q.1 q.2.1 q.2.2
    ((constraint_iff _ _).mp ((mem_good q).mp hq))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact_mod_cast h

/-- A test equal to one counts the loops of the type. -/
theorem testedLoop_one (hcut : ∀ (n : ℕ+) (m : MarkedLoop n), m.start.2 = false →
    let k := bluePerimeter (ST1.representative m.map) m.loop
    let l := redPerimeter (ST1.representative m.map) m.loop
    ∃! q : RingWord k l × (Disk k × Disk l), IsRingCut m q.1 q.2.1 q.2.2)
    {n : ℕ+} {k l : ℕ} (hkl : 0 < k + l) (M : ST1.F n) :
    testedLoop k l (fun _ => 1) M = (loopTypeCount k l M : ℝ) := by
  unfold testedLoop loopTypeCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun L _ => ?_
  have hN : ((k + l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkl.ne'
  by_cases hT : bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
  · rw [ite_eq_left hT]
    have h1 : ∀ t : Flag n, (if H : (interfaceGraph (representative M).1.val
        (representative M).2).connectedComponentMk t = L ∧ t.2 = false then
        match selectedCut ⟨M, L, t, H.1⟩ k l with
        | some q => (1:ℝ)
        | none => 0
        else 0) = if t ∈ P85.starts (representative M) L then 1 else 0 := by
      intro t
      by_cases H : (interfaceGraph (representative M).1.val
        (representative M).2).connectedComponentMk t = L ∧ t.2 = false
      · rw [dite_eq_left H, ite_eq_left (by simpa [P85.starts] using H)]
        obtain ⟨hk, hl⟩ := hT
        subst hk hl
        obtain ⟨q, hq, -⟩ := hcut n ⟨M, L, t, H.1⟩ H.2
        have : ∃ q', selectedCut ⟨M, L, t, H.1⟩ (bluePerimeter (representative M) L)
            (redPerimeter (representative M) L) = some q' := by
          unfold selectedCut
          exact ⟨_, dite_eq_left ⟨q, hq⟩⟩
        obtain ⟨q', hq'⟩ := this
        rw [hq']
      · rw [dite_eq_right H, ite_eq_right (by simpa [P85.starts] using H)]
    have h2 : ∑ t : Flag n, (if t ∈ P85.starts (representative M) L then (1:ℝ) else 0) =
        (k + l : ℕ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, P85.starts_card, hT.1, hT.2,
        nsmul_eq_mul, mul_one]
    refine (congrArg (fun s : ℝ => 1 / ((k:ℝ) + l) * s)
      ((Finset.sum_congr rfl fun t _ => h1 t).trans h2)).trans ?_
    push_cast at hN ⊢
    field_simp
  · rw [ite_eq_right hT, Finset.sum_eq_zero, mul_zero]
    intro t _
    split_ifs with H
    · rw [P85.selected_none (m := ⟨M, L, t, H.1⟩) hT]
    · rfl

#print axioms weighted_sum
#print axioms testedLoop_one
end CriticalFK.P84
