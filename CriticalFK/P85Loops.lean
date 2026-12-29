import CriticalFK.P85Density
import CriticalFK.P85Concentration
import CriticalFK.P70Perimeters

/-! The loop test against the cut test: starts of a loop, types, and the error per loop. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03 ST1

instance modelFinite (n : ℕ+) : IsFiniteMeasure (FiniteModel.finiteModelMeasure n) := by
  refine ⟨?_⟩
  have e : FiniteModel.finiteModelMeasure n univ =
      ((FiniteModel.partitionFunction n : ℝ≥0∞))⁻¹ * (FiniteModel.partitionFunction n : ℝ≥0∞) := by
    simp [FiniteModel.finiteModelMeasure, FiniteModel.partitionFunction]
  rw [e]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- One start for each crossed link of the loop, with the prescribed orientation. -/
def starts {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : Finset (Flag n) :=
  Finset.univ.filter fun t => (interfaceGraph M.1.val M.2).connectedComponentMk t = L ∧ t.2 = false

theorem starts_card {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) :
    (starts M L).card = bluePerimeter M L + redPerimeter M L := by
  have h := P70.interface_flags_count M L
  have e1 : (P70.interfaceFlags M L).filter (fun t => t.2 = false) = starts M L := by
    rw [P70.interfaceFlags, Finset.filter_filter]; rfl
  have e2 : ((P70.interfaceFlags M L).filter (fun t => ¬t.2 = false)).card = (starts M L).card := by
    rw [← e1]
    refine Finset.card_bij (fun t _ => seam M t) ?_ ?_ ?_
    · intro t ht
      simp only [P70.interfaceFlags, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨(P70.seam_component M t).trans ht.1, by simp [P70.seam_bit, ht.2]⟩
    · intro t _ u _ h
      exact (P70.seam_involutive M).injective h
    · intro t ht
      simp only [P70.interfaceFlags, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨seam M t, ?_, P70.seam_involutive M t⟩
      simp only [P70.interfaceFlags, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(P70.seam_component M t).trans ht.1, by simp [P70.seam_bit, ht.2]⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := P70.interfaceFlags M L)
    (fun t => t.2 = false)
  rw [e1, e2, h] at h3
  omega

/-- Loops of type (k,l), tested on the actual blue area. -/
def typedLoop {n : ℕ+} (k l : ℕ) (φ : ℝ → ℝ) (M : ST1.F n) : ℝ :=
  ∑ L : Interface (representative M).1.val (representative M).2,
    if bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
      then φ (blueArea (representative M) L) else 0

theorem selected_spec {n : ℕ+} {m : MarkedLoop n} {k l : ℕ}
    {q : RingWord k l × (Disk k × Disk l)} (h : selectedCut m k l = some q) :
    IsRingCut m q.1 q.2.1 q.2.2 := by
  unfold selectedCut at h
  split_ifs at h with H
  rw [Option.some.injEq] at h
  rw [← h]; exact H.choose_spec

theorem selected_none {n : ℕ+} {m : MarkedLoop n} {k l : ℕ}
    (h : ¬(bluePerimeter (representative m.map) m.loop = k ∧
      redPerimeter (representative m.map) m.loop = l)) : selectedCut m k l = none := by
  unfold selectedCut
  rw [dite_eq_right]
  rintro ⟨q, hq⟩
  exact h ⟨hq.1.symm, hq.2.1.symm⟩

theorem selected_exists (hr : U3_ring) {n : ℕ+} {m : MarkedLoop n} {k l : ℕ}
    (hs : m.start.2 = false) (hk : bluePerimeter (representative m.map) m.loop = k)
    (hl : redPerimeter (representative m.map) m.loop = l) :
    ∃ q, selectedCut m k l = some q := by
  subst hk hl
  obtain ⟨q, hq, -⟩ := hr.1 n m hs
  unfold selectedCut
  exact ⟨_, dite_eq_left ⟨q, hq⟩⟩

/-- Averaging over the starts of each loop changes the test by at most the modulus. -/
theorem tested_error (hr : U3_ring) {n : ℕ+} {k l : ℕ} (φ : ℝ → ℝ)
    (test : RingWord k l × (Disk k × Disk l) → ℝ) {w : ℝ} (M : ST1.F n)
    (hw : ∀ (m : MarkedLoop n) (q : RingWord k l × (Disk k × Disk l)),
      m.start.2 = false → IsRingCut m q.1 q.2.1 q.2.2 →
        |φ (blueArea (representative m.map) m.loop) - test q| ≤ w) :
    |typedLoop k l φ M - testedLoop k l test M| ≤ w * (loopTypeCount k l M : ℝ) := by
  unfold typedLoop testedLoop loopTypeCount
  rw [← Finset.sum_sub_distrib, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
  by_cases hL : bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
  swap
  · rw [ite_eq_right hL, ite_eq_right hL, Finset.sum_eq_zero]
    · simp
    · intro t _
      split_ifs with H
      · rw [selected_none (m := ⟨M, L, t, H.1⟩) hL]
      · rfl
  rw [ite_eq_left hL, ite_eq_left hL]
  have hc : ((starts (representative M) L).card : ℝ) = ((k+l:ℕ):ℝ) := by
    rw [starts_card, hL.1, hL.2]
  have hpos : (0:ℝ) < ((k+l:ℕ):ℝ) := by
    have := P70.interface_perimeter_positive (representative M) L
    rw [hL.1, hL.2] at this
    exact_mod_cast this
  set a := φ (blueArea (representative M) L) with ha
  set S : ℝ := ∑ t : Flag n,
      (if H : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t
          = L ∧ t.2 = false then
        match selectedCut ⟨M, L, t, H.1⟩ k l with
        | some q => test q
        | none => 0
      else 0) with hS
  have hcard : ∀ x : ℝ, ∑ t : Flag n, (if t ∈ starts (representative M) L then x else 0) =
      ((k+l:ℕ):ℝ) * x := by
    intro x
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hc]
  have key : |((k+l:ℕ):ℝ) * a - S| ≤ ((k+l:ℕ):ℝ) * w := by
    rw [← hcard a, ← hcard w, hS, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    by_cases ht : (interfaceGraph (representative M).1.val
        (representative M).2).connectedComponentMk t = L ∧ t.2 = false
    · have ht' : t ∈ starts (representative M) L := by simp [starts, ht]
      obtain ⟨q, hq⟩ := selected_exists hr (m := ⟨M, L, t, ht.1⟩) ht.2 hL.1 hL.2
      rw [ite_eq_left ht', ite_eq_left ht', dite_eq_left ht, hq]
      exact hw ⟨M, L, t, ht.1⟩ q ht.2 (selected_spec hq)
    · have ht' : t ∉ starts (representative M) L := by simpa [starts] using ht
      rw [ite_eq_right ht', ite_eq_right ht', dite_eq_right ht]
      simp
  have e : a - 1/((k+l:ℕ):ℝ) * S = 1/((k+l:ℕ):ℝ) * (((k+l:ℕ):ℝ) * a - S) := by
    field_simp
  push_cast at e key hpos ⊢
  change |a - 1/((k:ℝ)+l) * S| ≤ w * 1
  rw [e, abs_mul, abs_of_pos (by positivity), mul_one]
  calc _ ≤ 1/((k:ℝ)+l) * (((k:ℝ)+l) * w) := by gcongr
    _ = w := by field_simp

theorem typed_abs_le {n : ℕ+} (k l : ℕ) {φ : ℝ → ℝ} {C : ℝ} (M : ST1.F n)
    (h : ∀ L, |φ (blueArea (representative M) L)| ≤ C) :
    |typedLoop k l φ M| ≤ C * (loopTypeCount k l M : ℝ) := by
  unfold typedLoop loopTypeCount
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
  split_ifs
  · simpa using h L
  · simp

theorem perimeter_le {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) :
    bluePerimeter M L + redPerimeter M L ≤ 2*(n:ℕ) := by
  have h := P70.interface_flags_count M L
  have h2 : (P70.interfaceFlags M L).card ≤ Fintype.card (Flag n) := Finset.card_le_univ _
  have h3 : Fintype.card (Flag n) = 4*(n:ℕ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  omega

/-- Splitting the loop test by the type of the loop. -/
theorem loopTest_types {n : ℕ+} (ψ : ℝ × ℝ → ℝ) (M : ST1.F n) (K : ℕ)
    (hK : ∀ k : ℕ, K ≤ k → ∀ u ∈ Icc (0:ℝ) 1, ψ (k/B n, u) = 0)
    (hu : ∀ L, blueArea (representative M) L ∈ Icc (0:ℝ) 1) :
    loopTest ψ M = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range (2*(n:ℕ)+1),
      typedLoop k l (fun u => ψ (k/B n, u)) M := by
  unfold typedLoop loopTest
  simp_rw [Finset.sum_comm (s := Finset.range (2*(n:ℕ)+1))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hL := perimeter_le (representative M) L
  have h1 : ∀ k ∈ Finset.range K, (∑ l ∈ Finset.range (2*(n:ℕ)+1),
      if bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
        then ψ (k/B n, blueArea (representative M) L) else 0) =
      if bluePerimeter (representative M) L = k
        then ψ (k/B n, blueArea (representative M) L) else 0 := by
    intro k _
    by_cases hk : bluePerimeter (representative M) L = k
    · simp only [hk, true_and, ite_true]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    · simp [hk]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hK _ (by simpa using h) _ (hu L)
end CriticalFK.P85
