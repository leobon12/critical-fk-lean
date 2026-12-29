import CriticalFK.P2065Finite

/-! P2065: the sum over all starts, for a fixed map and fixed area marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2065
open I01 S03 P579 P2011

variable {k : ℕ} {M : ST1.F (ST4.size k)}

theorem weight_loop (Q : ℝ) {m : ST1.MarkTriple (ST1.representative M).1.val} {u : Seeds} {t t' : ST1.Flag (ST4.size k)} (hb : t.2 = false) (hb' : t'.2 = false)
    (hL : (ml M t').loop = (ml M t).loop) : palmWeight Q (palm k M m u t) = palmWeight Q (palm k M m u t') := by
  have h1 : palmBlue (palm k M m u t) = palmBlue (palm k M m u t') := congrArg (bluePerimeter (ST1.representative M)) hL.symm
  have h2 : palmRed (palm k M m u t) = palmRed (palm k M m u t') := congrArg (redPerimeter (ST1.representative M)) hL.symm
  rw [P659.palmWeight_eq, P659.palmWeight_eq, h1, h2]
  simp only [hb, hb']

/-- `t'` is a good start of the loop of `t`. -/
def Rel (red : Bool) (K : ℕ) (M : ST1.F (ST4.size k)) (t t' : ST1.Flag (ST4.size k)) : Prop :=
  t.2 = false ∧ t'.2 = false ∧ (ml M t').loop = (ml M t).loop ∧ Near red K t' M ∧ 2 ≤ per red M t'

/-- **All starts of one map.** -/
theorem fixed (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (K : ℕ) (Q : ℝ) (m : ST1.MarkTriple (ST1.representative M).1.val)
    (H : ST1.Flag (ST4.size k) → Set TargetedSample) (u₀ : Seeds) :
    ∑ t, palmWeight Q (palm k M m u₀ t) * (if Good red K (palm k M m u₀ t) then H19.inner e δ r (zDisk red (palm k M m u₀ t)) (H t) else 0) ≤
      K * ∑ t, palmWeight Q (palm k M m u₀ t) * seedsLaw {u | ∃ t', ∃ y ∈ H t', Run red M m u t t' y} := by
  let W : ST1.Flag (ST4.size k) → ℝ≥0∞ := fun t => palmWeight Q (palm k M m u₀ t)
  let A : ST1.Flag (ST4.size k) → ST1.Flag (ST4.size k) → Set Seeds := fun t t' => {u | Rel red K M t t' ∧ ∃ y ∈ H t', Run red M m u t t' y}
  have hA : ∀ t t', MeasurableSet (A t t') := fun t t' => by
    have : A t t' = {_u | Rel red K M t t'} ∩ ⋃ y ∈ H t', {u | Run red M m u t t' y} := by ext u; simp [A]
    rw [this]
    exact (MeasurableSet.const _).inter (.biUnion (to_countable _) fun y _ => run_measurable red m t t' y)
  have h1 : ∀ t', W t' * (if Good red K (palm k M m u₀ t') then H19.inner e δ r (zDisk red (palm k M m u₀ t')) (H t') else 0) ≤ ∑ t, W t * seedsLaw (A t t') := by
    intro t'
    by_cases hW : W t' = 0
    · rw [hW, zero_mul]; exact zero_le
    split_ifs with hG
    swap
    · rw [mul_zero]; exact zero_le
    have hb' : t'.2 = false := (P659.weight_support hW).1
    have hN : Near red K t' M := hG.1
    have hp : 2 ≤ per red M t' := by
      have := hG.2
      cases red <;> exact this
    set I := H19.inner e δ r (zDisk red (palm k M m u₀ t')) (H t')
    let T := P85.starts (ST1.representative M) (ml M t').loop
    have hT : per red M t' ≤ T.card := by
      rw [P85.starts_card]; unfold per
      cases red
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    have hmem : ∀ t ∈ T, t.2 = false ∧ (ml M t').loop = (ml M t).loop := fun t ht => ⟨(Finset.mem_filter.1 ht).2.2, (Finset.mem_filter.1 ht).2.1.symm⟩
    have h2 : I ≤ ∑ t ∈ T, seedsLaw (A t t') := by
      have hp0 : (per red M t' : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : per red M t' ≠ 0)
      calc I = per red M t' * ((per red M t' : ℝ≥0∞)⁻¹ * I) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hp0 (ENNReal.natCast_ne_top _), one_mul]
        _ ≤ T.card * ((per red M t' : ℝ≥0∞)⁻¹ * I) := by gcongr
        _ = ∑ t ∈ T, (per red M t' : ℝ≥0∞)⁻¹ * I := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun t ht => by
            obtain ⟨h3, h4⟩ := hmem t ht
            exact (one_start red e δ r m h3 hb' h4 hp (H t') u₀).trans (measure_mono fun u hu => ⟨⟨h3, hb', h4, hN, hp⟩, hu⟩)
    calc W t' * I ≤ ∑ t ∈ T, W t * seedsLaw (A t t') := by
          rw [Finset.sum_congr rfl fun t ht => by rw [show W t = W t' from weight_loop Q (hmem t ht).1 hb' (hmem t ht).2], ← Finset.mul_sum]
          gcongr
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine (Finset.sum_le_sum fun t' _ => h1 t').trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  have hc : ∀ u (S : Finset (ST1.Flag (ST4.size k))), (∀ t' ∈ S, u ∈ A t t') → S.card ≤ K := by
    intro u S hS
    obtain ⟨y₀, h⟩ := run_slot (red := red) (m := m) (u := u) (t := t)
    cases y₀ with
    | none =>
      have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun t' ht => ?_
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨-, y, -, hy⟩ := hS t' ht
        obtain ⟨q, -, ⟨a, ha⟩, -⟩ := h t' y hy
        cases ha
    | some y₀ =>
      refine start_count red K y₀ _ fun t' ht => ?_
      obtain ⟨hr, y, -, hy⟩ := hS t' ht
      obtain ⟨q, hq, -, hq'⟩ := h t' y hy
      exact ⟨hr.2.2.2.1, q, hq, hq'⟩
  refine mul_le_mul_right ((overlap Finset.univ (A t) (hA t) K fun u => ?_).trans ?_) _
  · convert hc u (Finset.univ.filter fun t' => u ∈ A t t') fun t' ht => (Finset.mem_filter.1 ht).2
  · refine mul_le_mul_right (measure_mono ?_) _
    rintro u ⟨t', -, y, hy, h⟩
    exact ⟨t', y, hy, h⟩

end CriticalFK.P2065
