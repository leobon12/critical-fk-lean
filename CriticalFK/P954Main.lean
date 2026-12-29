import CriticalFK.P954First
import CriticalFK.P798Plan

/-! P954: ae success and the uniform law of the first eligible slot. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P954
open I01 S48 P657 P798

def eligibles (k : ℕ) (w : Option (ℕ × ℕ)) : Finset ℕ := (Finset.range k).filter (Eligible k w)

theorem eligible_lt {k w} (hw : ValidWindow k w) {t} (h : Eligible k w t) : t < k := by
  cases w with
  | none => exact h.2.2
  | some p => exact lt_of_lt_of_le h.2.2 (hw p rfl).2.1

theorem mem_eligibles {k w} (hw : ValidWindow k w) {t} : t ∈ eligibles k w ↔ Eligible k w t := by
  simp only [eligibles,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨eligible_lt hw h,h⟩⟩

theorem eligibles_ne {k w} (hk : 2 ≤ k) (hw : ValidWindow k w) : (eligibles k w).card ≠ 0 := by
  rw [Finset.card_ne_zero]
  cases w with
  | none => exact ⟨1,(mem_eligibles hw).2 (by simp only [Eligible,Option.getD_none]; omega)⟩
  | some p =>
    have := hw p rfl
    exact ⟨max 1 p.1,(mem_eligibles hw).2 (by simp only [Eligible,Option.getD_some]; omega)⟩

/-- The seeds with an eligible slot. -/
def good (k : ℕ) (w : Option (ℕ × ℕ)) : Set ℝ := {r | Eligible k w (slot k r)}

theorem good_measurable (k w) : MeasurableSet (good k w) :=
  slot_measurable k (t := {t | Eligible k w t}) .of_discrete

theorem good_law {k w} (hw : ValidWindow k w) :
    seedLaw (good k w) = (eligibles k w).card * ENNReal.ofReal (1/k) := by
  have h : good k w = ⋃ t ∈ eligibles k w, {r | slot k r = t} := by
    ext r
    simp [good,mem_eligibles hw]
  rw [h,measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun t ht => slot_law (eligible_lt hw ((mem_eligibles hw).1 ht))]
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun r h h' => hab (h.symm.trans h')
  · intro t _
    exact slot_measurable k (measurableSet_singleton t)

theorem uniform_cancel {N : ℕ} (hN : N ≠ 0) {n : ℕ} (hn : 0 < n) :
    ((N : ℝ≥0∞) * ENNReal.ofReal (1/n))⁻¹ * ENNReal.ofReal (1/n) = (N : ℝ≥0∞)⁻¹ := by
  have h0 : ENNReal.ofReal (1/n) ≠ 0 := by
    simpa using hn.ne'
  rw [ENNReal.mul_inv (.inl (by exact_mod_cast hN)) (.inl (ENNReal.natCast_ne_top N)),mul_assoc,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,mul_one]

theorem numbers_snd {B : Set (ℕ → ℝ)} :
    numbersLaw (Prod.snd ⁻¹' B) = Measure.infinitePi (fun _ : ℕ => seedLaw) B := by
  have : (Prod.snd ⁻¹' B : Set Numbers) = univ ×ˢ B := by ext; simp
  rw [this,numbersLaw,Measure.prod_prod,measure_univ,one_mul]

instance : IsProbabilityMeasure numbersLaw := by unfold numbersLaw; infer_instance

theorem ae_hit {k w} (hk : 2 ≤ k) (hw : ValidWindow k w) :
    ∀ᵐ z ∂numbersLaw, ∃ j, Eligible k w (slot k (z.2 j)) := by
  have hS := good_measurable k w
  have hp : seedLaw (good k w) ≠ 0 := by
    rw [good_law hw]
    refine mul_ne_zero (by exact_mod_cast eligibles_ne hk hw) ?_
    simpa using (by omega : k ≠ 0)
  have h : numbersLaw (Prod.snd ⁻¹' hitIn (good k w) (good k w)) = 1 := by
    rw [numbers_snd,hitIn_law hS hS subset_rfl]
    exact ENNReal.inv_mul_cancel hp (measure_ne_top _ _)
  have hsub : (Prod.snd ⁻¹' hitIn (good k w) (good k w) : Set Numbers) ⊆
      {z | ∃ j, Eligible k w (slot k (z.2 j))} := fun z ⟨n,hn,_⟩ => ⟨n,hn⟩
  have hm : MeasurableSet {z : Numbers | ∃ j, Eligible k w (slot k (z.2 j))} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun j => hS.preimage ((measurable_pi_apply j).comp measurable_snd)
  exact (prob_compl_eq_zero_iff hm).2 (le_antisymm prob_le_one (h ▸ measure_mono hsub))

theorem firstSlot_eligible {k w} {z : Numbers} (h : ∃ j, Eligible k w (slot k (z.2 j))) :
    Eligible k w (firstSlot k w z) := by
  rw [firstSlot,dite_eq_left h]
  exact Nat.find_spec h

theorem good_ae {k w} (hk : 2 ≤ k) (hw : ValidWindow k w) :
    ∀ᵐ z ∂numbersLaw, GoodNumbers k w z := by
  filter_upwards [ae_hit hk hw] with z hz
  have h := firstSlot_eligible hz
  refine ⟨?_,h.1,eligible_lt hw h⟩
  cases w with
  | none => exact Nat.mod_lt _ (by omega)
  | some p => exact (by omega : 0 < k)

theorem firstSlot_eq {k w t} (ht : Eligible k w t) :
    {z | firstSlot k w z = t} = Prod.snd ⁻¹' hitIn (good k w) {r | slot k r = t} := by
  ext z
  change firstSlot k w z = t ↔ ∃ n, slot k (z.2 n) = t ∧ ∀ m < n, ¬ Eligible k w (slot k (z.2 m))
  constructor
  · intro h
    by_cases hz : ∃ j, Eligible k w (slot k (z.2 j))
    · rw [firstSlot,dite_eq_left hz] at h
      exact ⟨_,h,fun m hm => Nat.find_min hz hm⟩
    · rw [firstSlot,dite_eq_right hz] at h
      exact absurd ht.1 (by omega)
  · rintro ⟨n,hn,hm⟩
    have hz : ∃ j, Eligible k w (slot k (z.2 j)) := ⟨n,by rw [hn]; exact ht⟩
    rw [firstSlot,dite_eq_left hz,(Nat.find_eq_iff hz).2 ⟨by rw [hn]; exact ht,hm⟩,hn]

theorem firstSlot_law {k w t} (hk : 2 ≤ k) (hw : ValidWindow k w) (ht : Eligible k w t) :
    numbersLaw {z | firstSlot k w z = t} = ((eligibles k w).card : ℝ≥0∞)⁻¹ := by
  rw [firstSlot_eq ht,numbers_snd,hitIn_law (B := {r | slot k r = t}) (good_measurable k w)
    (slot_measurable k (measurableSet_singleton t)) (fun r (hr : slot k r = t) => by
      change Eligible k w (slot k r); rw [hr]; exact ht),
    good_law hw,slot_law (eligible_lt hw ht)]
  exact uniform_cancel (eligibles_ne hk hw) (by omega)

end CriticalFK.P954
