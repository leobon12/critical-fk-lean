import CriticalFK.P486Place
import CriticalFK.P486Loops

/-! P486: the areas inside of the disc differ by the ring only. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k : ℕ}

/-- Twice the number of edges times the area: every flag counts one half. -/
theorem half_area (M : Decorated n) (H : FlagSphere M.1.val ≃ₜ ST3.Sphere) {S : Set ST3.Sphere} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * (n : ℕ)) * (area M.1.val).map H S = 2⁻¹ * ∑ t : Flag n, triangleArea {p | H (flagInclusion M.1.val t p) ∈ S} := by
  rw [Measure.map_apply H.continuous.measurable hS, area_apply _ (H.continuous.measurable hS), ← mul_assoc]
  congr 1
  have h1 : ENNReal.ofReal (2 * (n : ℕ)) = 2 * (n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
  have hn : (n : ℝ≥0∞) ≠ 0 := by simp
  have hn' : (n : ℝ≥0∞) ≠ ⊤ := by simp
  rw [h1, show (4 * (n : ℝ≥0∞)) = 2 * (2 * n) by rw [← mul_assoc]; norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (ENNReal.mul_ne_top (by norm_num) hn'), one_mul]

namespace CutOn
variable {s : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  (C : CutOn s M D G) (C' : CutOn false M' D G') {H : FlagSphere M.1.val ≃ₜ ST3.Sphere} {pl : FlagSphere M'.1.val ≃ₜ ST3.Sphere}

theorem area_bound [Fintype I] (hd : ∀ t p, H ((sheet s M).inc t p) ∈ dis ↔ C.InA t p) (hd' : ∀ t p, pl ((sheet false M').inc t p) ∈ dis ↔ C'.InA t p)
    (hr : ∀ q : KD D, range (fun p => H (flagInclusion M.1.val (C.fl (.inl q)) p)) = range fun p => pl (flagInclusion M'.1.val (C'.fl (.inl q)) p))
    {S W : Set ST3.Sphere} (hS : MeasurableSet S) (hW : MeasurableSet W)
    (hSW : ∀ t, (range (fun p => pl (flagInclusion M'.1.val t p)) ∩ (S ∩ dis)).Nonempty → range (fun p => pl (flagInclusion M'.1.val t p)) ⊆ W) :
    ENNReal.ofReal (2 * (n : ℕ)) * (area M.1.val).map H (S ∩ dis) ≤
      ENNReal.ofReal (2 * (n' : ℕ)) * (area M'.1.val).map pl (W ∩ dis) + (Fintype.card I : ℝ≥0∞) := by
  have hdm : MeasurableSet (dis : Set ST3.Sphere) := ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed.measurableSet
  rw [half_area M H (hS.inter hdm), half_area M' pl (hW.inter hdm)]
  have e : (Fintype.card I : ℝ≥0∞) = 2⁻¹ * ((2 * Fintype.card I : ℕ) : ℝ≥0∞) := by
    push_cast; rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [e, ← mul_add]
  refine mul_le_mul_right ?_ _
  let f : Flag n → ℝ≥0∞ := fun t => triangleArea {p | H (flagInclusion M.1.val t p) ∈ S ∩ dis}
  let f' : Flag n' → ℝ≥0∞ := fun t => triangleArea {p | pl (flagInclusion M'.1.val t p) ∈ W ∩ dis}
  have hrange : ∀ t, (∃ p, H (flagInclusion M.1.val t p) ∈ dis) → C.Inn t ∨ C.Ring t := by
    rintro t ⟨p, hp⟩
    have h := (hd t (coi s M t p)).1 (by change H (flagInclusion M.1.val t _) ∈ _; rw [co_coi]; exact hp)
    exact h.imp id And.left
  have hz : ∀ t, ¬ C.Inn t → ¬ C.Ring t → f t = 0 := by
    intro t h1 h2
    have : {p | H (flagInclusion M.1.val t p) ∈ S ∩ dis} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => (hrange t ⟨p, h.2⟩).elim h1 h2
    change triangleArea _ = 0
    rw [this, measure_empty]
  have hin : ∀ q : KD D, f (C.fl (.inl q)) ≤ f' (C'.fl (.inl q)) := by
    intro q
    by_cases hq : ∃ p, H (flagInclusion M.1.val (C.fl (.inl q)) p) ∈ S ∩ dis
    · obtain ⟨p, hp⟩ := hq
      obtain ⟨p', hp'⟩ : H (flagInclusion M.1.val (C.fl (.inl q)) p) ∈ range fun p => pl (flagInclusion M'.1.val (C'.fl (.inl q)) p) := by
        rw [← hr]; exact ⟨p, rfl⟩
      have h1 := hSW _ ⟨_, ⟨p', hp'⟩, hp⟩
      have : {p | pl (flagInclusion M'.1.val (C'.fl (.inl q)) p) ∈ W ∩ dis} = univ := by
        refine eq_univ_of_forall fun p => ⟨h1 ⟨p, rfl⟩, ?_⟩
        have h2 := (hd' (C'.fl (.inl q)) (coi false M' (C'.fl (.inl q)) p)).2 (Or.inl ⟨q, rfl⟩)
        change pl (flagInclusion M'.1.val _ _) ∈ _ at h2
        rwa [co_coi] at h2
      change _ ≤ triangleArea _
      rw [this, measure_univ]; exact prob_le_one
    · have : {p | H (flagInclusion M.1.val (C.fl (.inl q)) p) ∈ S ∩ dis} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hq ⟨p, h⟩
      change triangleArea _ ≤ _
      rw [this, measure_empty]; exact bot_le
  have hring : ∑ t ∈ Finset.univ.filter (fun t => C.Ring t), f t ≤ ((2 * Fintype.card I : ℕ) : ℝ≥0∞) := by
    have hc : (Finset.univ.filter fun t => C.Ring t).card ≤ 2 * Fintype.card I := by
      have h1 : (Finset.univ.filter fun t => C.Ring t) ⊆ (Finset.univ : Finset (I × Bool)).image fun y => C.rf y.1 y.2 := by
        intro t ht
        obtain ⟨i, x, h⟩ := C.ring_iff.1 (Finset.mem_filter.1 ht).2
        exact Finset.mem_image.2 ⟨(i, x), Finset.mem_univ _, h.symm⟩
      refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    refine (Finset.sum_le_sum fun t _ => prob_le_one).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc
  have hinn : ∑ t ∈ Finset.univ.filter (fun t => ¬ C.Ring t), f t ≤ ∑ t, f' t := by
    have h1 : ∑ t ∈ Finset.univ.filter (fun t => ¬ C.Ring t), f t ≤ ∑ t ∈ Finset.univ.image (fun q : KD D => C.fl (.inl q)), f t := by
      refine Finset.sum_le_sum_of_ne_zero fun t ht h0 => ?_
      by_contra hn
      refine h0 (hz t (fun ⟨q, hq⟩ => hn (Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq.symm⟩)) (Finset.mem_filter.1 ht).2)
    refine h1.trans ?_
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl.inj (C.fl_inj h))]
    refine (Finset.sum_le_sum fun q _ => hin q).trans ?_
    rw [← Finset.sum_image (f := f') (g := fun q : KD D => C'.fl (.inl q)) (fun a _ b _ h => Sum.inl.inj (C'.fl_inj h))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change ∑ t, f t ≤ ∑ t, f' t + _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t => C.Ring t), add_comm]
  exact add_le_add hinn hring

end CutOn
end CriticalFK.P486
