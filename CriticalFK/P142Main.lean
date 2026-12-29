import CriticalFK.S07StatementsLifetime
import CriticalFK.P142Order
import CriticalFK.P142Measurable

/-! Definition 5.2: the three statements of the skeleton, without hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

theorem ContourConstruction_of : CriticalFK.S07.ContourConstruction :=
  ⟨isJumpEnumeration, measurable_end, measurable_height, fun _ h _ =>
    ⟨one_lt_end h, height_continuousOn h, height_zero, height_end h, fun _ hu => height_pos h hu,
      fun _ _ ht => height_tips h ht, fun _ _ hl => Relation.EqvGen.rel _ _ (Or.inl hl)⟩⟩

theorem D5_2_of : CriticalFK.S07.D5_2 := ⟨ContourConstruction_of, DurationIndependence_holds⟩

theorem DirectRelation_closed_of : CriticalFK.S07.DirectRelation_closed := by
  intro v h a R
  have hR : ∀ u w, R u w ↔ contourHeight v a u = contourHeight v a w ∧
      ∀ r ∈ uIcc u.val w.val, contourHeight v a u ≤ contourHeight v a r := fun _ _ => Iff.rfl
  refine ⟨⟨fun u => ?_, fun {u w} huw => ?_, fun {u w x} huw hwx => ?_⟩, ?_, ?_⟩
  · refine (hR _ _).2 ⟨rfl, fun r hr => ?_⟩
    rw [uIcc_self, mem_singleton_iff] at hr
    rw [hr]
  · rw [hR] at huw ⊢
    refine ⟨huw.1.symm, fun r hr => ?_⟩
    rw [← huw.1]; exact huw.2 r (by rwa [uIcc_comm])
  · rw [hR] at huw hwx ⊢
    refine ⟨huw.1.trans hwx.1, fun r hr => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := w.val) hr with h1 | h1
    · exact huw.2 r h1
    · rw [huw.1]; exact hwx.2 r h1
  · have hc : Continuous fun u : Icc (0 : ℝ) (contourEnd v a) => contourHeight v a u :=
      continuousOn_iff_continuous_domRestrict.1 (height_continuousOn h)
    -- the point at the fraction `ρ` between the two labels
    have hmem : ∀ (p : Icc (0 : ℝ) (contourEnd v a) × Icc (0 : ℝ) (contourEnd v a)) (ρ : Icc (0 : ℝ) 1),
        (1 - ρ.val) * p.1.val + ρ.val * p.2.val ∈ Icc (0 : ℝ) (contourEnd v a) := fun p ρ =>
      (convex_Icc (0 : ℝ) (contourEnd v a)) p.1.2 p.2.2 (sub_nonneg.2 ρ.2.2) ρ.2.1 (by ring)
    have hs : {p : Icc (0 : ℝ) (contourEnd v a) × Icc (0 : ℝ) (contourEnd v a) | R p.1 p.2} =
        {p | contourHeight v a p.1 = contourHeight v a p.2} ∩ ⋂ ρ : Icc (0 : ℝ) 1,
          {p | contourHeight v a p.1 ≤ contourHeight v a (⟨_, hmem p ρ⟩ : Icc (0 : ℝ) (contourEnd v a))} := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, hR]
      refine and_congr_right fun _ => ⟨fun H ρ => H _ ?_, fun H r hr => ?_⟩
      · rw [← segment_eq_uIcc]
        exact ⟨1 - ρ.val, ρ.val, sub_nonneg.2 ρ.2.2, ρ.2.1, by ring, rfl⟩
      · rw [← segment_eq_uIcc] at hr
        obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hr
        obtain rfl : x = 1 - y := by linarith
        exact H ⟨y, hy, by linarith⟩
    rw [hs]
    refine (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).inter (isClosed_iInter fun ρ => ?_)
    refine isClosed_le (hc.comp continuous_fst) (hc.comp (Continuous.subtype_mk ?_ _))
    fun_prop
  · intro u₁ u₂ u₃ u₄ h12 h23 h34 h13 h24
    have l12 : u₁.val < u₂.val := h12
    have l23 : u₂.val < u₃.val := h23
    have l34 : u₃.val < u₄.val := h34
    rw [hR] at h13 h24 ⊢
    rw [uIcc_of_le (by linarith)] at h13 h24 ⊢
    have a1 := h13.2 u₂ ⟨l12.le, l23.le⟩
    have a2 := h24.2 u₃ ⟨l23.le, l34.le⟩
    exact ⟨by linarith [h13.1], fun r hr => h13.2 r ⟨hr.1, hr.2.trans l23.le⟩⟩

end CriticalFK.P142
