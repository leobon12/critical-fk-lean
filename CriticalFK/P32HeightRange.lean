import CriticalFK.P32HeightClock

/-! The ladder height range includes every Cauchy record level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordPath
open MoT.Lev
variable {x : ℝ≥0 → ℝ}

lemma Good.continuousOn_records (h : Good x) : ContinuousOn x (infSet x) := by
  intro t ht
  have hl : ContinuousWithinAt x (infSet x ∩ Iio t) t := by
    by_cases hb : (𝓝[infSet x ∩ Iio t] t) = ⊥
    · exact (show Tendsto x (𝓝[infSet x ∩ Iio t] t) (𝓝 (x t)) from hb ▸ tendsto_bot)
    haveI : NeBot (𝓝[infSet x ∩ Iio t] t) := ⟨hb⟩
    have hL := h.cadlag.tendsto_nhdsLT_leftLim t
    have hL' : Tendsto x (𝓝[infSet x ∩ Iio t] t) (𝓝 (Function.leftLim x t)) :=
      hL.mono_left (nhdsWithin_mono _ inter_subset_right)
    have hm : ∀ v < t, Function.leftLim x t ≤ x v := by
      intro v hv
      apply le_of_tendsto hL'
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hv), self_mem_nhdsWithin]
        with u hvu hu
      exact (h.mem_iff u).1 hu.1 v hvu.le
    have he : x t = Function.leftLim x t := by
      by_contra hne
      have hev : ∀ᶠ u in 𝓝[infSet x ∩ Iio t] t, u ∈ infSet x ∩ Iio t := self_mem_nhdsWithin
      obtain ⟨u, hu⟩ := hev.exists
      obtain ⟨w, hw, hwx⟩ := h.noLeftMin 0 t (zero_le.trans_lt hu.2) _ hL hne
      exact not_lt_of_ge (hm w hw.2) hwx
    change Tendsto x (𝓝[infSet x ∩ Iio t] t) (𝓝 (x t))
    rw [he]
    exact hL'
  have hr := (h.right t).mono (inter_subset_right (s := infSet x))
  have he : (infSet x ∩ Iio t) ∪ (infSet x ∩ Ici t) = infSet x := by
    ext u
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
    have hh := lt_or_ge u t
    tauto
  simpa only [he] using hl.union hr

lemma Good.height_range {ℓ : ℝ≥0 → ℝ≥0} (h : Good x)
    (hr : infSet x = closure (range (invR ℓ))) :
    recordHeights x = closure (range fun v => -x (invR ℓ v)) := by
  have he : {t | ∀ u ≤ t, x t ≤ x u} = infSet x := by
    ext t
    exact (h.mem_iff t).symm
  rw [recordHeights, he, hr]
  have hc : ContinuousOn (fun t => -x t) (closure (range (invR ℓ))) :=
    hr ▸ h.continuousOn_records.neg
  have hi : (fun t => -x t) '' range (invR ℓ) = range (fun v => -x (invR ℓ v)) := by
    rw [← range_comp]
    rfl
  apply subset_antisymm
  · apply closure_minimal _ isClosed_closure
    simpa only [hi] using hc.image_closure
  · rw [← hi]
    exact closure_mono (image_mono subset_closure)

#print axioms Good.continuousOn_records
#print axioms Good.height_range
end CriticalFK.P32.RecordPath
