import CriticalFK.P32RecordPath

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordPath
open MoT.Lev
variable {x : ℝ≥0 → ℝ}

lemma add_tendsto_left (s r : ℝ≥0) :
    Tendsto (fun u => s + u) (𝓝[<] r) (𝓝[<] (s + r)) :=
  tendsto_nhdsWithin_iff.2
    ⟨((continuous_const.add continuous_id).tendsto r).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left s).2 hu⟩

lemma cadlag_after (hx : IsCadlag x) (s : ℝ≥0) :
    IsCadlag (fun t => x (s + t) - x s) := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have ht : Tendsto (fun u => s + u) (𝓝[>] r) (𝓝[>] (s + r)) :=
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.add continuous_id).tendsto r).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left s).2 hu⟩
    exact ((hx.isRightContinuous (s + r)).tendsto.comp ht).sub_const _
  · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (s + r)
    exact ⟨l - x s, (hl.comp (add_tendsto_left s r)).sub_const _⟩

lemma Good.shift (h : Good x) (s : ℝ≥0) : Good (fun t => x (s + t) - x s) := by
  refine ⟨cadlag_after h.cadlag s, fun a r har L hl hne => ?_⟩
  have hr : 0 < r := zero_le.trans_lt har
  have : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  have hleft := h.cadlag.tendsto_nhdsLT_leftLim (s + r)
  have he : Function.leftLim x (s + r) - x s = L := tendsto_nhds_unique
    ((hleft.comp (add_tendsto_left s r)).sub_const _) hl
  have hne' : x (s + r) ≠ Function.leftLim x (s + r) := by
    intro hh
    exact hne (by rw [hh, he])
  obtain ⟨w, hw, hv⟩ := h.noLeftMin (s + a) (s + r) ((add_lt_add_iff_left s).2 har)
    _ hleft hne'
  have hsw : s ≤ w := le_self_add.trans hw.1.le
  refine ⟨w - s, ⟨?_, ?_⟩, ?_⟩
  · exact lt_tsub_iff_left.2 hw.1
  · exact (tsub_lt_iff_right hsw).2 (by simpa only [add_comm] using hw.2)
  · rw [add_tsub_cancel_of_le hsw, ← he]
    exact sub_lt_sub_right hv _

lemma Good.shiftSet_eq (h : Good x) {s : ℝ≥0} (hs : s ∈ infSet x) :
    shiftSet (infSet x) s = infSet (fun t => x (s + t) - x s) := by
  ext t
  rw [(h.shift s).mem_iff, shiftSet, mem_ofPred_eq, h.mem_iff]
  constructor
  · intro ht r hr
    linarith [ht (s + r) (add_le_add le_rfl hr)]
  · intro ht r hr
    rcases le_total s r with h1 | h1
    · have hh := ht (r - s) (tsub_le_iff_left.2 hr)
      rw [add_tsub_cancel_of_le h1] at hh
      linarith
    · have h2 := (h.mem_iff s).1 hs r h1
      have h3 := ht 0 zero_le
      rw [add_zero] at h3
      linarith

#print axioms Good.shift
end CriticalFK.P32.RecordPath
