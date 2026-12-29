import CriticalFK.P32SpliceLaw

/-! Endpoint conventions under shifts and càdlàg time reversal. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordEndpoints
open MoT.Lev
variable {x y : ℝ≥0 → ℝ} {s t q : ℝ≥0} {m : ℝ}

lemma lower_left (hx : IsCadlag x) (hst : s < t)
    (h : ∀ u ∈ Ioo s t, m ≤ x u) : m ≤ Function.leftLim x t := by
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hx.tendsto_nhdsLT_leftLim t)
  filter_upwards [Ioo_mem_nhdsLT hst] with u hu
  exact h u hu

lemma endpoint_eq_of_left (hx : RecordPath.Good x) (hst : s < t) (pre : Bool)
    (h : ∀ u ∈ Ioo s t, endpoint pre x t ≤ x u) : endpoint pre x t = x t := by
  cases pre
  · rfl
  · change Function.leftLim x t = x t
    by_contra hne
    obtain ⟨u, hu, hh⟩ := hx.noLeftMin s t hst _ (hx.cadlag.tendsto_nhdsLT_leftLim t)
      (fun he => hne he.symm)
    exact (not_lt_of_ge (h u hu)) hh

lemma after_record (hx : RecordPath.Good x) (hsq : s < q) (hqt : q < t) (pre : Bool)
    (h : ∀ u ∈ Ioo s t, endpoint pre x t ≤ x u) :
    t - q ∈ recordTimes (Splice.after q x) ∧
      Splice.after q x (t - q) = endpoint pre x t - x q := by
  have he := endpoint_eq_of_left hx (hsq.trans hqt) pre h
  have heq : q + (t - q) = t := add_tsub_cancel_of_le hqt.le
  refine ⟨subset_closure ?_, by simp only [Splice.after, heq, he]⟩
  intro u hu
  change x (q + (t - q)) - x q ≤ x (q + u) - x q
  rw [heq]
  apply sub_le_sub_right
  have hut : q + u ≤ t := (add_le_add le_rfl hu).trans_eq heq
  rcases hut.eq_or_lt with hh | hh
  · rw [hh]
  · rw [← he]
    exact h _ ⟨hsq.trans_le le_self_add, hh⟩

lemma back_at (hx : IsCadlag x) (hv : t ≤ q) :
    Splice.back q x y t = Function.leftLim x (q - t) - x q + y 0 := by
  rcases hv.eq_or_lt with rfl | hv
  · simp only [Splice.back, MoT.S32L6C.back, tsub_zero, lt_self_iff_false, ite_false, tsub_self]
    rw [leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)]
    ring
  · simp only [Splice.back, MoT.S32L6C.back, tsub_zero, ite_eq_left hv,
      tsub_eq_zero_of_le hv.le]
    ring

lemma back_left (hx : IsCadlag x) (hy : IsCadlag y) (ht : 0 < t) (htq : t ≤ q) :
    Function.leftLim (Splice.back q x y) t = x (q - t) - x q + y 0 := by
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hb := MoT.S32LM.back_left (L := 0) (T := q) hx (by simpa using htq)
  have hl : Tendsto (Splice.back q x y) (𝓝[<] t) (𝓝 (x (q - t) - x q + y 0)) := by
    have hh := (hb.sub_const (x q - x 0)).add_const (y 0)
    have he : (fun u => MoT.S32L6C.back x 0 q u - (x q - x 0) + y 0) =ᶠ[𝓝[<] t]
        Splice.back q x y := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Splice.back, tsub_eq_zero_of_le (hu.le.trans htq)]
    convert hh.congr' he using 1 <;> congr 1 <;> ring
  exact tendsto_nhds_unique ((Splice.back_cadlag hx hy).tendsto_nhdsLT_leftLim t) hl

lemma back_endpoint (hx : IsCadlag x) (hy : IsCadlag y) (hy0 : y 0 = 0)
    (hsq : s < q) (pre : Bool) :
    endpoint (!pre) (Splice.back q x y) (q - s) = endpoint pre x s - x q := by
  have he : q - (q - s) = s := tsub_tsub_cancel_of_le hsq.le
  cases pre
  · change Function.leftLim (Splice.back q x y) (q - s) = x s - x q
    rw [back_left hx hy (tsub_pos_of_lt hsq) tsub_le_self, he, hy0, add_zero]
  · change Splice.back q x y (q - s) = Function.leftLim x s - x q
    rw [back_at hx tsub_le_self, he, hy0, add_zero]

lemma back_record (hx : IsCadlag x) (hy : IsCadlag y) (hy0 : y 0 = 0)
    (hb : RecordPath.Good (Splice.back q x y)) (hsq : s < q) (hqt : q < t) (pre : Bool)
    (h : ∀ u ∈ Ioo s t, endpoint pre x s ≤ x u) :
    q - s ∈ recordTimes (Splice.back q x y) ∧
      Splice.back q x y (q - s) = endpoint pre x s - x q := by
  have hT : 0 < q - s := tsub_pos_of_lt hsq
  have hlower : ∀ v < q - s, endpoint pre x s - x q ≤ Splice.back q x y v := by
    intro v hv
    have hvq : v ≤ q := hv.le.trans tsub_le_self
    have hs : s < q - v := (lt_tsub_iff_left).2 (by
      have := (lt_tsub_iff_left).1 hv
      simpa only [add_comm] using this)
    rw [back_at hx hvq, hy0, add_zero]
    apply sub_le_sub_right
    exact lower_left hx hs (fun u hu => h u ⟨hu.1, hu.2.trans_le (tsub_le_self.trans hqt.le)⟩)
  have hend := back_endpoint hx hy hy0 hsq pre
  have he := endpoint_eq_of_left hb hT (!pre) (fun u hu => by rw [hend]; exact hlower u hu.2)
  have hval : Splice.back q x y (q - s) = endpoint pre x s - x q := he.symm.trans hend
  refine ⟨subset_closure ?_, hval⟩
  intro u hu
  rcases hu.eq_or_lt with rfl | hu
  · exact le_rfl
  · rw [hval]
    exact hlower u hu

lemma height_of_record {z : ℝ≥0 → ℝ} {u : ℝ≥0}
    (hz : RecordPath.Good z) (hu : u ∈ recordTimes z) : -z u ∈ recordHeights z := by
  apply subset_closure
  exact ⟨u, (hz.mem_iff u).1 (hz.recordTimes_eq ▸ hu), rfl⟩

#print axioms after_record
#print axioms back_record
end CriticalFK.P32.RecordEndpoints
