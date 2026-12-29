import CriticalFK.P32JumpCode

/-! No jump starts from a past minimum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRegularity
open MoT.Lev MoT.S32L1B RecordCodes
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma no_jump_from_minimum (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, 0 < r → ∀ L : ℝ,
      Tendsto (path X ω) (𝓝[<] r) (𝓝 L) → X r ω ≠ L → ∃ w < r, X w ω < L := by
  have hneg : IsLevy (fun t ω => -X t ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  have hmn := fun t => (hm t).neg
  have hn := oscillates_after_jumps hneg hmn (fun t => neg_law (hLaw t))
  have key : ∀ T k : ℕ, ∀ᵐ ω ∂P, ∀ r ≤ (T : ℝ≥0), dl k < r → ∀ L : ℝ,
      Tendsto (path X ω) (𝓝[<] r) (𝓝 L) → (dl k : ℝ) < |X r ω - L| →
      ∃ w < r, X w ω < L := by
    intro T k
    obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ (T : ℝ≥0))
    have mA : MeasurableSet (⋂ n, jumpMinimum C T (dl k) (dl k) n) :=
      .iInter fun n => measurableSet_jumpMinimum hC.count _ _ _ _
    have h0 : ∀ᵐ ω ∂P, (fun r => -X (min r T) ω) ∉ ⋂ n, jumpMinimum C T (dl k) (dl k) n := by
      filter_upwards [hneg.cadlag, hn] with ω hx hh hmem
      obtain ⟨n, hno⟩ := not_jumpMinimum hC (dl_pos k) (NNReal.coe_pos.2 (dl_pos k)) hx
        (fun r hr ε hε => (hh r hr ε hε).1)
      exact hno (mem_iInter.1 hmem n)
    have hd := (reversal hmn hneg T).symm.ae_mem_snd mA.compl h0
    have h1 : ∀ᵐ ω ∂P, (fun r => X (T - r) ω - X T ω) ∉ ⋂ n, jumpMinimum C T (dl k) (dl k) n := by
      simpa only [Pi.neg_apply, neg_sub_neg, mem_compl_iff] using hd
    filter_upwards [hX.cadlag, h1] with ω hx hh r hr hkr L hl hj
    by_contra hno
    push Not at hno
    exact hh (mem_iInter.2 fun n => reversed_jumpMinimum hC hx hr hkr hl hj hno n)
  filter_upwards [ae_all_iff.2 fun T => ae_all_iff.2 fun k => key T k]
    with ω hh r hr L hl hj
  obtain ⟨T, hT⟩ := exists_nat_ge r
  obtain ⟨k, hk1, hk2⟩ := ((tendsto_dl.eventually (gt_mem_nhds (NNReal.coe_pos.2 hr))).and
    (tendsto_dl.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hj))))).exists
  exact hh T k r hT (NNReal.coe_lt_coe.1 hk1) L hl hk2

lemma after_law (hX : IsLevy X P)
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (d t : ℝ≥0) :
    HasLaw (fun ω => X (d + t) ω - X d ω) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P := by
  have hi := hX.stat d (d + t) le_self_add
  rw [add_tsub_cancel_left] at hi
  exact ⟨hi.aemeasurable_fst, hi.map_eq.trans (hLaw t).map_eq⟩

lemma no_jump_from_local_minimum (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ∀ s r : ℝ≥0, s < r → ∀ L : ℝ,
      Tendsto (path X ω) (𝓝[<] r) (𝓝 L) → X r ω ≠ L →
      ∃ w ∈ Ioo s r, X w ω < L := by
  have hh : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ r : ℝ≥0, 0 < r → ∀ L : ℝ,
      Tendsto (fun u => X (TopologicalSpace.denseSeq ℝ≥0 n + u) ω -
        X (TopologicalSpace.denseSeq ℝ≥0 n) ω) (𝓝[<] r) (𝓝 L) →
      X (TopologicalSpace.denseSeq ℝ≥0 n + r) ω - X (TopologicalSpace.denseSeq ℝ≥0 n) ω ≠ L →
      ∃ w < r, X (TopologicalSpace.denseSeq ℝ≥0 n + w) ω - X (TopologicalSpace.denseSeq ℝ≥0 n) ω < L := by
    intro n
    exact no_jump_from_minimum (F04.Markov.isLevy_after hX _)
      (fun t => (hm _).sub (hm _)) (after_law hX hLaw _)
  filter_upwards [ae_all_iff.2 hh] with ω hh s r hsr L hl hne
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hsr)
  let d := TopologicalSpace.denseSeq ℝ≥0 n
  have hdr : d < r := hn.2
  have hsd : s < d := hn.1
  have he : d + (r - d) = r := add_tsub_cancel_of_le hdr.le
  have ht : Tendsto (fun u => d + u) (𝓝[<] (r - d)) (𝓝[<] r) := by
    have ht' : Tendsto (fun u => d + u) (𝓝[<] (r - d)) (𝓝[<] (d + (r - d))) :=
      tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
    simpa only [he] using ht'
  have hlim : Tendsto (fun u => X (d + u) ω - X d ω) (𝓝[<] (r - d)) (𝓝 (L - X d ω)) :=
    (hl.comp ht).sub_const _
  have hne' : X (d + (r - d)) ω - X d ω ≠ L - X d ω := by
    rw [he]
    exact sub_left_inj.ne.2 hne
  obtain ⟨w, hw, hv⟩ := hh n (r - d) (tsub_pos_iff_lt.2 hdr) (L - X d ω) hlim hne'
  refine ⟨d + w, ⟨hsd.trans_le le_self_add, ?_⟩, (sub_lt_sub_iff_right _).1 hv⟩
  calc d + w < d + (r - d) := (add_lt_add_iff_left d).2 hw
    _ = r := he

#print axioms no_jump_from_minimum
#print axioms no_jump_from_local_minimum
end CriticalFK.P32.CauchyRegularity
