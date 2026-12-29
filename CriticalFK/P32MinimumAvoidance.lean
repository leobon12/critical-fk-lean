import CriticalFK.P32IndependentRecords
import CriticalFK.P32SpliceIndep
import CriticalFK.P32RecordEndpoints

/-! No nontrivial minimum linkage of a symmetric Cauchy path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.MinimumAvoidance
open MoT.Lev Splice RecordEndpoints
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma across_cut (hX : CauchyProcess X P) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < q → q < t → ¬ MinimumLink (path X ω) s t := by
  have hB := hX.back q
  have hA := (hX.after q).fst
  have mf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hp : ∀ᵐ p : Ω × Ω ∂P.prod P, ∀ s t : ℝ≥0,
      s < q → q < t → ¬ MinimumLink (path X p.1) s t := by
    filter_upwards [IndependentRecords.heights hB hA (back_after_indep hX q),
      hB.good, hA.good, mf.quasiMeasurePreserving.ae hX.good,
      ms.quasiMeasurePreserving.ae hX.levy.zero,
      CauchyRegularity.ae_falls hA.levy hA.meas hA.law]
      with p hh hb ha hx hy0 hf s t hsq hqt hlink
    obtain ⟨pre, post, he, hl⟩ := hlink
    have hback := back_record hx.cadlag (hX.cadlag p.2) hy0 hb hsq hqt pre hl
    have hafter := after_record hx hsq hqt post (fun u hu => by rw [← he]; exact hl u hu)
    have heh : -back q (path X p.1) (path X p.2) (q - s) =
        -after q (path X p.1) (t - q) := by rw [hback.2, hafter.2, he]
    have hcommon : -after q (path X p.1) (t - q) ∈
        recordHeights (back q (path X p.1) (path X p.2)) ∩
          recordHeights (after q (path X p.1)) :=
      ⟨heh ▸ height_of_record hb hback.1, height_of_record ha hafter.1⟩
    change recordHeights (back q (path X p.1) (path X p.2)) ∩
      recordHeights (after q (path X p.1)) = {0} at hh
    rw [hh] at hcommon
    change -after q (path X p.1) (t - q) = 0 at hcommon
    obtain ⟨u, hu, hneg⟩ := hf (t - q) (tsub_pos_of_lt hqt)
    have hmin := (ha.mem_iff (t - q)).1 (ha.recordTimes_eq ▸ hafter.1) u hu
    change after q (path X p.1) (t - q) ≤ after q (path X p.1) u at hmin
    change after q (path X p.1) u < 0 at hneg
    linarith
  exact (Measure.ae_ae_of_ae_prod hp).mono fun ω hω => hω.exists.choose_spec

lemma all_intervals (hX : CauchyProcess X P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → ¬ MinimumLink (path X ω) s t := by
  filter_upwards [ae_all_iff.2 (fun n : ℕ => across_cut hX (TopologicalSpace.denseSeq ℝ≥0 n))]
    with ω hω s t hst
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hst)
  exact hω n s t hn.1 hn.2

#print axioms all_intervals
end CriticalFK.P32.MinimumAvoidance
