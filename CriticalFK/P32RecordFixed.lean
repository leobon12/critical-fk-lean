import CriticalFK.P32RecordPath

/-! A deterministic positive time is almost surely not a record. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1B RecordPath CauchyRegularity
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma not_record_at (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, t ∉ infSet (path X ω) := by
  obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ t)
  let A : Set (ℝ≥0 → ℝ) := {z | ∀ v ∈ C, 0 ≤ z v}
  have mA : MeasurableSet A := by
    have he : A = ⋂ v ∈ C, {z : ℝ≥0 → ℝ | 0 ≤ z v} := by ext z; simp [A]
    rw [he]
    exact .biInter hC.count fun v _ => measurableSet_le measurable_const (measurable_pi_apply v)
  have hneg : IsLevy (fun r ω => -X r ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  have hmn := fun r => (hm r).neg
  have h0 : ∀ᵐ ω ∂P, (fun r => -X (min r t) ω) ∉ A := by
    filter_upwards [hneg.cadlag, ae_falls hneg hmn (fun r => neg_law (hLaw r))]
      with ω hx hh hmem
    obtain ⟨s, hs, hv⟩ := hh t ht
    obtain ⟨r, hr, -, hrt, h4⟩ := hC.right hC.top hs
      ((continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)).tendsto.eventually (gt_mem_nhds hv))
    have hh := hmem r hr
    simp only [min_eq_left hrt] at hh
    exact (not_lt_of_ge hh) h4
  have hd := (reversal hmn hneg t).symm.ae_mem_snd mA.compl h0
  have h1 : ∀ᵐ ω ∂P, (fun r => X (t - r) ω - X t ω) ∉ A := by
    simpa only [Pi.neg_apply, neg_sub_neg, mem_compl_iff] using hd
  filter_upwards [hX.cadlag, h1] with ω hx hh hmem
  exact hh fun v hv => sub_nonneg.2 ((mem_infSet_iff hx t).1 hmem _ tsub_le_self)

#print axioms not_record_at
end CriticalFK.P32.CauchyRecords
