import CriticalFK.P468PlanCore
import CriticalFK.S44StatementsNest
import CriticalFK.P281Presc
import CriticalFK.P100Outer
import CriticalFK.S44StatementsField
import CriticalFK.P430Int
import CriticalFK.P227RawBranch
import CriticalFK.P101DiskLaw

/-! From every fixed quantum field to the signed samples, by the projection theorem and Fubini. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal NNReal
namespace CriticalFK.P729
open S44 P25 P468 IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

/-- Null measurability along a map which is only almost everywhere measurable. -/
theorem null_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : AEMeasurable f μ) {A : Set Y} (hA : NullMeasurableSet A (μ.map f)) :
    NullMeasurableSet (f ⁻¹' A) μ := by
  obtain ⟨T, hT, mT, he⟩ := hA.exists_measurable_subset_ae_eq
  exact (hf.nullMeasurable mT).congr (ae_of_ae_map hf he)

/-- **Transfer**: a Borel set of full measure over every quantum field gives a witness on the samples. -/
theorem witness_samples (hT : Q13_transport) (hL : Q14_link) {c : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) {Q : Measure (Om × HField)} [IsProbabilityMeasure Q]
    {B : Set (HField × (Om × HField))} (hs : Q.map Prod.snd = zeroLaw) (mB : MeasurableSet B)
    (hB : ∀ φ, ∀ᵐ q ∂Q, (φ, q) ∈ B) :
    ∀ᵐ w ∂S07.signedInputLaw z c, ∃ ω : Om, ((duoOf c w).1, (ω, (duoOf c w).2)) ∈ B := by
  have hP : IsProbabilityMeasure (levelLaw c) := P202.isProbability_gff P227.disc_admissible c
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hD := ((hL c).1 z hz).1
  let π : HField × (Om × HField) → Duo := fun p => (p.1, p.2.2)
  have mπ : Measurable π := measurable_fst.prodMk measurable_snd.snd
  have hJ : IsFiniteMeasure (S05.J 2 z) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    unfold S05.J S04.prescribedTargetLaw
    rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ, preimage_univ]
    exact P101.K_le (Or.inr rfl) _
  have hI : SFinite (S07.signedInputLaw z c) := by unfold S07.signedInputLaw; infer_instance
  have hN : NullMeasurableSet (duoOf c ⁻¹' (π '' B)) (S07.signedInputLaw z c) :=
    null_preimage hD (P100.null_image mπ mB)
  have hm : ∀ᵐ d ∂S05.J 2 z, P110.Marks d.1.2 d.2 :=
    have hs : 0 < S05.total z := add_pos hz.1 hz.2
    P281.presc_marks P430.disk_limit (Or.inr rfl) hs
      ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have h0 : S07.signedInputLaw z c (duoOf c ⁻¹' (π '' B))ᶜ = 0 := by
    unfold S07.signedInputLaw at hN ⊢
    rw [Measure.prod_apply₀ hN.compl]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hm] with d hd
    have h1 := hT.2.1 c d.1.2 d.2 ⟨hd.hx, hd.hb, hd.ne⟩
    set φ : HField := chg 2 hWin (localCoord (S05.parentChart d)) (S05.unitField 2 d.1.1)
    have h2 : ∀ᵐ q ∂Q, (φ, q.2) ∈ π '' B := (hB φ).mono fun q hq => ⟨_, hq, rfl⟩
    have h3 : ∀ᵐ ψ ∂zeroLaw, (φ, ψ) ∈ π '' B := by
      rw [← hs]
      exact (P100.ae_map_any measurable_snd (p := fun ψ => (φ, ψ) ∈ π '' B)).2 h2
    have h4 : (levelLaw c).map (chordField c d.1.2 d.2) = zeroLaw := h1.2
    rw [← h4] at h3
    exact ae_iff.1 (ae_of_ae_map h1.1.aemeasurable h3)
  have h1 : ∀ᵐ w ∂S07.signedInputLaw z c, duoOf c w ∈ π '' B := h0
  filter_upwards [h1] with w hw
  obtain ⟨⟨φ, ω, ψ⟩, hp, he⟩ := hw
  exact ⟨ω, by rw [← he]; exact hp⟩

end CriticalFK.P729
#print axioms CriticalFK.P729.witness_samples
