import CriticalFK.P607RawCover
import CriticalFK.P607Marks

/-! P607: the area mark belongs to exactly one disk in the alternating tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 S49 P468 P467 P25

theorem E2_reach_of (c2 : CriticalFK.S41.C2) : CriticalFK.S49.E2_reach := by
  obtain ⟨K,hK,hchar,hsecond,hroot⟩ := raw_coupling
  have hP := cuttingTree_ok.prob
  obtain ⟨B,mB,aB,V,mV,eV⟩ := cover_borel c2
  have htree : ∀ᵐ h ∂S41.D2, ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), TreeOK (h,ψ) :=
    Measure.ae_ae_of_ae_prod (tree_ok c1_holds c2)
  have hB : ∀ᵐ h ∂S41.D2, ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), (h,ψ) ∈ B :=
    Measure.ae_ae_of_ae_prod aB
  apply reach_of_points c2
  filter_upwards [htree,hB] with h ht hb
  intro z hz
  have hreach := cutting_reaches_old_side hz
  rw [← Measure.fst_compProd cuttingTree.P K] at hreach
  have htreeQ : ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, TreeOK (h,q.2) := by
    rw [← hsecond] at ht
    exact ae_of_ae_map measurable_snd.aemeasurable ht
  have hBQ : ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, (h,q.2) ∈ B := by
    rw [← hsecond] at hb
    exact ae_of_ae_map measurable_snd.aemeasurable hb
  have hVQ : ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, ((h,q.2),z) ∈ V := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hreach,
      htreeQ,hBQ,ae_rawLines K hchar hroot h] with q hq htq hbq hrq
    obtain ⟨s,b,k,ν,hν,hzν⟩ := hq
    exact (eV (h,q.2) hbq z).1 (raw_old_cover htq hrq hν hzν)
  have hV : ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), ((h,ψ),z) ∈ V := by
    rw [← hsecond]
    apply (ae_map_iff measurable_snd.aemeasurable _).2 hVQ
    exact mV.preimage ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  filter_upwards [hV,hb] with ψ hψ hbψ
  exact (eV (h,ψ) hbψ z).2 hψ

end CriticalFK.P607
#print axioms CriticalFK.P607.E2_marks_of
#print axioms CriticalFK.P607.E2_reach_of
