import CriticalFK.P157Scale
import CriticalFK.P107Root
import CriticalFK.P101Disk
import MoT.S03S2G

/-! P157: rooted critical disks of a random perimeter, on one explicit space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

theorem ok_ae (h2 : S04.L4_4_limit) {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, P107.Ok d := by
  have h := (h2 s hs).2.1
  rw [show S05.K 2 s = sampledRootLaw 2 s from rfl, P91.sampled_eq]
  refine P91.ae_graph _ P107.measurableSet_ok ?_
  change ∀ᵐ d ∂diskLaw 2 s, _ at h
  filter_upwards [h] with d hd
  obtain ⟨d1, d2, d3, d4, -⟩ := hd
  filter_upwards [P91.lengthProbability_circle d1] with z hz
  refine ⟨⟨hz, ?_, fun h0 => ?_⟩, d1.1⟩
  · refine measure_mono_null (t := (Metric.closedBall (0 : ℂ) 1)ᶜ ∪ boundaryCircle) (fun x hx => ?_)
      (measure_union_null d3 d4)
    rcases (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h) : 1 ≤ ‖x‖).lt_or_eq with h | h
    · exact Or.inl fun h' => absurd (mem_closedBall_zero_iff.1 h') (not_le.2 h)
    · exact Or.inr h.symm
  · have : (d.2.1 : Measure ℂ) = 0 := h0
    rw [this] at d2; simp at d2

lemma fst_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] : Measure.QuasiMeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := by
  refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply measurable_fst hS, Measure.compProd_apply (measurable_fst hS), lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left (measurable_fst hS))]
  have : ∀ᵐ a ∂μ, a ∉ S := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [this] with a ha
  have : Prod.mk a ⁻¹' (Prod.fst ⁻¹' S : Set (α × β)) = ∅ := by ext b; simp [ha]
  rw [this]; simp

abbrev Bas := (ℝ × StripNoise) × ℂ

abbrev st (p : ℝ × StripNoise) : DiskState := diskState 2 (S04.diskField 2 p.1 p.2)

/-- The law: perimeter with law `ν`, shape, root by length. -/
def baseLaw (ν : Measure ℝ) : Measure Bas := (ν.prod (shapeLaw 2)) ⊗ₘ P91.lenOf st measurable_state2

def dk (q : Bas) : S05.D := (st q.1, q.2)

lemma measurable_dk : Measurable dk := (measurable_state2.comp measurable_fst).prodMk measurable_snd

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem base_law (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {S : Set S05.D} (hS : MeasurableSet S) :
    baseLaw ν (dk ⁻¹' S) = ∫⁻ l, S05.K 2 l S ∂ν := by
  have := (P131.data_of h1 h2 (Or.inr rfl) one_pos).shape
  have hm := Kernel.measurable_kernel_prodMk_left (κ := P91.lenOf st measurable_state2) (measurable_dk hS)
  have hm' := Kernel.measurable_kernel_prodMk_left (κ := P91.lenOf (id : DiskState → DiskState) measurable_id) hS
  rw [baseLaw, Measure.compProd_apply (measurable_dk hS), lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun l => ?_
  have ml : Measurable fun ω => diskState 2 (S04.diskField 2 l ω) := by
    have h : Measurable (fun ω : StripNoise => ((l, ω) : ℝ × StripNoise)) := measurable_prodMk_left
    have h2 := measurable_state2.comp h
    simp only [Function.comp_def] at h2
    exact h2
  rw [show S05.K 2 l = sampledRootLaw 2 l from rfl, P91.sampled_eq, P91.graph_apply _ hS, diskLaw,
    lintegral_map hm' ml]
  rfl

theorem base_prob (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hν : ∀ᵐ l ∂ν, 0 < l) :
    IsProbabilityMeasure (baseLaw ν) := by
  refine ⟨?_⟩
  have := base_law (ν := ν) h1 h2 MeasurableSet.univ
  rw [preimage_univ] at this
  rw [this, lintegral_congr_ae (g := fun _ => 1) (hν.mono fun l hl => ?_)]
  · simp
  · have := P101.K_prob h2 (Or.inr rfl) hl
    exact measure_univ

theorem base_ok (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hν : ∀ᵐ l ∂ν, 0 < l) :
    ∀ᵐ q ∂baseLaw ν, P107.Ok (dk q) := by
  rw [ae_iff]
  have := base_law (ν := ν) h1 h2 P107.measurableSet_ok.compl
  change baseLaw ν (dk ⁻¹' {d | P107.Ok d}ᶜ) = 0
  rw [this, lintegral_congr_ae (g := fun _ => 0) (hν.mono fun l hl => ?_)]
  · simp
  · exact ok_ae h2 hl

theorem base_loc (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hν : ∀ᵐ l ∂ν, 0 < l) :
    LocGFF dWin ((baseLaw ν).map fun q => uf q.1.1 q.1.2) := by
  have := (P131.data_of h1 h2 (Or.inr rfl) one_pos).shape
  refine S03S2.loc_mono (loc_mix h1 h2 hν) ?_
  have h := (fst_ac (ν.prod (shapeLaw 2)) (P91.lenOf st measurable_state2)).absolutelyContinuous.map measurable_uf
  rw [Measure.map_map measurable_uf measurable_fst] at h
  exact h

end CriticalFK.P157
