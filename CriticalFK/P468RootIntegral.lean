import CriticalFK.P468Recenter
import CriticalFK.P468RootLaw
import CriticalFK.P468Marks

/-! P468: the marginal root law, including the marked half-plane chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S04 P91

theorem ae_graph_map {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → X} (hf : Measurable f)
    (κ : Kernel X Y) [IsSFiniteKernel κ] {p : X × Y → Prop}
    (hp : MeasurableSet {q | p q}) (h : ∀ᵐ ω ∂μ, ∀ᵐ y ∂κ (f ω), p (f ω, y)) :
    ∀ᵐ q ∂(μ.map f).bind (fun x => (κ x).map (Prod.mk x)), p q := by
  rw [ae_iff]
  change ((μ.map f).bind fun x => (κ x).map (Prod.mk x)) {q | p q}ᶜ = 0
  rw [graph_apply κ hp.compl, lintegral_map (Kernel.measurable_kernel_prodMk_left hp.compl) hf]
  apply (lintegral_eq_zero_iff (show Measurable fun a =>
    κ (f a) (Prod.mk (f a) ⁻¹' {q | p q}ᶜ) from
      (Kernel.measurable_kernel_prodMk_left hp.compl).comp hf)).2
  exact h

theorem rooted_prescribed_ae {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1)
    (e : Bool) {F : S05.D → ℝ≥0∞} (mF : Measurable F) (hF : S05.RootInvariant 2 F) :
    ∀ᵐ d ∂prescribedTargetLaw 2 s t,
      F (S44.rootedDisk (S41.markedField 2 d) e) = F (d.1.1, if e then d.1.2 else d.2) := by
  have m1 : Measurable fun d : S05.MarkedD => F (S44.rootedDisk (P281.markedVer 2 d) e) :=
    mF.comp ((measurable_rootedDisk e).comp (P281.measurable_markedVer 2))
  have m2 : Measurable fun d : S05.MarkedD => F (d.1.1, if e then d.1.2 else d.2) := by
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact mF.comp (measurable_fst.fst.prodMk (by fun_prop))
  have hp := measurableSet_eq_fun m1 m2
  have hv : ∀ᵐ d ∂prescribedTargetLaw 2 s t,
      F (S44.rootedDisk (P281.markedVer 2 d) e) = F (d.1.1, if e then d.1.2 else d.2) := by
    unfold prescribedTargetLaw
    apply (ae_map_iff (measurable_mark t).aemeasurable hp).2
    rw [sampled_eq, diskLaw, shapeLaw, ite_eq_left rfl]
    apply ae_graph_map ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id))
      (lenOf id measurable_id) ((measurable_mark t) hp)
    have hc : ∀ᵐ ω ∂stripNoiseLaw, CircleLength (diskState 2 (diskField 2 s ω)).2.2 s := by
      have hh := ae_of_ae_map ((P101.measurable_state 2).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
        ((P430.disk_limit s hs).2.1.mono fun d hd => hd.1)
      simpa [shapeLaw] using hh
    filter_upwards [critical_disk_good_area s, critical_disk_good_boundary hs, hc] with ω hA hL hC
    filter_upwards [P281.label_marks hs ht hC] with x hx
    rw [← P281.marked_ver hx]
    exact rooted_marked hA hL hx e hF
  filter_upwards [hv, P281.presc_marks P430.disk_limit (Or.inr rfl) hs ht] with d hd hm
  rwa [P281.marked_ver hm]

theorem critical_rooted_integral (p : ℝ × ℝ) (hp : p ∈ F04.positiveQuadrant)
    (e : Bool) {F : S05.D → ℝ≥0∞} (mF : Measurable F) (hF : S05.RootInvariant 2 F) :
    ∫⁻ d, F (S44.rootedDisk (S41.markedField 2 d) e) ∂S05.J 2 p =
      ∫⁻ d, F d ∂S05.K 2 (p.1 + p.2) := by
  have hs : 0 < p.1 + p.2 := add_pos hp.1 hp.2
  have ht : p.1 / (p.1 + p.2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hp.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hp.2)⟩
  calc
    _ = ∫⁻ d, F (d.1.1, if e then d.1.2 else d.2) ∂S05.J 2 p :=
      lintegral_congr_ae (rooted_prescribed_ae hs ht e mF hF)
    _ = _ := by
      cases e
      · exact J_target_lintegral p hp mF
      · exact J_source_lintegral 2 p mF

#print axioms critical_rooted_integral
end CriticalFK.P468
