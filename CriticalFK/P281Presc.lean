import CriticalFK.P281Chart
import CriticalFK.P110Star

/-! P281, part I: the marks of a disk with a prescribed split are different and different from the point at infinity; integrals against
the prescribed law as functions of the perimeter and the split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41 S04 P110

variable {γ s t : ℝ}

theorem marks_set : MeasurableSet {d : RootedState × ℂ | Marks d.1.2 d.2} := by
  have e : {d : RootedState × ℂ | Marks d.1.2 d.2} = {d | d.1.2 ∈ boundaryCircle} ∩ ({d | d.2 ∈ boundaryCircle} ∩
      ({d | d.1.2 ≠ 1} ∩ ({d | d.2 ≠ 1} ∩ {d | d.1.2 ≠ d.2}))) := by
    ext d
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  have m1 : Measurable fun d : RootedState × ℂ => d.1.2 := measurable_fst.snd
  have m2 : Measurable fun d : RootedState × ℂ => d.2 := measurable_snd
  rw [e]
  exact (m1 P91.measurableSet_circle).inter ((m2 P91.measurableSet_circle).inter ((m1 (measurableSet_singleton _).compl).inter
    ((m2 (measurableSet_singleton _).compl).inter (measurableSet_eq_fun m1 m2).compl)))

/-- The label is different from the root, and equal to 1 for one root only. -/
theorem label_marks (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) {ν : Measure ℂ} (H : CircleLength ν s) :
    ∀ᵐ x ∂lengthProbability ν, Marks x (boundaryLabel ν x t) := by
  have na : ∀ z, ∀ᵐ x ∂lengthProbability ν, x ≠ z := fun z => by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff]; simpa using H.2.2.1 z
  have h1c : (1 : ℂ) ∈ boundaryCircle := show ‖(1 : ℂ)‖ = 1 by simp
  filter_upwards [P91.lengthProbability_circle H, na 1, na (boundaryLabel ν 1 ((s * (1 - t)) / s))] with x hx hx1 hx2
  have hy : boundaryLabel ν x t ∈ boundaryCircle := P91.label_mem ν hx t
  have h1 : P91.cdf ν s x (turn x (boundaryLabel ν x t)) = t := P91.turn_label hs H hx ⟨ht.1.le, ht.2⟩
  refine ⟨hx, hy, hx1, fun e => hx2 ?_, fun e => ?_⟩
  · rw [e] at h1
    refine (P104.label_back hs H (x := x) (y := 1) hx h1c hx1 (a := s * t) (b := s * (1 - t)) ?_ (by ring)).symm
    unfold P91.cdf at h1
    rw [div_eq_iff hs.ne'] at h1
    rw [h1, mul_comm]
  · have h0 : turn x (boundaryLabel ν x t) = 0 := by
      rw [← e]; unfold turn
      have hx0 : x ≠ 0 := by rintro rfl; have : ‖(0 : ℂ)‖ = 1 := hx; simp at this
      rw [div_self hx0]; simp
    rw [h0, P91.cdf_zero] at h1; exact ht.1.ne h1

theorem marks_pre (t : ℝ) : MeasurableSet {p : RootedState | Marks p.2 (boundaryLabel p.1.2.2 p.2 t)} := by
  have h := measurableSet_preimage (P91.measurable_mark t) marks_set
  have e : (fun p : RootedState => (p, boundaryLabel p.1.2.2 p.2 t)) ⁻¹' {d : RootedState × ℂ | Marks d.1.2 d.2} =
      {p : RootedState | Marks p.2 (boundaryLabel p.1.2.2 p.2 t)} := by ext p; exact Iff.rfl
  rw [e] at h; exact h

theorem sampled_marks (hL : S04.L4_4_limit) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ p ∂sampledRootLaw γ s, Marks p.2 (boundaryLabel p.1.2.2 p.2 t) := by
  rw [P91.sampled_eq]
  refine P91.ae_graph (p := fun p : RootedState => Marks p.2 (boundaryLabel p.1.2.2 p.2 t)) (P91.lenOf id measurable_id) (marks_pre t) ?_
  filter_upwards [P101.disk_good hL hγ hs] with d hd
  exact label_marks hs ht hd

theorem presc_marks (hL : S04.L4_4_limit) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ d ∂prescribedTargetLaw γ s t, Marks d.1.2 d.2 := by
  have h := sampled_marks hL hγ hs ht
  unfold prescribedTargetLaw
  rw [ae_map_iff (p := fun d : RootedState × ℂ => Marks d.1.2 d.2) (P91.measurable_mark t).aemeasurable marks_set]
  exact h

/-- The prescribed law, as an integral over the noise and the root. -/
theorem presc_int (γ s t : ℝ) {M : RootedState × ℂ → ℝ≥0∞} (hM : Measurable M) :
    ∫⁻ d, M d ∂prescribedTargetLaw γ s t = ∫⁻ H, ∫⁻ x, M ((diskState γ H, x), boundaryLabel (diskState γ H).2.2 x t)
      ∂lengthProbability (diskState γ H).2.2 ∂stripLaw γ s := by
  have m2 : Measurable fun r : RootedState => M (r, boundaryLabel r.1.2.2 r.2 t) := hM.comp (P91.measurable_mark t)
  have m3 : Measurable fun d : DiskState => ∫⁻ x, M ((d, x), boundaryLabel d.2.2 x t) ∂P91.lenOf id measurable_id d :=
    Measurable.lintegral_kernel_prod_right' m2
  unfold prescribedTargetLaw
  rw [lintegral_map hM (P91.measurable_mark t), P91.sampled_eq,
    Measure.lintegral_bind (P91.measurable_graph _).aemeasurable m2.aemeasurable]
  have e3 : ∀ d : DiskState, ∫⁻ r, M (r, boundaryLabel r.1.2.2 r.2 t) ∂(P91.lenOf id measurable_id d).map (Prod.mk d) =
      ∫⁻ x, M ((d, x), boundaryLabel d.2.2 x t) ∂P91.lenOf id measurable_id d := fun d => lintegral_map m2 measurable_prodMk_left
  rw [lintegral_congr e3, disk_eq, lintegral_map m3 (P101.measurable_diskState γ)]
  rfl

/-- The integrand with all variables: perimeter, split, noise, root. -/
def Mj (γ : ℝ) (M : RootedState × ℂ → ℝ≥0∞) (q : ((ℝ × ℝ) × StripNoise) × ℂ) : ℝ≥0∞ :=
  M ((diskState γ (S04.diskField γ q.1.1.1 q.1.2), q.2), boundaryLabel (diskState γ (S04.diskField γ q.1.1.1 q.1.2)).2.2 q.2 q.1.1.2)

theorem measurable_st (γ : ℝ) : Measurable fun q : (ℝ × ℝ) × StripNoise => diskState γ (S04.diskField γ q.1.1 q.2) := by
  have h2 : Measurable fun q : (ℝ × ℝ) × StripNoise => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
  have e : (fun q : (ℝ × ℝ) × StripNoise => diskState γ (S04.diskField γ q.1.1 q.2)) =
      (fun p : ℝ × StripNoise => diskState γ (S04.diskField γ p.1 p.2)) ∘ fun q : (ℝ × ℝ) × StripNoise => (q.1.1, q.2) := by
    funext q; simp only [Function.comp]
  rw [e]
  exact (P101.measurable_state γ).comp h2

theorem measurable_Mj (γ : ℝ) {M : RootedState × ℂ → ℝ≥0∞} (hM : Measurable M) : Measurable (Mj γ M) := by
  have h1 : Measurable fun q : ((ℝ × ℝ) × StripNoise) × ℂ => diskState γ (S04.diskField γ q.1.1.1 q.1.2) := (measurable_st γ).comp measurable_fst
  exact hM.comp ((h1.prodMk measurable_snd).prodMk
    (P91.measurable_label.comp (h1.snd.snd.prodMk (measurable_snd.prodMk measurable_fst.fst.snd))))

theorem measurable_presc (γ : ℝ) {M : RootedState × ℂ → ℝ≥0∞} (hM : Measurable M) :
    Measurable fun p : ℝ × ℝ => ∫⁻ d, M d ∂prescribedTargetLaw γ p.1 p.2 := by
  let κ := P91.lenOf _ (measurable_st γ)
  have h1 : Measurable fun q : (ℝ × ℝ) × StripNoise => ∫⁻ x, Mj γ M (q, x) ∂κ q :=
    Measurable.lintegral_kernel_prod_right' (measurable_Mj γ hM)
  have h2 : Measurable fun p : ℝ × ℝ => ∫⁻ ω, ∫⁻ x, Mj γ M ((p, ω), x) ∂κ (p, ω) ∂shapeLaw γ := by
    have : SFinite (shapeLaw γ) := by unfold shapeLaw diskTilt; split_ifs <;> infer_instance
    exact h1.lintegral_prod_right'
  refine cast (congrArg Measurable ?_) h2
  funext p
  rw [presc_int γ p.1 p.2 hM]
  unfold stripLaw
  have m3 : Measurable fun H => ∫⁻ x, M ((diskState γ H, x), boundaryLabel (diskState γ H).2.2 x p.2) ∂P91.lenOf _ (P101.measurable_diskState γ) H :=
    Measurable.lintegral_kernel_prod_right' (hM.comp ((P91.measurable_mark p.2).comp
      (((P101.measurable_diskState γ).comp measurable_fst).prodMk measurable_snd)))
  exact (lintegral_map m3 (measurable_field γ p.1)).symm

/-- **Two samples, or one sample and a uniform split.** -/
theorem two_presc (hL : S04.L4_4_limit) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) {M : RootedState × ℂ → ℝ≥0∞} (hM : Measurable M) :
    ∫⁻ H, ∫⁻ x, ∫⁻ y, M ((diskState γ H, x), y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2
      ∂stripLaw γ s = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ d, M d ∂prescribedTargetLaw γ s t := by
  have hP := strip_prob hγ s
  let κ := P91.lenOf _ (P101.measurable_diskState γ)
  have mJ : Measurable fun q : (ℝ × StripField) × ℂ => M ((diskState γ q.1.2, q.2), boundaryLabel (diskState γ q.1.2).2.2 q.2 q.1.1) := by
    have h1 : Measurable fun q : (ℝ × StripField) × ℂ => diskState γ q.1.2 := (P101.measurable_diskState γ).comp measurable_fst.snd
    exact hM.comp ((h1.prodMk measurable_snd).prodMk (P91.measurable_label.comp (h1.snd.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))))
  have mI : Measurable fun q : ℝ × StripField => ∫⁻ x, M ((diskState γ q.2, x), boundaryLabel (diskState γ q.2).2.2 x q.1)
      ∂(κ.comap Prod.snd measurable_snd) q := Measurable.lintegral_kernel_prod_right' mJ
  simp only [presc_int γ s _ hM]
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := stripLaw γ s) (f := fun t H =>
    ∫⁻ x, M ((diskState γ H, x), boundaryLabel (diskState γ H).2.2 x t) ∂lengthProbability (diskState γ H).2.2) mI.aemeasurable]
  refine lintegral_congr_ae ((strip_good hL hγ hs).mono fun H hH => ?_)
  have hp := P91.lengthProbability_prob hs hH
  have m4 : Measurable fun q : ℝ × ℂ => M ((diskState γ H, q.2), boundaryLabel (diskState γ H).2.2 q.2 q.1) :=
    mJ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  show ∫⁻ x, ∫⁻ y, M ((diskState γ H, x), y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2 =
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, M ((diskState γ H, x), boundaryLabel (diskState γ H).2.2 x t) ∂lengthProbability (diskState γ H).2.2
  rw [lintegral_lintegral_swap (f := fun t x => M ((diskState γ H, x), boundaryLabel (diskState γ H).2.2 x t)) m4.aemeasurable]
  refine lintegral_congr_ae ((P91.lengthProbability_circle hH).mono fun x hx => ?_)
  show ∫⁻ y, M ((diskState γ H, x), y) ∂lengthProbability (diskState γ H).2.2 = _
  rw [← P91.map_label hs hH hx, lintegral_map (f := fun y => M ((diskState γ H, x), y)) (hM.comp measurable_prodMk_left) (P91.label_cont hs hH hx).measurable]

end CriticalFK.P281
