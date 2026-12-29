import CriticalFK.P1186Record
import CriticalFK.P201Dir

/-! P1186, part 4: the complement of a recorded cell, on a recorded event and
with the field revealed off the event, is a local set of the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P1186
open S10 P25

/-- The closed set removed from the parent. -/
def cutSet {Ω : Type} (G : Set Ω) (W : Ω → Window) (ω : Ω) : Set ℂ :=
  if ω ∈ G then (points (W ω))ᶜ else univ

theorem cutSet_closed {Ω : Type} (G : Set Ω) (W : Ω → Window) (ω : Ω) :
    IsClosed (cutSet G W ω) := by
  unfold cutSet
  split_ifs
  · exact (W ω).isOpen.isClosed_compl
  · exact isClosed_univ

variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))

/-- The parent and the cell read in the chart. -/
theorem cutSet_compl {Ω : Type} {G : Set Ω} {W : Ω → Window} {ω : Ω} (hω : ω ∈ G)
    (hW : W ω ≤ U) : points U \ cutSet G W ω = points (W ω) := by
  rw [cutSet, ite_eq_left hω]
  ext z
  change (z ∈ points U ∧ ¬ ¬ z ∈ points (W ω)) ↔ _
  rw [not_not]
  exact ⟨fun h => h.2, fun h => ⟨hW h, h⟩⟩

include hφ in
theorem measurable_setH_window :
    Measurable[_, hittingSigma] fun V : Window => setH φ (points V)ᶜ := by
  refine @measurable_generateFrom Window (Set ℂ) _ _ _ ?_
  rintro _ ⟨O, hO, hOH, rfl⟩
  have e : (fun V : Window => setH φ (points V)ᶜ) ⁻¹' {S | (S ∩ O).Nonempty} =
      {V : Window | φ '' O ⊆ points V}ᶜ := by
    ext V
    change (setH φ (points V)ᶜ ∩ O).Nonempty ↔ _
    rw [setH_hit hφ hOH, inter_comm, ← sdiff_eq, sdiff_nonempty]
    rfl
  rw [e]
  exact (Lib.N2_3.measurableSet_window_sub (image_open hφ hO hOH)).compl

include hφ in
theorem measurable_fieldH (c : ℝ) : Measurable (fieldH hφ c) := by
  refine measurable_distOn_iff.2 fun ψ => ?_
  simp only [fieldH_apply]
  exact (measurable_distOn_apply _).sub_const _

variable {Ω : Type} {𝓛 𝓙 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem measurable_green_chart {T : Ω → Set ℂ} (hT : ∀ ω, IsClosed (T ω))
    (hA : Measurable[𝓛, hittingSigma] fun ω => setH φ (T ω)) (ψ : HTest) :
    Measurable[𝓛] fun ω =>
      greenCov (points U \ T ω) (confPushTest hφ ψ) (confPushTest hφ ψ) := by
  simp only [greenCov_chart hφ _ (hT _)]
  exact InteractingSLE.LocalExt.measurable_zeroGFFTestCov_compl_random hA
    (fun ω => setH_open hφ (hT ω)) (fun _ => measurable_const) fun _ => measurable_const

theorem lset_cell [IsProbabilityMeasure P] (hU : S43.BoundedDisk U) (hJ : 𝓙 ≤ mΩ) {c : ℝ}
    {h : Ω → Fld U} (hm : Measurable h) {G : Set Ω} (hG : MeasurableSet[𝓙] G)
    {g : Ω → Fld U} (hg : Measurable[𝓙] g) {W : Ω → Window} (hW : Measurable[𝓙] W)
    (hc : ∀ E, MeasurableSet[𝓙] E → E ⊆ G → ∀ θ : Test U,
      ∫ ω in E, cis (h ω θ) ∂P = ∫ ω in E, charGaussian (g ω θ) (greenCov (points (W ω)) θ θ) ∂P)
    {e : Ω → ℝ}
    (ha : ∀ᵐ ω ∂P, ω ∈ G → W ω ≤ U ∧ S43.BoundedDisk (W ω) ∧
      ∀ θ : Test U, tsupport θ ⊆ points (W ω) → g ω θ = ∫ z, e ω * θ z) :
    LSet (revealOff 𝓙 G hG) P (fun ω => fieldH hφ c (h ω)) (fun ω => setH φ (cutSet G W ω))
      (fun ω => fieldH hφ c (if ω ∈ G then g ω else h ω)) fun ω _ => e ω - c := by
  have hle := revealOff_le (mΩ := mΩ) hG
  have hAm : Measurable[revealOff 𝓙 G hG, hittingSigma] fun ω => setH φ (cutSet G W ω) := by
    have := measurable_revealOff (mβ := hittingSigma) (k := fun _ => setH φ univ) hJ hG
      ((measurable_setH_window hφ).comp hW) (@measurable_const _ _ hittingSigma _ _)
    convert this using 2 with ω
    unfold cutSet
    split_ifs <;> rfl
  have hgm : Measurable[revealOff 𝓙 G hG] fun ω => if ω ∈ G then g ω else h ω :=
    measurable_revealOff hJ hG hg hm
  have hgB := (measurable_fieldH hφ c).comp hgm
  refine ⟨hle, hAm, fun ω => setH_open hφ (cutSet_closed G W ω), hgB, ?_,
    ae_of_all _ fun ω y _ => InnerProductSpace.harmonicAt_const _, ?_, ?_⟩
  · refine condLaw_of_characters hφ hle hm hgB (cutSet_closed G W) hAm fun E hE ψ => ?_
    set θ := confPushTest hφ ψ with hθ
    have hE' : MeasurableSet[mΩ] E := hE.1
    have hG' : MeasurableSet[mΩ] G := hJ _ hG
    have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
      unfold charGaussian; fun_prop
    have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
    have hi : ∀ {u : Ω → ℂ}, Measurable[mΩ] u → (∀ ω, ‖u ω‖ ≤ 1) → Integrable u P :=
      fun hu hb => (integrable_const (1 : ℝ)).mono' hu.aestronglyMeasurable (ae_of_all _ hb)
    have hval : ∀ ω, (∫ z, c * θ z) + (fieldH hφ c ∘ fun ω => if ω ∈ G then g ω else h ω) ω ψ =
        (if ω ∈ G then g ω else h ω) θ := fun ω => by
      rw [Function.comp_apply, fieldH_apply]; ring
    simp only [hval]
    have i1 : Integrable (fun ω => cis (h ω θ)) P :=
      hi (Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply θ).comp hm))
        fun ω => hcis _
    have i2 : Integrable (fun ω => charGaussian ((if ω ∈ G then g ω else h ω) θ)
        (greenCov (points U \ cutSet G W ω) θ θ)) P := by
      refine hi (hcc.measurable.comp (((measurable_distOn_apply θ).comp
        (hgm.mono hle le_rfl)).prodMk
        ((measurable_green_chart hφ (cutSet_closed G W) hAm ψ).mono hle le_rfl))) fun ω => ?_
      refine P202.norm_charGaussian_le _ ?_
      rw [hθ, greenCov_chart hφ _ (cutSet_closed G W ω)]
      exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
        (setH_open hφ (cutSet_closed G W ω)).2 sdiff_subset ψ
    rw [← integral_inter_add_sdiff hG' i1.integrableOn,
      ← integral_inter_add_sdiff hG' i2.integrableOn]
    congr 1
    · rw [hc _ hE.2 inter_subset_right θ]
      refine setIntegral_congr_ae (hE'.inter hG') (ha.mono fun ω hω h1 => ?_)
      rw [ite_eq_left h1.2, cutSet_compl h1.2 (hω h1.2).1]
    · refine setIntegral_congr_fun (hE'.diff hG') fun ω h1 => ?_
      have h0 : points U \ cutSet G W ω = ∅ := by
        rw [cutSet, ite_eq_right h1.2, sdiff_univ]
      simp only [ite_eq_right h1.2, h0, InteractingSLE.Sec5.Aux61OldB.zeroGFFTestCov_empty]
      simp only [cis, charGaussian]
      congr 1; push_cast; ring
  · filter_upwards [ha] with ω hω ψ hψ
    by_cases h1 : ω ∈ G
    · have hs : tsupport (confPushTest hφ ψ : ℂ → ℝ) ⊆ points (W ω) := by
        refine (InteractingSLE.WangWu.tsupport_confPushTest_subset hφ ψ).trans ?_
        rintro _ ⟨z, hz, rfl⟩
        have : z ∈ H \ setH φ (cutSet G W ω) := hψ hz
        rw [setH_compl hφ, cutSet_compl h1 (hω h1).1] at this
        exact this.2
      rw [ite_eq_left h1, fieldH_apply, (hω h1).2.2 _ hs]
      have hi : ∀ a : ℝ, ∫ z, a * confPushTest hφ ψ z = ∫ z, a * ψ z := fun a =>
        integral_mul_confPushTest hφ ψ (fun _ => a)
      rw [hi, hi]
      simp only [integral_const_mul]
      ring
    · have h0 : ψ = 0 := by
        ext z
        by_contra hz
        have : z ∈ H \ setH φ (cutSet G W ω) := hψ (subset_tsupport _ hz)
        rw [setH_compl hφ, cutSet, ite_eq_right h1, sdiff_univ] at this
        exact this.2
      simp [h0]
  · filter_upwards [ha] with ω hω y hy
    by_cases h1 : ω ∈ G
    · refine setH_cells hφ hU.2 (cutSet_closed G W ω) ?_ y hy
      rw [cutSet, ite_eq_left h1, union_eq_self_of_subset_right
        (compl_subset_compl.2 (hω h1).1 : (points U)ᶜ ⊆ (points (W ω))ᶜ)]
      exact (P201.dirichlet_iff1.1 (hω h1).2.1).2.2
    · exact absurd hy.2 (fun hh => hh ⟨hy.1, by rw [cutSet, ite_eq_right h1]; trivial⟩)

include hφ in
/-- A connected cell is one component in the chart. -/
theorem cell_component {T : Set ℂ} {W : Window} (hWU : W ≤ U) (hWc : IsPreconnected (points W))
    (hT : points U \ T = points W) {z : ℂ} (hz : z ∈ H) (hzW : φ z ∈ points W) :
    points W ⊆ φ '' connectedComponentIn (H \ setH φ T) z := by
  have hd := (ig_diff hφ).continuousOn.mono hWU
  have hs : ig φ '' points W ⊆ H \ setH φ T := by
    rintro _ ⟨w, hw, rfl⟩
    have := ig_right hφ (hWU hw)
    rw [setH_compl hφ, hT]
    exact ⟨this.1, by rw [mem_preimage, this.2]; exact hw⟩
  have h1 := (hWc.image _ hd).subset_connectedComponentIn ⟨φ z, hzW, ig_left hφ hz⟩ hs
  exact fun w hw => ⟨ig φ w, h1 ⟨w, hw, rfl⟩, (ig_right hφ (hWU hw)).2⟩

include hφ in
/-- The components of a union with a cell complement are simply connected. -/
theorem union_cells (hU : S43.BoundedDisk U) {T T' : Set ℂ} (hT : IsClosed T) (hT' : IsClosed T')
    (hc : IsConnected (T ∪ (points U)ᶜ)) (hc' : IsConnected (T' ∪ (points U)ᶜ)) :
    ∀ y ∈ H \ (setH φ T ∪ setH φ T'),
      IsSimplyConnected (connectedComponentIn (H \ (setH φ T ∪ setH φ T')) y) := by
  have e : setH φ T ∪ setH φ T' = setH φ (T ∪ T') := by
    rw [setH, setH, setH, preimage_union, inter_union_distrib_left]
  rw [e]
  refine setH_cells hφ hU.2 (hT.union hT') ?_
  have e2 : (T ∪ T') ∪ (points U)ᶜ = (T ∪ (points U)ᶜ) ∪ (T' ∪ (points U)ᶜ) := by
    ext z; simp; tauto
  rw [e2]
  have hne : (points U)ᶜ.Nonempty := (P201.dirichlet_iff1.1 hU).2.2.nonempty
  obtain ⟨z, hz⟩ := hne
  exact hc.union ⟨z, Or.inr hz, Or.inr hz⟩ hc'

end CriticalFK.P1186
