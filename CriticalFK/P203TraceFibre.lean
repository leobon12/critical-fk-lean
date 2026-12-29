import CriticalFK.P203Directions
import CriticalFK.P203FairWeights
import IGBlueprint.Lib.N22_1FiberUniqueRead

/-! A conditional descendant probability that is constant on unsigned
layer fibres has a measurable unsigned reader. No measurability of a
random-domain GFF selector is presumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

def traceCode (A : Layer) : ℕ → Bool := P201.cw (P201.cotr A)

theorem measurable_traceCode : Measurable traceCode :=
  P201.meas_cw.comp P201.meas_cotr

theorem traceCode_eq_iff (A B : Layer) : traceCode A = traceCode B ↔ A.trace = B.trace := by
  constructor
  · intro h
    have he := congrArg (fun w => (points (P201.dw w))ᶜ) h
    simp only [traceCode, P201.dw_cw] at he
    change A.traceᶜᶜ = B.traceᶜᶜ at he
    simpa only [compl_compl] using he
  · intro h
    have hc : P201.cotr A = P201.cotr B := by
      apply TopologicalSpace.Opens.ext
      change A.traceᶜ = B.traceᶜ
      rw [h]
    exact congrArg P201.cw hc

theorem signedRootCoupling_layer (U : Window) (c : ℝ)
    (hm : Measurable (rootLayer U c)) :
    (signedRootCoupling U c).map Prod.snd = S43.signedLayerLaw U c := by
  have hg : Measurable (fun h : Fld U => (h, rootLayer U c h)) :=
    measurable_id.prodMk hm
  rw [signedRootCoupling, Measure.map_map measurable_snd hg]
  rfl

theorem layer_field_event {U : Window} {c : ℝ}
    (hm : Measurable (rootLayer U c))
    [IsFiniteMeasure (signedRootCoupling U c)]
    {B : Set Layer} (hB : MeasurableSet B)
    {D : Set (Fld U)} (hD : MeasurableSet D) :
    gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧ h ∈ D} =
      ∫⁻ A in B, P202.fibre U (signedRootCoupling U c) A D ∂S43.signedLayerLaw U c := by
  letI : IsFiniteMeasure (S43.signedLayerLaw U c) := by
    rw [← signedRootCoupling_layer U c hm]
    infer_instance
  have hg : Measurable (fun h : Fld U => (h, rootLayer U c h)) :=
    measurable_id.prodMk hm
  have hs : (signedRootCoupling U c).map Prod.swap =
      (gffLaw U (fun _ => c)).map (fun h => (rootLayer U c h, h)) := by
    rw [signedRootCoupling, Measure.map_map measurable_swap hg]
    rfl
  have hgm : Measurable (fun h : Fld U => (rootLayer U c h, h)) :=
    hm.prodMk measurable_id
  have he := congrArg (fun m : Measure (Layer × Fld U) => m (B ×ˢ D))
    (P202.fibre_joint (P := signedRootCoupling U c))
  rw [signedRootCoupling_layer U c hm, Measure.compProd_apply_prod hB hD,
    hs, Measure.map_apply hgm (hB.prod hD)] at he
  exact he.symm

theorem trace_fibre_weight (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
    {Y : Type} [MeasurableSpace Y]
    (X : Fld U → Y) (hX : Measurable X)
    {B : Set Layer} (hB : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    {G : Set (Fld U)} (hG : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ G)
    (hconst : ∀ h ∈ G, ∀ k ∈ G, (rootLayer U c h).trace = (rootLayer U c k).trace →
      rootLayer U c h ∈ B →
      letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map X =
        (P202.fibre U (signedRootCoupling U c) (rootLayer U c k)).map X)
    {D : Set Y} (hD : MeasurableSet D) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∃ w : (ℕ → Bool) → ℝ≥0∞, Measurable w ∧
      ∀ᵐ A ∂S43.signedLayerLaw U c, A ∈ B →
        w (traceCode A) = P202.fibre U (signedRootCoupling U c) A (X ⁻¹' D) := by
  letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let f : Layer → ℝ≥0∞ := fun A => P202.fibre U (signedRootCoupling U c) A (X ⁻¹' D)
  have hf : Measurable f := Kernel.measurable_coe _ (hX hD)
  have hm := measurable_rootLayer hF.1 U c
  have ho := measurable_traceCode.comp hm
  have hv : Measurable (fun h => B.indicator f (rootLayer U c h)) :=
    (hf.indicator hB).comp hm
  obtain ⟨_, w, hw, he⟩ := Lib.N22_1.recovers_of_conull_fiber_unique ho hv hG
    (fun h hh k hk htr => by
      have ht := (traceCode_eq_iff _ _).1 htr
      by_cases hb : rootLayer U c h ∈ B
      · have hbk := (hBt _ _ ht).1 hb
        rw [indicator_of_mem hb, indicator_of_mem hbk]
        have hh := congrArg (fun m : Measure Y => m D) (hconst h hh k hk ht hb)
        simpa only [Measure.map_apply hX hD] using hh
      · rw [indicator_of_notMem hb,
          indicator_of_notMem (fun hk => hb ((hBt _ _ ht).2 hk))])
  refine ⟨w, hw, ?_⟩
  have hmν : S43.signedLayerLaw U c = (gffLaw U (fun _ => c)).map (rootLayer U c) := rfl
  rw [hmν]
  apply (ae_map_iff hm.aemeasurable
    (hB.imp (measurableSet_eq_fun (hw.comp measurable_traceCode) hf))).2
  filter_upwards [he] with h hh hb
  exact hh.trans (indicator_of_mem hb f)

end CriticalFK.P203
