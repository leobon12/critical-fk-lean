import CriticalFK.P25Lay
import CriticalFK.P25Rg
import CriticalFK.P223Standard
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! P25, existence: the random layer is Borel; almost sure statements pass to image laws. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- An almost sure statement about the values of a Borel map is an almost sure statement for the
image law, also when it is not a Borel property. -/
theorem ae_map_of_ae {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] {Q : Measure Ω} [IsFiniteMeasure Q] {f : Ω → E} (hf : Measurable f)
    {p : E → Prop} (h : ∀ᵐ q ∂Q, p (f q)) : ∀ᵐ e ∂Q.map f, p e := by
  letI := upgradeStandardBorel E
  have h0 : Q {q | ¬ p (f q)} = 0 := h
  set G : Set Ω := (toMeasurable Q {q | ¬ p (f q)})ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : Q Gᶜ = 0 := by rw [hG, compl_compl, measure_toMeasurable]; exact h0
  have hGp : ∀ q ∈ G, p (f q) := fun q hq => by
    by_contra hn; exact hq (subset_toMeasurable _ _ hn)
  have hA : AnalyticSet (f '' G) := hGm.analyticSet_image hf
  have hN : NullMeasurableSet (f '' G) (Q.map f) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA _
  have h1 : Q.map f (f '' G)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hN.compl]
    exact measure_mono_null (fun q hq hq' => hq ⟨q, hq', rfl⟩) hG0
  refine measure_mono_null (fun e he => ?_) h1
  rintro ⟨q, hq, rfl⟩
  exact he (hGp q hq)

theorem measurable_toLayer {Ω : Type} [MeasurableSpace Ω] {L : Ω → Layer}
    (h1 : ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | ((L ω).trace ∩ O).Nonempty})
    (h2 : Measurable fun ω => (L ω).label) : Measurable L := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap L (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  refine sup_le ?_ (measurable_iff_comap_le.1 h2)
  rw [← measurable_iff_comap_le]
  refine @measurable_generateFrom _ _ _ _ _ ?_
  rintro _ ⟨O, hO, rfl⟩
  exact h1 O hO

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
include hφ

theorem Rgn.meas_hit (hR : Rgn P a b D m) {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {ω | ((mkC U φ (D ω)).trace ∩ O).Nonempty} := by
  have ht : ∀ ω, (mkC U φ (D ω)).trace = closure (points U) \ φ '' D ω := fun ω =>
    mkL_trace hφ (hR.op ω) (hR.sub ω) (m := m ω) (c := 0)
  by_cases hs : closure (points U) ∩ O ⊆ points U
  · set W := H ∩ φ ⁻¹' (points U ∩ O) with hW
    have hWo : IsOpen W := hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
      (U.isOpen.inter hO)
    obtain ⟨F, hFc, hFW, hFu, -⟩ := hWo.exists_iUnion_isClosed
    have e : {ω | ((mkC U φ (D ω)).trace ∩ O).Nonempty}ᶜ =
        ⋂ n, ⋂ k : ℕ, {ω | F n ∩ closedBall 0 k ⊆ D ω} := by
      ext ω
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h n k x hx
        have hx' := hFW n hx.1
        by_contra hxD
        refine h ⟨φ x, ?_, hx'.2.2⟩
        rw [ht]
        refine ⟨subset_closure hx'.2.1, ?_⟩
        rintro ⟨y, hy, e⟩
        exact hxD (hφ.2.injOn (hR.sub ω hy) hx'.1 e ▸ hy)
      · rintro h ⟨y, hy, hyO⟩
        rw [ht] at hy
        have hyU := hs ⟨hy.1, hyO⟩
        obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn hyU
        have hxW : x ∈ ⋃ n, F n := by rw [hFu]; exact ⟨hx, hyU, hyO⟩
        obtain ⟨n, hn⟩ := mem_iUnion.1 hxW
        obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
        exact hy.2 ⟨x, h n k ⟨hn, by rw [mem_closedBall, dist_zero_right]; exact hk⟩, rfl⟩
    rw [← MeasurableSet.compl_iff, e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => hR.comp _
      ((isCompact_closedBall 0 (k : ℝ)).inter_left (hFc n))
  · obtain ⟨y, hy, hyU⟩ := not_subset.1 hs
    have e : {ω | ((mkC U φ (D ω)).trace ∩ O).Nonempty} = univ := by
      refine eq_univ_of_forall fun ω => ⟨y, ?_, hy.2⟩
      rw [ht]
      exact ⟨hy.1, fun h => hyU (img_sub hφ (hR.op ω) (hR.sub ω) h)⟩
    rw [e]; exact MeasurableSet.univ

/-- **The random layer is Borel.** -/
theorem Rgn.measL (hR : Rgn P a b D m) (c : ℝ) : Measurable fun ω => mkL U φ c (D ω) (m ω) := by
  have h0 : Measurable fun ω => mkC U φ (D ω) :=
    measurable_toLayer (fun O hO => hR.meas_hit hφ hO) measurable_const
  refine measurable_toLayer (fun O hO => hR.meas_hit hφ hO) (measurable_pi_iff.2 fun n => ?_)
  refine Measurable.ite ?_ ((hR.mm.comp (measurable_id.prodMk measurable_const)).const_add c)
    measurable_const
  exact (measurable_const.prodMk h0) (P202.measurableSet_cellIndex n)

end
end CriticalFK.P25
