import CriticalFK.P434Return
import CriticalFK.P434Setup
import CriticalFK.P434Kernel
import IGBlueprint.Lib.N8_3FinRst
import MoT.S13R3

/-! P434, part 8: one far mark. The kernel from the reference sample `X` to the line with a far mark: the prefix up to `t` is kept, with the
density, and the future is drawn again; samples whose restarted curve comes back are thrown away. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib InteractingSLE.Girsanov
open IGBlueprint.Lib.N8_3Fin (Reads Big measurableSet_big not_big)

instance : StandardBorelSpace Curve := MoT.S13R3.std_curve

/-- The prefix is kept by an agreement inside a ball. -/
theorem past_agree {a b : Stage} {R : ℝ} {t : ℝ≥0} (hc : N8_3Fin.Cont a) (hl : a.life = ⊤) (hE : a ∉ Big R t)
    (h : N8_2Up.AgreeWithin wBase R a b) : past t a = past t b := by
  have hη := (not_big hc hE).2.1
  have h1 : ∀ r ≤ t, b.W r = a.W r ∧ ∀ s i, i < (wBase.atSide s).length → b.V s i r = a.V s i r := fun r hr => by
    have h2 := h r (by rw [hl]; exact le_top) fun u hu => hη u (hu.trans hr)
    exact ⟨h2.2.2.1, h2.2.2.2.1⟩
  refine Prod.ext (funext fun q => ((h1 _ (min_le_right _ _)).1).symm) (Prod.ext ?_ ?_)
  · exact ((h1 t le_rfl).2 .left 0 (by decide)).symm
  · exact ((h1 t le_rfl).2 .right 0 (by decide)).symm

theorem step_kernel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : Word} (hv : v.ordered) {t : ℝ≥0} {K Δ ε R : ℝ}
    (hbad : ∀ S : Set Past, MeasurableSet S →
      stageLaw 4 v (past t ⁻¹' S ∩ Bad v t K Δ) ≤ ENNReal.ofReal ε * stageLaw 4 v (past t ⁻¹' S))
    {G : Curve → Stage} (hG : Reads 4 v G) {X Y : Ω → Stage} (hX : Measurable X) (hY : Measurable Y) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hXc : ∀ᵐ ω ∂P, N8_3Fin.Cont (X ω) ∧ (X ω).life = ⊤) (hYl : (weight P Z).map Y = stageLaw 4 v)
    (hag : ∀ᵐ ω ∂weight P Z, N8_2Up.AgreeWithin wBase R (X ω) (Y ω)) :
    ∃ g : Kernel Ω Curve, (∀ ω, g ω univ ≤ 1) ∧ (P ⊗ₘ g).map Prod.snd ≤ chordal 4 v ∧
      (∀ᵐ x ∂P ⊗ₘ g, past t (X x.1) = past t (G x.2) ∧ G x.2 ∉ Bad v t K Δ) ∧
      ∀ᵐ ω ∂P, X ω ∉ Big R t → 0 < Z ω → min 1 (ENNReal.ofReal (Z ω)) * (1 - ENNReal.ofReal ε) ≤ g ω univ := by
  classical
  set ν := chordal 4 v with hν
  have hνp : IsProbabilityMeasure ν := StageLaw.isProbabilityMeasure_chordal ord4.1 hv
  set τ : Curve → Past := past t ∘ G with hτ
  have hτm : Measurable τ := (measurable_past t).comp hG.1
  set Bd : Set Curve := G ⁻¹' Bad v t K Δ with hBd
  have hBm : MeasurableSet Bd := hG.1 (measurableSet_bad v t K Δ)
  set κ : Kernel Past Curve := condDistrib id τ ν with hκ
  have hdis : (ν.map τ) ⊗ₘ κ = ν.map (fun c => (τ c, c)) := compProd_map_condDistrib hτm.aemeasurable aemeasurable_id
  have hντ : ν.map τ = (stageLaw 4 v).map (past t) := by rw [hτ, ← Measure.map_map (measurable_past t) hG.1, hG.2.1]
  have hντ' : ν.map τ = (weight P Z).map (past t ∘ Y) := by rw [hντ, ← hYl, Measure.map_map (measurable_past t) hY]
  have hZm : Measurable fun ω => ENNReal.ofReal (Z ω) := hZ.ennreal_ofReal
  have hE : MeasurableSet (X ⁻¹' (Big R t)ᶜ) := hX (measurableSet_big R t).compl
  have hTX : Measurable fun ω => past t (X ω) := (measurable_past t).comp hX
  have hTY : Measurable fun ω => past t (Y ω) := (measurable_past t).comp hY
  have hQP : weight P Z ≪ P := withDensity_absolutelyContinuous _ _
  have hsame : ∀ᵐ ω ∂weight P Z, ω ∈ X ⁻¹' (Big R t)ᶜ → past t (X ω) = past t (Y ω) := by
    filter_upwards [hag, hQP.ae_le hXc] with ω h1 h2 h3
    exact past_agree h2.1 h2.2 h3 h1
  -- the kernel
  set f : Ω → ℝ≥0∞ := (X ⁻¹' (Big R t)ᶜ).indicator fun ω => min 1 (ENNReal.ofReal (Z ω)) with hf
  have hfm : Measurable f := (measurable_const.min hZm).indicator hE
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => (indicator_le_self _ _ ω).trans (min_le_left _ _)
  have hfZ : ∀ ω, f ω ≤ ENNReal.ofReal (Z ω) := fun ω => (indicator_le_self _ _ ω).trans (min_le_right _ _)
  set g : Kernel Ω Curve := ⟨fun ω => f ω • (κ (past t (X ω))).restrict Bdᶜ, by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    exact hfm.mul ((κ.measurable_coe (hB.inter hBm.compl)).comp hTX)⟩ with hg
  have hga : ∀ ω B, MeasurableSet B → g ω B = f ω * κ (past t (X ω)) (B ∩ Bdᶜ) := fun ω B hB => by
    show (f ω • (κ (past t (X ω))).restrict Bdᶜ) B = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
  have hg1 : ∀ ω, g ω univ ≤ 1 := fun ω => by
    rw [hga ω _ MeasurableSet.univ]
    exact (mul_le_mul' (hf1 ω) prob_le_one).trans (by rw [mul_one])
  have : IsFiniteKernel g := ⟨1, ENNReal.one_lt_top, hg1⟩
  -- the comparison
  have hpair : Measurable fun x : Ω × Curve => (past t (X x.1), x.2) := (hTX.comp measurable_fst).prodMk measurable_snd
  have hτp : Measurable fun c => (τ c, c) := hτm.prodMk measurable_id
  have hcmp : (P ⊗ₘ g).map (fun x => (past t (X x.1), x.2)) ≤ (ν.restrict Bdᶜ).map fun c => (τ c, c) := by
    refine Measure.le_iff.2 fun B hB => ?_
    have hC : MeasurableSet (B ∩ Prod.snd ⁻¹' Bdᶜ) := hB.inter (measurable_snd hBm.compl)
    set Φ : Past → ℝ≥0∞ := fun d => κ d (Prod.mk d ⁻¹' (B ∩ Prod.snd ⁻¹' Bdᶜ)) with hΦ
    have hΦm : Measurable Φ := Kernel.measurable_kernel_prodMk_left hC
    calc (P ⊗ₘ g).map (fun x => (past t (X x.1), x.2)) B
        = ∫⁻ ω, f ω * Φ (past t (X ω)) ∂P := by
          rw [Measure.map_apply hpair hB, Measure.compProd_apply (hpair hB)]
          refine lintegral_congr fun ω => ?_
          rw [hga ω _ (measurable_prodMk_left (hpair hB))]
          rfl
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Z ω) * (X ⁻¹' (Big R t)ᶜ).indicator (fun ω => Φ (past t (X ω))) ω ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : ω ∈ X ⁻¹' (Big R t)ᶜ
          · rw [indicator_of_mem h]; exact mul_le_mul_left (hfZ ω) _
          · simp only [hf, indicator_of_notMem h, zero_mul]; exact zero_le
      _ = ∫⁻ ω, (X ⁻¹' (Big R t)ᶜ).indicator (fun ω => Φ (past t (X ω))) ω ∂weight P Z :=
          (lintegral_withDensity_eq_lintegral_mul _ hZm ((hΦm.comp hTX).indicator hE)).symm
      _ ≤ ∫⁻ ω, Φ (past t (Y ω)) ∂weight P Z := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsame] with ω h1
          by_cases h : ω ∈ X ⁻¹' (Big R t)ᶜ
          · rw [indicator_of_mem h, h1 h]
          · rw [indicator_of_notMem h]; exact zero_le
      _ = ∫⁻ d, Φ d ∂ν.map τ := by rw [hντ', lintegral_map hΦm ((measurable_past t).comp hY)]; rfl
      _ = (ν.map τ ⊗ₘ κ) (B ∩ Prod.snd ⁻¹' Bdᶜ) := (Measure.compProd_apply hC).symm
      _ = (ν.restrict Bdᶜ).map (fun c => (τ c, c)) B := by
          rw [hdis, Measure.map_apply hτp hC, Measure.map_apply hτp hB, Measure.restrict_apply (hτp hB)]; rfl
  refine ⟨g, hg1, ?_, ?_, ?_⟩
  · have h1 := Measure.map_mono hcmp (measurable_snd (α := Past) (β := Curve))
    rw [Measure.map_map measurable_snd hpair, Measure.map_map measurable_snd hτp] at h1
    refine le_trans h1 ?_
    show (ν.restrict Bdᶜ).map id ≤ ν
    rw [Measure.map_id]; exact Measure.restrict_le_self
  · have h1 : ∀ᵐ y ∂(ν.restrict Bdᶜ).map fun c => (τ c, c), y.1 = τ y.2 ∧ y.2 ∉ Bd := by
      refine (ae_map_iff hτp.aemeasurable ((measurableSet_eq_fun measurable_fst (hτm.comp measurable_snd)).inter (measurable_snd hBm.compl))).2 ?_
      filter_upwards [ae_restrict_mem hBm.compl] with c hc using ⟨rfl, hc⟩
    exact ae_of_ae_map hpair.aemeasurable ((Measure.absolutelyContinuous_of_le hcmp).ae_le h1)
  · have hsm : ∀ᵐ d ∂ν.map τ, κ d Bd ≤ ENNReal.ofReal ε := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (κ.measurable_coe hBm) fun S hS _ => ?_
      rw [setLIntegral_const]
      have e1 : ∫⁻ d in S, κ d Bd ∂ν.map τ = ν (τ ⁻¹' S ∩ Bd) := by
        rw [← Measure.compProd_apply_prod hS hBm, hdis, Measure.map_apply hτp (hS.prod hBm)]; rfl
      rw [e1, hντ, Measure.map_apply (measurable_past t) hS]
      refine le_trans (le_of_eq ?_) (hbad S hS)
      rw [← hG.2.1, Measure.map_apply hG.1 (((measurable_past t) hS).inter (measurableSet_bad v t K Δ))]; rfl
    rw [hντ'] at hsm
    have h2 := (ae_withDensity_iff hZm).1 ((ae_of_ae_map hTY.aemeasurable hsm).and hsame)
    filter_upwards [h2] with ω h3 h4 h5
    obtain ⟨h6, h7⟩ := h3 (ENNReal.ofReal_pos.2 h5).ne'
    rw [← h7 h4] at h6
    rw [hga ω _ MeasurableSet.univ, univ_inter, hf, indicator_of_mem (show ω ∈ X ⁻¹' (Big R t)ᶜ from h4)]
    refine mul_le_mul_right ?_ _
    rw [prob_compl_eq_one_sub hBm]
    exact tsub_le_tsub_left h6 _

end CriticalFK.P434
