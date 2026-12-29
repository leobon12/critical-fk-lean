import CriticalFK.P227Ordinary
import CriticalFK.P227Sampled
import CriticalFK.P227ChartLayerAe
import CriticalFK.P226Random

/-! P227: P6.13 for the paths of two slots, at all pairs of tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P]

/-- The presence of a slot is an event up to a null set. -/
theorem present_null (h1 : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hf : S10.U6_1f_measurability) {K : Set ℂ} {U : Window} {p q : Sph}
    (hP : ComparisonLaw d K U p q P) (s n : ℕ) : NullMeasurableSet {b | Present d b s n} P := by
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily hb hh hf
  have hm := P223.meas_prs (d := d) h1.1.2 hh hL (s, n)
  have e : {b | Present d b s n} =ᵐ[P] {b | P223.Prs d L b (s, n)} := by
    filter_upwards [ae_goodB h1 hb hh hP hLg] with b hb
    exact propext (P223.present_iff hb (s, n))
  exact hm.nullMeasurableSet.congr e.symm

/-- **Two sampled paths.** The samples φ, φ' of base and ends avoid the null sets of the slots on the event E. -/
theorem pair_ae {s n s' n' : ℕ} (hP : CallerBirthMarginal d P s n) (hP' : CallerBirthMarginal d P s' n') {Ω : Type} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {E : Set Ω} (hE : NullMeasurableSet E R) {φ φ' : Ω → ComparisonBase × (ℂ × ℂ)}
    (hφ : AEMeasurable φ (R.restrict E)) (hφ' : AEMeasurable φ' (R.restrict E))
    (h0 : ∀ N, MeasurableSet N → slotLaw d P s n N = 0 → ∀ᵐ ω ∂ R, ω ∈ E → φ ω ∉ N)
    (h0' : ∀ N, MeasurableSet N → slotLaw d P s' n' N = 0 → ∀ᵐ ω ∂ R, ω ∈ E → φ' ω ∉ N)
    (hv : ∀ᵐ ω ∂ R, ω ∈ E → ValidQuantumChart d (φ ω).1 s n ∧ Ends (φ ω).2) (hv' : ∀ᵐ ω ∂ R, ω ∈ E → ValidQuantumChart d (φ' ω).1 s' n' ∧ Ends (φ' ω).2)
    (V : Window) : ∀ᵐ ω ∂ R, ω ∈ E → SameInside V (slotData d s n (φ ω)) (slotData d s' n' (φ' ω)) (unitScalar d (φ ω).1 s n) (unitScalar d (φ' ω).1 s' n') →
      ∀ s₁ t u v : ℝ, MatchingInside (slotData d s n (φ ω)).region (slotData d s' n' (φ' ω)).region V (slotData d s n (φ ω)).chart (slotData d s' n' (φ' ω)).chart
        ((slotData d s n (φ ω)).path (unitScalar d (φ ω).1 s n)) ((slotData d s' n' (φ' ω)).path (unitScalar d (φ' ω).1 s' n')) s₁ t u v →
        ((slotData d s n (φ ω)).path (unitScalar d (φ ω).1 s n)).part s₁ t = ((slotData d s' n' (φ' ω)).path (unitScalar d (φ' ω).1 s' n')).part u v := by
  by_cases h : R E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω hh using absurd hh hω
  have hR : IsProbabilityMeasure (cond R E) := cond_isProbabilityMeasure h
  have hc : (R E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have key : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂ R, ω ∈ E → p ω) → ∀ᵐ ω ∂(cond R E), p ω := fun hp =>
    Measure.ae_smul_measure ((ae_restrict_iff'₀ hE).2 hp) _
  have ac : ∀ {s n : ℕ} {φ : Ω → ComparisonBase × (ℂ × ℂ)}, AEMeasurable φ (R.restrict E) →
      (∀ N, MeasurableSet N → slotLaw d P s n N = 0 → ∀ᵐ ω ∂ R, ω ∈ E → φ ω ∉ N) → AEMeasurable φ (cond R E) ∧ (cond R E).map φ ≪ slotLaw d P s n := by
    intro s n φ hφ h0
    have hφ1 : AEMeasurable φ (cond R E) := hφ.smul_measure _
    refine ⟨hφ1, Measure.AbsolutelyContinuous.mk fun N hN h => ?_⟩
    rw [Measure.map_apply_of_aemeasurable hφ1 hN]
    exact measure_eq_zero_iff_ae_notMem.2 (key (h0 N hN h))
  obtain ⟨a1, a2⟩ := ac hφ h0
  obtain ⟨b1, b2⟩ := ac hφ' h0'
  have H := P226.P6_13_random_of Ω (cond R E) _ _ _ _ V hR (ordinary_of hP a1 a2 (key hv)) (ordinary_of hP' b1 b2 (key hv'))
  have H' := (Measure.ae_ennreal_smul_measure_iff hc).1 H
  exact ae_imp_of_ae_restrict H'

/-- The source and one test of a slot avoid the null sets. -/
theorem test_null {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) {s n : ℕ} (j : ℕ) {N : Set (ComparisonBase × (ℂ × ℂ))}
    (hN : MeasurableSet N) (h0 : slotLaw d P s n N = 0) :
    ∀ᵐ w ∂Q, Present d w.1 s n → (w.1, (w.2 s n).1, (w.2 s n).2 j) ∉ N := by
  have hq := measurable_quantum s n
  let κ : Kernel ComparisonBase (ℂ × ℂ) := pairK.comap (fun b => b.quantum s n) hq
  have hκ := Kernel.measurable_kernel_prodMk_left (κ := κ) hN
  unfold slotLaw at h0
  rw [Measure.compProd_apply hN, lintegral_eq_zero_iff hκ] at h0
  have h1 : ∀ᵐ b ∂P, Present d b s n → κ b (Prod.mk b ⁻¹' N) = 0 := ae_imp_of_ae_restrict h0
  let G : Set ComparisonBase := {b | κ b (Prod.mk b ⁻¹' N) = 0}
  have hG : MeasurableSet G := hκ (measurableSet_singleton 0)
  have hj : Measurable fun e : CallerEndpoints => (e.1, e.2 j) := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  let N' : Set (ComparisonBase × CallerEndpoints) := {x | (x.1, x.2.1, x.2.2 j) ∈ N ∧ x.1 ∈ G}
  have hN' : MeasurableSet N' := ((measurable_fst.prodMk (hj.comp measurable_snd)) hN).inter (measurable_fst hG)
  have h2 := ae_caller hQ s n hN' (ae_of_all _ fun b => by
    by_cases hb : b ∈ G
    · have hm : (endpointLaw 0 (rim (b.quantum s n))).map (fun e => (e.1, e.2 j)) = κ b := by
        show ((seedLaw 0 (rim (b.quantum s n))).prod (densePoolLaw 0 (rim (b.quantum s n)))).map (Prod.map id fun e : ℕ → ℂ => e j) = _
        have hpr : IsProbabilityMeasure (densePoolLaw (0 : ℂ) (rim (b.quantum s n))) := by unfold densePoolLaw; infer_instance
        rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j), Measure.map_id]
        have : (densePoolLaw (0 : ℂ) (rim (b.quantum s n))).map (fun e : ℕ → ℂ => e j) = seedLaw 0 (rim (b.quantum s n)) :=
          Measure.infinitePi_map_eval _ j
        rw [this]
        show _ = (seedK ×ₖ seedK) (b.quantum s n)
        rw [Kernel.prod_apply]; rfl
      have hb' : κ b (Prod.mk b ⁻¹' N) = 0 := hb
      rw [← hm] at hb'
      filter_upwards [ae_of_ae_map hj.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hb')] with e he hh
      exact he hh.1
    · exact ae_of_all _ fun e hh => hb hh.2)
  filter_upwards [h2, ae_base hQ h1] with w a1 a2 hp hh
  exact a1 ⟨hh, a2 hp⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.pair_ae
#print axioms CriticalFK.P227.test_null
