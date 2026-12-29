import CriticalFK.P1627Sphere
import CriticalFK.P03SamplingBridge
import CriticalFK.P1437
import CriticalFK.P513Sphere
import CriticalFK.P49ResamplingAlgebra

/-! P1627: exchange of the old and the new marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open S01 S02 ST2 P46

abbrev Mk := Fin 3 → Sphere

abbrev QQ : Measure (State × Mk) := stateAndMarks Pcrit

/-- The resampled state with the places of the old marks. -/
def exch (z : State × Mk) : State × Mk := (resampledState z.1 z.2, fun i => (normalizingMap z.2).symm (standardMarks i))

theorem exch_meas : Measurable exch := by
  refine measurable_resampledState.prodMk (Measurable.of_eval fun i => ?_)
  exact P49.measurable_normalizingMap_inverse.comp (measurable_snd.prodMk measurable_const)

theorem QQ_raw : (rawSampleLaw (3 + 3)).map (normalizeSamples 3) = QQ :=
  (normalizeSamples_law P266.limit_law.1 3).trans P03.stateAndMarks_eq_finite.symm

def sw : Fin (3 + 3) → Fin (3 + 3) := fun i => Fin.addCases (fun j => Fin.natAdd 3 j) (fun j => Fin.castAdd 3 j) i

theorem sw_l (j : Fin 3) : sw (Fin.castAdd 3 j) = Fin.natAdd 3 j := by fin_cases j <;> rfl
theorem sw_r (j : Fin 3) : sw (Fin.natAdd 3 j) = Fin.castAdd 3 j := by fin_cases j <;> rfl

theorem sw_inj : Function.Injective sw := by decide

theorem raw_swap : (rawSampleLaw (3 + 3)).map (fun x => (x.1, fun i => x.2 (sw i))) = rawSampleLaw (3 + 3) :=
  rawSampleLaw_subtuple sw sw_inj

theorem swap_meas : Measurable fun x : ShapeSample × (Fin (3 + 3) → Sphere) => (x.1, fun i => x.2 (sw i)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (sw i)).comp measurable_snd)

theorem tracked : ∀ᵐ z ∂QQ, Function.Injective (trackedPoint z.2) := by
  rw [QQ, P03.stateAndMarks_eq_finite]
  exact stateAndFiniteMarks_distinct P1437.sphere_area_input 3

theorem raw_second : ∀ᵐ x ∂rawSampleLaw (3 + 3), DistinctMarks fun j : Fin 3 => x.2 (Fin.natAdd 3 j) := by
  have h : ∀ᵐ z ∂QQ, DistinctMarks z.2 := P513.resampling.distinct
  rw [← QQ_raw] at h
  filter_upwards [ae_of_ae_map (measurable_normalizeSamples 3).aemeasurable h] with x hx i j hij
  exact hx (congrArg (normalizingMap fun j => x.2 (Fin.castAdd 3 j)).symm hij)

theorem raw_first : ∀ᵐ x ∂rawSampleLaw (3 + 3), DistinctMarks fun j : Fin 3 => x.2 (Fin.castAdd 3 j) := by
  have h := raw_second
  rw [← raw_swap] at h
  filter_upwards [ae_of_ae_map swap_meas.aemeasurable h] with x hx
  simpa only [sw_r] using hx

/-- **The exchange keeps the law.** -/
theorem exch_law : QQ.map exch = QQ := by
  have h : (rawSampleLaw (3 + 3)).map (fun x => exch (normalizeSamples 3 x)) =
      (rawSampleLaw (3 + 3)).map (fun x => normalizeSamples 3 (x.1, fun i => x.2 (sw i))) := by
    refine Measure.map_congr ?_
    filter_upwards [raw_first, raw_second] with x h1 h2
    refine Prod.ext ?_ (funext fun i => ?_)
    · change resampledState (resampledState (criticalCylinderState x.1) fun j => x.2 (Fin.castAdd 3 j))
        (fun i => (normalizingMap fun j => x.2 (Fin.castAdd 3 j)).symm (x.2 (Fin.natAdd 3 i))) =
        resampledState (criticalCylinderState x.1) fun j => x.2 (sw (Fin.castAdd 3 j))
      simp only [sw_l]
      exact P49.resampledState_comp _ h1 h2
    · change (normalizingMap fun i => (normalizingMap fun j => x.2 (Fin.castAdd 3 j)).symm (x.2 (Fin.natAdd 3 i))).symm (standardMarks i) =
        (normalizingMap fun j => x.2 (sw (Fin.castAdd 3 j))).symm (x.2 (sw (Fin.natAdd 3 i)))
      simp only [sw_l, sw_r]
      rw [Homeomorph.symm_apply_eq]
      apply (normalizingMap fun j => x.2 (Fin.castAdd 3 j)).injective
      have h3 := DFunLike.congr_fun (P49.normalizingMap_trans h1 h2)
        ((normalizingMap fun j => x.2 (Fin.natAdd 3 j)).symm (x.2 (Fin.castAdd 3 i)))
      rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at h3
      rw [h3]
      exact (normalizingMap_spec h1).2 i
  have h1 : (rawSampleLaw (3 + 3)).map (fun x => exch (normalizeSamples 3 x)) = QQ.map exch := by
    rw [← QQ_raw]; exact (Measure.map_map exch_meas (measurable_normalizeSamples 3)).symm
  have h2 : (rawSampleLaw (3 + 3)).map (fun x => normalizeSamples 3 (x.1, fun i => x.2 (sw i))) = QQ := by
    have := (Measure.map_map (measurable_normalizeSamples 3) swap_meas (μ := rawSampleLaw (3 + 3))).symm
    rw [raw_swap] at this
    exact this.trans QQ_raw
  rw [← h1, h, h2]

def smp (s : State) : Measure (State × Mk) := (threeAreaMarks (s.2 : Measure Sphere)).map fun p => (s, p)

theorem smp_meas : Measurable smp := P513.resampling.kernel_measurable

instance : IsProbabilityMeasure QQ := P513.resampling.joint_probability

theorem three_prob (s : State) : IsProbabilityMeasure (threeAreaMarks (s.2 : Measure Sphere)) := by
  unfold threeAreaMarks
  exact (Measure.isProbabilityMeasure_map_iff P11.measurable_triple.aemeasurable).2 inferInstance

/-- State, marks and height: the order of drawing does not matter. -/
theorem order {G : Set ((State × Mk) × ℝ)} (hG : MeasurableSet G) :
    (∀ᵐ z ∂QQ.prod (gaussianReal 0 1), z ∈ G) ↔ ∀ᵐ w ∂stateLaw, ∀ᵐ p ∂threeAreaMarks (w.1.2 : Measure Sphere), ((w.1, p), w.2) ∈ G := by
  let κ : Kernel State (State × Mk) := ⟨smp, smp_meas⟩
  have hκ : IsMarkovKernel κ := ⟨fun s => by
    have := three_prob s
    exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 this⟩
  let κ' : Kernel (State × ℝ) (State × Mk) := κ.comap Prod.fst measurable_fst
  let t : Set ((State × ℝ) × (State × Mk)) := {y | (y.2, y.1.2) ∉ G}
  have ht : MeasurableSet t := (show Measurable fun y : (State × ℝ) × (State × Mk) => (y.2, y.1.2) by fun_prop) hG.compl
  have hT := Kernel.measurable_kernel_prodMk_left (κ := κ') ht
  have e1 : ∀ w : State × ℝ, (∀ᵐ p ∂threeAreaMarks (w.1.2 : Measure Sphere), ((w.1, p), w.2) ∈ G) ↔
      κ' w (Prod.mk w ⁻¹' t) = 0 := fun w => by
    change _ ↔ (threeAreaMarks (w.1.2 : Measure Sphere)).map (fun p => (w.1, p)) (Prod.mk w ⁻¹' t) = 0
    rw [Measure.map_apply measurable_prodMk_left (measurable_prodMk_left ht), ae_iff]
    rfl
  have m1 : MeasurableSet {w : State × ℝ | κ' w (Prod.mk w ⁻¹' t) = 0} :=
    hT (measurableSet_singleton 0)
  have m2 : MeasurableSet {y : ℝ × (State × Mk) | (y.2, y.1) ∈ G} := measurable_swap hG
  have e2 : (∀ᵐ z ∂QQ.prod (gaussianReal 0 1), z ∈ G) ↔ ∀ᵐ c ∂gaussianReal 0 1, ∀ᵐ z ∂QQ, (z, c) ∈ G :=
    (Measure.ae_prod_iff_ae_ae hG).trans (Measure.ae_ae_comm hG)
  rw [e2]
  simp only [e1]
  have e3 : (∀ᵐ w ∂stateLaw, κ' w (Prod.mk w ⁻¹' t) = 0) ↔
      ∀ᵐ c ∂gaussianReal 0 1, ∀ᵐ s ∂(Pcrit : Measure State), κ' (s, c) (Prod.mk (s, c) ⁻¹' t) = 0 :=
    (Measure.ae_prod_iff_ae_ae m1).trans (Measure.ae_ae_comm m1)
  rw [e3]
  refine eventually_congr (ae_of_all _ fun c => ?_)
  have mc : MeasurableSet {z : State × Mk | (z, c) ∈ G} := measurable_prodMk_right hG
  have e4 : (∀ᵐ z ∂QQ, (z, c) ∈ G) ↔ ∀ᵐ s ∂(Pcrit : Measure State), ∀ᵐ z ∂smp s, (z, c) ∈ G :=
    ⟨fun h => Measure.ae_ae_of_ae_bind smp_meas.aemeasurable h, fun h => P11.ae_bind_of_measurable smp_meas.aemeasurable mc h⟩
  rw [e4]
  refine eventually_congr (ae_of_all _ fun s => ?_)
  rw [ae_iff]
  rfl

end CriticalFK.P1627
#print axioms CriticalFK.P1627.exch_law
#print axioms CriticalFK.P1627.order
