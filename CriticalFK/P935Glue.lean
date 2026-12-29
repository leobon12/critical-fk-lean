import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! P935 (1), measure theory for the coupling: common part of two finite measures, gluing of two spaces over a common readout. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P935

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The common part of two finite measures. -/
theorem common (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ≥0∞} (h : ∀ A, MeasurableSet A → μ A ≤ ν A + ε) :
    ∃ ζ : Measure Z, ζ ≤ μ ∧ ζ ≤ ν ∧ μ univ ≤ ζ univ + ε := by
  obtain ⟨s, hs, h1, h2⟩ := hahn_decomposition μ ν
  have key : ∀ (ρ : Measure Z) (A : Set Z), MeasurableSet A → (∀ t, MeasurableSet t → t ⊆ s → ν t ≤ ρ t) →
      (∀ t, MeasurableSet t → t ⊆ sᶜ → μ t ≤ ρ t) → (ν.restrict s + μ.restrict sᶜ) A ≤ ρ A := by
    intro ρ A hA h3 h4
    rw [Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    refine (add_le_add (h3 _ (hA.inter hs) inter_subset_right) (h4 _ (hA.inter hs.compl) inter_subset_right)).trans ?_
    rw [← sdiff_eq]; exact (measure_inter_add_sdiff A hs).le
  refine ⟨ν.restrict s + μ.restrict sᶜ, Measure.le_iff.2 fun A hA => key μ A hA h1 fun t _ _ => le_rfl,
    Measure.le_iff.2 fun A hA => key ν A hA (fun t _ _ => le_rfl) h2, ?_⟩
  rw [Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← measure_add_measure_compl hs, add_right_comm]
  gcongr
  exact h s hs

/-- A finite measure below the image of `Q` is read back on the space of `Q`. -/
theorem lift_kernel [StandardBorelSpace X] [Nonempty X] [MeasurableEq Z] {Q : Measure X} {T : X → Z} (hT : Measurable T)
    [SigmaFinite (Q.map T)] {ζ : Measure Z} [IsFiniteMeasure ζ] (h : ζ ≤ Q.map T) :
    ∃ k : Kernel Z X, IsMarkovKernel k ∧ ζ.bind k ≤ Q ∧ ∀ᵐ z ∂ζ, ∀ᵐ x ∂k z, T x = z := by
  set f := ζ.rnDeriv (Q.map T)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have e : (Q.map T).withDensity f = ζ := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)
  set Q' := Q.withDensity (f ∘ T)
  have hQ : Q'.map T = ζ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), ← e, withDensity_apply _ hA, setLIntegral_map hA hf hT]; rfl
  have hle : Q' ≤ Q := by
    have h1 : f ≤ᵐ[Q.map T] 1 := Measure.rnDeriv_le_one_of_le h
    have h2 : f ∘ T ≤ᵐ[Q] 1 := ae_of_ae_map hT.aemeasurable h1
    calc Q' ≤ Q.withDensity 1 := withDensity_mono h2
      _ = Q := withDensity_one
  have : IsFiniteMeasure Q' := ⟨by
    have : Q' univ = ζ univ := by rw [← hQ, Measure.map_apply hT MeasurableSet.univ, preimage_univ]
    rw [this]; exact measure_lt_top _ _⟩
  have hc : ζ ⊗ₘ condDistrib id T Q' = Q'.map fun x => (T x, x) := by
    have := compProd_map_condDistrib (μ := Q') hT.aemeasurable (Y := id) aemeasurable_id
    rw [hQ] at this; exact this
  refine ⟨condDistrib id T Q', inferInstance, ?_, ?_⟩
  · have h1 : ζ.bind (condDistrib id T Q') = Q' := by
      rw [← Measure.snd_compProd, hc, Measure.snd, Measure.map_map (f := fun x => (T x, x)) measurable_snd (hT.prodMk measurable_id)]
      exact Measure.map_id
    rw [h1]; exact hle
  · refine Measure.ae_ae_of_ae_compProd (p := fun p : Z × X => T p.2 = p.1) ?_
    have hm : Measurable fun x => (T x, x) := hT.prodMk measurable_id
    have hs : MeasurableSet {p : Z × X | T p.2 = p.1} := measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst
    rw [hc, ae_map_iff hm.aemeasurable hs]
    exact ae_of_all _ fun _ => rfl

theorem glue_meas [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z] {Q : Measure X} {R : Measure Y}
    {T : X → Z} {S : Y → Z} (hT : Measurable T) (hS : Measurable S) [SigmaFinite (Q.map T)] [SigmaFinite (R.map S)]
    {ζ : Measure Z} [IsFiniteMeasure ζ] (h1 : ζ ≤ Q.map T) (h2 : ζ ≤ R.map S) :
    ∃ P : Measure (X × Y), P.map Prod.fst ≤ Q ∧ P.map Prod.snd ≤ R ∧ (∀ᵐ p ∂P, T p.1 = S p.2) ∧ P univ = ζ univ := by
  obtain ⟨k, hk, k1, k2⟩ := lift_kernel hT h1
  obtain ⟨m, hm, m1, m2⟩ := lift_kernel hS h2
  have hP : ∀ A, MeasurableSet A → (ζ.bind (k ×ₖ m)) A = ∫⁻ z, ((k z).prod (m z)) A ∂ζ := fun A hA => by
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp only [Kernel.prod_apply]
  refine ⟨ζ.bind (k ×ₖ m), ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (Measure.ext fun A hA => ?_)) k1
    rw [Measure.map_apply measurable_fst hA, hP _ (measurable_fst hA), Measure.bind_apply hA (Kernel.aemeasurable _)]
    refine lintegral_congr fun z => ?_
    rw [← Measure.map_apply measurable_fst hA, Measure.map_fst_prod, measure_univ, one_smul]
  · refine le_trans (le_of_eq (Measure.ext fun A hA => ?_)) m1
    rw [Measure.map_apply measurable_snd hA, hP _ (measurable_snd hA), Measure.bind_apply hA (Kernel.aemeasurable _)]
    refine lintegral_congr fun z => ?_
    rw [← Measure.map_apply measurable_snd hA, Measure.map_snd_prod, measure_univ, one_smul]
  · have hms : MeasurableSet {p : X × Y | ¬ T p.1 = S p.2} :=
      (measurableSet_eq_fun (hT.comp measurable_fst) (hS.comp measurable_snd)).compl
    have hmm : Measurable fun z => ((k z).prod (m z)) {p : X × Y | ¬ T p.1 = S p.2} := by
      have := Kernel.measurable_coe (k ×ₖ m) hms
      simpa only [Kernel.prod_apply] using this
    rw [ae_iff, hP _ hms, lintegral_eq_zero_iff hmm]
    filter_upwards [k2, m2] with z hz hz'
    refine ae_iff.1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz, Measure.quasiMeasurePreserving_snd.ae hz'] with p a b
    exact a.trans b.symm
  · rw [hP _ MeasurableSet.univ]; simp

/-- **Gluing** two spaces over a common readout. -/
theorem glue [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z] {Q : Measure X} {R : Measure Y}
    {T : X → Z} {S : Y → Z} (hT : AEMeasurable T Q) (hS : AEMeasurable S R) [SigmaFinite (Q.map T)] [SigmaFinite (R.map S)]
    {ζ : Measure Z} [IsFiniteMeasure ζ] (h1 : ζ ≤ Q.map T) (h2 : ζ ≤ R.map S) :
    ∃ P : Measure (X × Y), P.map Prod.fst ≤ Q ∧ P.map Prod.snd ≤ R ∧ (∀ᵐ p ∂P, T p.1 = S p.2) ∧ P univ = ζ univ := by
  have e1 : Q.map T = Q.map (hT.mk T) := Measure.map_congr hT.ae_eq_mk
  have e2 : R.map S = R.map (hS.mk S) := Measure.map_congr hS.ae_eq_mk
  have i1 : SigmaFinite (Q.map (hT.mk T)) := e1 ▸ inferInstance
  have i2 : SigmaFinite (R.map (hS.mk S)) := e2 ▸ inferInstance
  obtain ⟨P, a, b, c, d⟩ := glue_meas hT.measurable_mk hS.measurable_mk (e1 ▸ h1) (e2 ▸ h2)
  refine ⟨P, a, b, ?_, d⟩
  filter_upwards [c, ae_of_ae_map measurable_fst.aemeasurable (ae_mono a hT.ae_eq_mk),
    ae_of_ae_map measurable_snd.aemeasurable (ae_mono b hS.ae_eq_mk)] with p h3 h4 h5
  rw [h4, h3, h5]

/-- A coupled part with nearly the whole mass has nearly the whole mass on every event. -/
theorem defect {μ ν : Measure X} [IsFiniteMeasure ν] (h : ν ≤ μ) {ε : ℝ≥0∞} (hu : μ univ ≤ ν univ + ε) {E : Set X} (hE : MeasurableSet E) :
    μ E ≤ ν E + ε := by
  have h3 : μ E + ν Eᶜ ≤ ν E + ε + ν Eᶜ := by
    calc μ E + ν Eᶜ ≤ μ E + μ Eᶜ := by gcongr
      _ = μ univ := measure_add_measure_compl hE
      _ ≤ ν univ + ε := hu
      _ = ν E + ε + ν Eᶜ := by rw [← measure_add_measure_compl hE, add_right_comm]
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h3

end CriticalFK.P935
