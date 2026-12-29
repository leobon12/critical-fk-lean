import CriticalFK.P1339Readable
import CriticalFK.P1289PlanDefs
import CriticalFK.P163Lift
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! P1339: the marked subsequential limit on a separable metrizable space with
readable laws, through an embedding in the Hilbert cube. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1339
open P559 P1289

theorem normalized_prob {X : Type} [MeasurableSpace X] (x₀ : X) (μ : Measure X)
    [IsFiniteMeasure μ] : IsProbabilityMeasure (normalized x₀ μ) := by
  unfold normalized
  split_ifs with h
  · infer_instance
  · exact ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

theorem normalized_integral {X : Type} [MeasurableSpace X] (x₀ : X) (μ : Measure X)
    (h : μ univ ≠ 0) (f : X → ℝ) :
    ∫ x, f x ∂normalized x₀ μ = (μ univ).toReal⁻¹ * ∫ x, f x ∂μ := by
  rw [normalized, ite_eq_right h, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- Normalization keeps weak convergence when the limit is not zero. -/
theorem normalized_tendsto {X : Type} [MeasurableSpace X] [TopologicalSpace X] (x₀ : X)
    {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν) (hν : ν ≠ 0) (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂normalized x₀ (μ n)) atTop (𝓝 (∫ x, f x ∂normalized x₀ ν)) := by
  obtain ⟨hμf, hνf, hw⟩ := h
  have hν0 : ν univ ≠ 0 := fun h0 => hν (Measure.measure_univ_eq_zero.1 h0)
  have hm : Tendsto (fun n => (μ n univ).toReal) atTop (𝓝 (ν univ).toReal) := by
    have := hw (BoundedContinuousFunction.const X 1)
    simpa [Measure.real] using this
  have hpos : (ν univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hν0, measure_ne_top _ _⟩
  rw [normalized_integral x₀ ν hν0]
  refine ((hm.inv₀ hpos).mul (hw f)).congr' ?_
  filter_upwards [hm.eventually_ne hpos] with n hn
  exact (normalized_integral x₀ (μ n) (fun h0 => hn (by simp [h0])) f).symm

/-- A law on `H × Bool` whose first marginal is an image `P.map e` is itself
an image of a marked law over `P`. -/
theorem exists_mark {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
    (P : Measure X) [IsProbabilityMeasure P] {e : X → H} (he : Measurable e)
    (ρ : Measure (H × Bool)) [IsProbabilityMeasure ρ] (hρ : ρ.map Prod.fst = P.map e) :
    ∃ η : Measure (X × Bool), IsProbabilityMeasure η ∧ η.map Prod.fst = P ∧
      η.map (Prod.map e id) = ρ := by
  let ρb : Bool → Measure H := fun b => (ρ.restrict (Prod.snd ⁻¹' {b})).map Prod.fst
  have mb (b : Bool) : MeasurableSet (Prod.snd ⁻¹' {b} : Set (H × Bool)) :=
    measurable_snd (measurableSet_singleton b)
  have hap (b : Bool) {s : Set H} (hs : MeasurableSet s) : ρb b s = ρ (s ×ˢ {b}) := by
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    rfl
  have hsum : ρb true + ρb false = P.map e := by
    rw [← hρ]
    ext s hs
    rw [Measure.add_apply, hap _ hs, hap _ hs, Measure.map_apply measurable_fst hs,
      ← measure_union _ (hs.prod (measurableSet_singleton _))]
    · congr 1
      ext ⟨x, b⟩
      cases b <;> simp
    · rw [Set.disjoint_left]
      rintro ⟨x, b⟩ h1 h2
      simp_all
  have hfin (b : Bool) : IsFiniteMeasure (ρb b) := by infer_instance
  have hac (b : Bool) : ρb b ≪ P.map e := by
    rw [← hsum]
    refine Measure.absolutelyContinuous_of_le ?_
    cases b
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl
  let g : Bool → H → ℝ≥0∞ := fun b => (ρb b).rnDeriv (P.map e)
  have mg (b : Bool) : Measurable (g b) := Measure.measurable_rnDeriv _ _
  have hPe : IsProbabilityMeasure (P.map e) := 
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hg (b : Bool) : (P.map e).withDensity (g b) = ρb b :=
    Measure.withDensity_rnDeriv_eq _ _ (hac b)
  have h1 : ∀ᵐ x ∂P, g true (e x) + g false (e x) = 1 := by
    refine ae_of_ae_map he.aemeasurable (p := fun y => g true y + g false y = 1) ?_
    have : (P.map e).withDensity (g true + g false) = (P.map e).withDensity 1 := by
      rw [withDensity_add_left (mg true), hg, hg, hsum, withDensity_one]
    exact (withDensity_eq_iff ((mg true).add (mg false)).aemeasurable
      measurable_one.aemeasurable (by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, withDensity_add_left (mg true), hg, hg,
          hsum]
        exact measure_ne_top _ _)).1 this
  let ηb : Bool → Measure X := fun b => P.withDensity (g b ∘ e)
  let η : Measure (X × Bool) :=
    (ηb true).map (fun x => (x, true)) + (ηb false).map (fun x => (x, false))
  have mi (b : Bool) : Measurable (fun x : X => (x, b)) := measurable_prodMk_right
  have hfst : η.map Prod.fst = P := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst (mi _),
      Measure.map_map measurable_fst (mi _)]
    change (ηb true).map id + (ηb false).map id = P
    rw [Measure.map_id, Measure.map_id, ← withDensity_add_left ((mg true).comp he)]
    calc _ = P.withDensity 1 := withDensity_congr_ae h1
      _ = P := withDensity_one
  have hηe (b : Bool) : (ηb b).map e = ρb b := by
    rw [← hg b]
    ext s hs
    rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs,
      setLIntegral_map hs (mg b) he]
    rfl
  refine ⟨η, ⟨?_⟩, hfst, ?_⟩
  · have := congrArg (fun m => m univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
  · have me : Measurable (Prod.map e (id : Bool → Bool)) := he.prodMap measurable_id
    ext s hs
    have hs' (b : Bool) : MeasurableSet ((fun y : H => (y, b)) ⁻¹' s) :=
      measurable_prodMk_right hs
    have hterm (b : Bool) : ((ηb b).map (fun x => (x, b))).map (Prod.map e id) s =
        ρ (((fun y : H => (y, b)) ⁻¹' s) ×ˢ {b}) := by
      rw [← hap b (hs' b), ← hηe b, Measure.map_map me (mi b),
        Measure.map_apply (me.comp (mi b)) hs, Measure.map_apply he (hs' b)]
      rfl
    rw [Measure.map_add _ _ me, Measure.add_apply, hterm, hterm,
      ← measure_union _ ((hs' _).prod (measurableSet_singleton _))]
    · congr 1
      ext ⟨x, b⟩
      cases b <;> simp
    · rw [Set.disjoint_left]
      rintro ⟨x, b⟩ h1 h2
      simp_all

/-- Weak convergence of the images under an embedding gives weak convergence. -/
theorem weak_of_embedding {X K : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]
    [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [HasOuterApproxClosed K]
    {e : X → K} (he : IsEmbedding e)
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (ρ : ℕ → ProbabilityMeasure K) (σ : ProbabilityMeasure K)
    (hρ : ∀ n, (ρ n : Measure K) = (μ n : Measure X).map e)
    (hσ : (σ : Measure K) = (ν : Measure X).map e)
    (h : Tendsto ρ atTop (𝓝 σ)) : Tendsto μ atTop (𝓝 ν) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := he.isOpen_iff.1 hU
  have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  simpa only [hρ, hσ, Measure.map_apply he.continuous.measurable hV.measurableSet] using this

end CriticalFK.P1339
