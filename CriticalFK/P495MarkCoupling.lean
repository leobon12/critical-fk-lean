import CriticalFK.P495SplitArea
import CriticalFK.P495Lift

/-! P495: coupling the area observations, then lifting to actual source points. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

theorem lift_observation_coupling {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Z} {f : X → Y} (hf : Measurable f)
    {Γ : Measure (Y × Z)} [IsProbabilityMeasure Γ]
    (hΓ₀ : Γ.map Prod.fst = μ.map f) (hΓ₁ : Γ.map Prod.snd = ν) :
    ∃ Q : Measure (X × Z), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧
      Q.map Prod.snd = ν ∧ Q.map (Prod.map f id) = Γ := by
  let J := Γ.map Prod.swap
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hj₀ : J.map Prod.fst = ν := by
    rw [show J = Γ.map Prod.swap from rfl, Measure.map_map measurable_fst measurable_swap]
    exact hΓ₁
  have hj₁ : J.map Prod.snd = μ.map f := by
    rw [show J = Γ.map Prod.swap from rfl, Measure.map_map measurable_snd measurable_swap]
    exact hΓ₀
  obtain ⟨R, hR, hr₀, hr₁, hr₂⟩ := lift_right (Q := J) hf hj₁.symm
  refine ⟨R.map Prod.swap,
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hR, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hr₁
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hr₀.trans hj₀
  · have hh := congrArg (Measure.map Prod.swap) hr₂
    rw [Measure.map_map measurable_swap (measurable_id.prodMap hf)] at hh
    rw [Measure.map_map (hf.prodMap measurable_id) measurable_swap]
    calc
      _ = J.map Prod.swap := hh
      _ = Γ := by
        rw [show J = Γ.map Prod.swap from rfl, Measure.map_map measurable_swap measurable_swap]
        exact Measure.map_id

theorem couple_observation {X Y : Type} [MeasurableSpace X]
    [PseudoMetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → Y} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) (h : levyProkhorovEDist (μ.map f) ν < ENNReal.ofReal ε) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧
      Q.map Prod.snd = ν ∧ Q {p | 3 * ε ≤ dist (f p.1) p.2} ≤ ENNReal.ofReal (4 * ε) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨Γ, hΓ, hΓ₀, hΓ₁, hb⟩ :=
    ParameterizedWalk.exists_coupling_of_levyProkhorovEDist_lt (μ.map f) ν hε h
  obtain ⟨Q, hQ, h₀, h₁, h₂⟩ := lift_observation_coupling hf hΓ₀ hΓ₁
  refine ⟨Q, hQ, h₀, h₁, ?_⟩
  have hm : MeasurableSet {p : Y × Y | 3 * ε ≤ dist p.1 p.2} :=
    measurableSet_le measurable_const (measurable_fst.dist measurable_snd)
  have hh := congrArg (fun m : Measure (Y × Y) => m {p | 3 * ε ≤ dist p.1 p.2}) h₂
  rw [Measure.map_apply (hf.prodMap measurable_id) hm] at hh
  exact hh ▸ hb

theorem triple_coupling {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {Q : Measure (X × Y)} [IsProbabilityMeasure Q]
    (h₀ : Q.map Prod.fst = μ) (h₁ : Q.map Prod.snd = ν)
    {B : Set (X × Y)} (hB : MeasurableSet B) {δ : ℝ≥0∞} (hb : Q B ≤ δ) :
    ∃ R : Measure ((Fin 3 → X) × (Fin 3 → Y)), IsProbabilityMeasure R ∧
      R.map Prod.fst = Measure.pi (fun _ : Fin 3 => μ) ∧
      R.map Prod.snd = Measure.pi (fun _ : Fin 3 => ν) ∧
      R {p | ∃ i, (p.1 i, p.2 i) ∈ B} ≤ 3 * δ := by
  let M := Measure.pi (fun _ : Fin 3 => Q)
  let Φ : (Fin 3 → X × Y) → (Fin 3 → X) × (Fin 3 → Y) :=
    fun p => (fun i => (p i).1, fun i => (p i).2)
  have hΦ : Measurable Φ :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd)
  refine ⟨M.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    change M.map (fun p i => (p i).1) = _
    rw [show M = Measure.pi (fun _ : Fin 3 => Q) from rfl,
      Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable), h₀]
  · rw [Measure.map_map measurable_snd hΦ]
    change M.map (fun p i => (p i).2) = _
    rw [show M = Measure.pi (fun _ : Fin 3 => Q) from rfl,
      Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable), h₁]
  · have hm : MeasurableSet {p : (Fin 3 → X) × (Fin 3 → Y) | ∃ i, (p.1 i, p.2 i) ∈ B} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun i =>
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)) hB
    rw [Measure.map_apply hΦ hm]
    change M {p | ∃ i, p i ∈ B} ≤ _
    have he : {p : Fin 3 → X × Y | ∃ i, p i ∈ B} = ⋃ i : Fin 3, (fun p => p i) ⁻¹' B := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, mem_preimage]
    rw [he]
    calc
      _ ≤ ∑ i : Fin 3, M ((fun p => p i) ⁻¹' B) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin 3, Q B := by
        congr 1
        ext i
        exact (measurePreserving_eval (fun _ : Fin 3 => Q) i).measure_preimage hB.nullMeasurableSet
      _ ≤ ∑ _i : Fin 3, δ := Finset.sum_le_sum fun _ _ => hb
      _ = 3 * δ := by simp

#print axioms couple_observation
#print axioms triple_coupling
end CriticalFK.P495
