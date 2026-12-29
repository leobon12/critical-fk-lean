import CriticalFK.P571Modulus
import CriticalFK.P500Chart
import CriticalFK.I01StatementsActualRecords

/-! P571: the directional costs of the actual maps are jointly measurable in the sample and the point. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.I01

/-- The condition of a directional passage at one time. -/
def tube (θ s : ℝ) : Set ℂ :=
  {w | |(Complex.exp (-θ * Complex.I) * w).im| < s / 4 ∧
    |(Complex.exp (-θ * Complex.I) * w).re| < 3 * s}

theorem isOpen_tube (θ s : ℝ) : IsOpen (tube θ s) := by
  unfold tube
  rw [ofPred_and]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

theorem isOpen_directional (θ s : ℝ) :
    IsOpen {p : Curve ℂ × ℂ | p.1 ∈ directionalFamily p.2 θ s} := by
  have h1 : IsOpen {p : Curve ℂ × ℂ | ∀ t, p.1 t - p.2 ∈ tube θ s} := by
    have hc : Continuous fun p : Curve ℂ × ℂ => p.1 - ContinuousMap.const Time p.2 :=
      continuous_fst.sub (ContinuousMap.continuous_const'.comp continuous_snd)
    have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ
      (isOpen_tube θ s)).preimage hc
    have e : {p : Curve ℂ × ℂ | ∀ t, p.1 t - p.2 ∈ tube θ s} =
        (fun p : Curve ℂ × ℂ => p.1 - ContinuousMap.const Time p.2) ⁻¹'
          {f | MapsTo f univ (tube θ s)} := by ext p; simp [MapsTo]
    rw [e]; exact h
  have hr : ∀ t : Time, Continuous fun p : Curve ℂ × ℂ =>
      (Complex.exp (-θ * Complex.I) * (p.1 t - p.2)).re := fun t => by fun_prop
  exact h1.inter (((isOpen_lt (hr _) continuous_const).inter (isOpen_lt continuous_const (hr _))).union
    ((isOpen_lt (hr _) continuous_const).inter (isOpen_lt continuous_const (hr _))))

/-- All pairs (inverse chart, point) with a curve of the directional family. -/
def germPairs (R θ s : ℝ) : Set ((C(ST1.Sphere, ST1.Sphere) × ℂ) × Curve ST1.Sphere) :=
  {p | range (p.1.1.comp p.2) ⊆ pt '' Metric.ball 0 R ∧
    (planeExtension R).comp (p.1.1.comp p.2) ∈ directionalFamily p.1.2 θ s}

theorem isOpen_germPairs (R θ s : ℝ) : IsOpen (germPairs R θ s) := by
  have hc : Continuous fun p : (C(ST1.Sphere, ST1.Sphere) × ℂ) × Curve ST1.Sphere =>
      p.1.1.comp p.2 := (continuous_fst.comp continuous_fst).compCM continuous_snd
  refine IsOpen.inter ?_ ?_
  · have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ
      (P30.isOpenEmbedding_pt.isOpenMap _ (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)))).preimage hc
    have e : {p : (C(ST1.Sphere, ST1.Sphere) × ℂ) × Curve ST1.Sphere |
        range (p.1.1.comp p.2) ⊆ pt '' Metric.ball 0 R} =
        (fun p : (C(ST1.Sphere, ST1.Sphere) × ℂ) × Curve ST1.Sphere => p.1.1.comp p.2) ⁻¹'
          {f | MapsTo f univ (pt '' Metric.ball 0 R)} := by
      ext p; simp only [mem_ofPred_eq, range_subset_iff, MapsTo, mem_univ, true_imp_iff, mem_preimage]
    have h' := e.symm ▸ h
    exact h'
  · exact (isOpen_directional θ s).preimage
      (((planeExtension R).continuous_postcomp.comp hc).prodMk (continuous_snd.comp continuous_fst))

variable {Ω : Type} [MeasurableSpace Ω]

theorem family_eq (x : RawSurfaceData Ω) (R θ s : ℝ) (j : ℕ) (ω : Ω) (z : ℂ) :
    {γ : Curve ST1.Sphere | range γ ⊆ (rawChartReaders x R).chartDomain j ω ∧
      ((rawChartReaders x R).project j ω).comp γ ∈ directionalFamily z θ s} =
    {γ | (((⟨(primaryCoordinate x.primary ω j).symm,
      (primaryCoordinate x.primary ω j).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)), z), γ) ∈
        germPairs R θ s} := by
  ext γ
  refine and_congr ?_ Iff.rfl
  simp only [range_subset_iff]
  refine forall_congr' fun t => ?_
  constructor
  · rintro ⟨y, hy, h⟩
    change (primaryCoordinate x.primary ω j).symm (γ t) ∈ _
    rw [← h]; simpa using hy
  · intro h
    exact ⟨_, h, (primaryCoordinate x.primary ω j).apply_symm_apply _⟩

theorem germ_measurable (x : RawSurfaceData Ω) (hx : HasMeasurableCharts x.primary)
    (unit : ℕ → ℝ) (R θ : ℝ) :
    MeasurableSet {z : Ω × ℂ | DirectionalGerm (rawDirectionalCost x unit R z.1) z.2 θ} := by
  let _ : MeasurableSpace C(ST1.Sphere, ST1.Sphere) := borel _
  have : BorelSpace C(ST1.Sphere, ST1.Sphere) := ⟨rfl⟩
  have hc : ∀ k : ℕ, Measurable fun z : Ω × ℂ => rawDirectionalCost x unit R z.1 z.2 θ k := by
    intro k
    unfold rawDirectionalCost
    refine Measurable.limsup fun j => Measurable.div_const ?_ _
    have h1 := (upperSemicontinuous_extremalLength P30.exists_density_round
      (isOpen_germPairs R θ ((2 : ℝ) ^ (-(k : ℤ))))).measurable
    have h2 : Measurable fun z : Ω × ℂ => ((⟨(primaryCoordinate x.primary z.1 j).symm,
      (primaryCoordinate x.primary z.1 j).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)), z.2) :=
      ((hx j).2.comp measurable_fst).prodMk measurable_snd
    have e : (fun z : Ω × ℂ => S15.extremalLength S15.roundArea
        {γ : S15.Curve ST1.Sphere | range γ ⊆ (rawChartReaders x R).chartDomain j z.1 ∧
          ((rawChartReaders x R).project j z.1).comp γ ∈
            S15.directionalFamily z.2 θ ((2 : ℝ) ^ (-(k : ℤ)))}) = _ :=
      funext fun z => congrArg _ (family_eq x R θ _ j z.1 z.2)
    rw [e]; exact h1.comp h2
  unfold DirectionalGerm
  simp only [ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun k₀ => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt (hc k) measurable_const

end CriticalFK.P571

#print axioms CriticalFK.P571.germ_measurable
