import CriticalFK.K13Tests
import CriticalFK.K13Law
import CriticalFK.I01DefsActualUnits

/-! K13, test (D), second part: the clause under recouplings with the same input law (proved), and under a change of the unit of length (stated). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13
open I01

/-- **The clause depends on the input law only**: it passes to every surface on any other sample space with the same law of the input. All
recouplings in the files are of this kind. -/
theorem exploration_congr {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (h : inputLaw y = inputLaw x) (hx : HasExploration (inputLaw x)) : HasExploration (inputLaw y) := h ▸ hx

/-- The same for the text which stands in the extraction. -/
theorem clause_iff {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) :
    HasExploration (x.primary.law.map (surfaceInput x)) ↔ HasExploration (inputLaw x) := Iff.rfl

/-- A subsequence of the sizes does not change the input. -/
theorem exploration_restrict {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (s : ℕ → ℕ) (hx : HasExploration (inputLaw x)) :
    HasExploration (inputLaw (x.restrict s)) := exploration_congr rfl hx

/-- A sample space which is larger by an independent part, or any other map π with the same input. -/
theorem exploration_pull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {π : Ω' → Ω}
    (hπ : AEMeasurable π y.primary.law) (hl : y.primary.law.map π = x.primary.law) (hm : AEMeasurable (surfaceInput x) x.primary.law)
    (hi : ∀ᵐ ω ∂y.primary.law, surfaceInput y ω = surfaceInput x (π ω)) (hx : HasExploration (inputLaw x)) : HasExploration (inputLaw y) := by
  refine exploration_congr ?_ hx
  unfold inputLaw
  rw [← hl] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm hπ]
  exact Measure.map_congr hi

/-- Weights which read the marked sphere and the height only, normalized or not (`HasExploration.density`, for surfaces). -/
theorem exploration_weight {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    [SFinite (inputLaw x)] {g : Sphered → ℝ≥0∞} (hg : Measurable g) (h : inputLaw y = (inputLaw x).withDensity fun v => g v.2.1)
    (hx : HasExploration (inputLaw x)) : HasExploration (inputLaw y) := h ▸ hx.density hg

/-- Two laws of the input with the same conditional law given marked sphere and height, the first one with the smaller class of spheres. -/
theorem exploration_ac {Λ Λ' : Measure Input} [IsFiniteMeasure Λ] [IsFiniteMeasure Λ'] (Θ : Kernel Sphered Input) [IsFiniteKernel Θ]
    (hΘ : ∀ s, ∀ᵐ v ∂Θ s, v.2.1 = s) (h1 : Λ = (Λ.map fun v => v.2.1).bind Θ) (h2 : Λ' = (Λ'.map fun v => v.2.1).bind Θ)
    (hac : Λ'.map (fun v => v.2.1) ≪ Λ.map fun v => v.2.1) (hx : HasExploration Λ) : HasExploration Λ' := by
  let g := (Λ'.map fun v : Input => v.2.1).rnDeriv (Λ.map fun v => v.2.1)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have h3 : (Λ.map fun v : Input => v.2.1).withDensity g = Λ'.map fun v => v.2.1 := Measure.withDensity_rnDeriv_eq _ _ hac
  have h4 : Λ' = Λ.withDensity fun v => g v.2.1 := by
    rw [h2, ← h3, bind_density Θ.measurable.aemeasurable hg (hg.comp measurable_snd.fst) fun s => (hΘ s).mono fun v hv => by rw [Function.comp_apply, hv],
      ← h1]
    rfl
  rw [h4]; exact hx.density hg

/-- The input after the change of the unit of length by exp c: height + c, lengths and times times exp c, areas times exp 2c. Sphere, marks, loops,
places, fractions, signs and order stay. -/
def rescale (c : ℝ) (v : Input) : Input := (convertTree (Real.exp (-c)) v.1,((v.2.1.1,v.2.1.2 + c),v.2.2))

/-- **Test (D), change of units** (stated). Why true: take the same J', root ring, charts, sources, targets and ρ, with the disks shifted by c. Then `realField` is
shifted by c (`shift_shift`), `ValidQuantumChart` too (`Pulls` with a constant), `S04.criticalDisk (exp c * l)` is the shifted `criticalDisk l`
(`diskField` contains log l as a constant), length and area get the factors exp c and exp 2c, so seeds, fractions, labels, order and touching points are the same. The branch of the
shifted disk is the rescaled branch almost surely (`P230Clock.Rescaled`, `P230Law`: the version `S07.branchInField` is a choice, so this is said for fresh ends only).
`convertPath` needs r > 0, which holds. -/
def Rescales : Prop :=
  ∀ (Λ : Measure Input) (c : ℝ), IsFiniteMeasure Λ → OnSphere Λ → HasExploration Λ → HasExploration (Λ.map (rescale c))

end CriticalFK.K13
#print axioms CriticalFK.K13.exploration_ac
#print axioms CriticalFK.K13.exploration_pull
