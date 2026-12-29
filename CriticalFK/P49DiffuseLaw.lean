import CriticalFK.P49StateGiry
import CriticalFK.P11AreaTransport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance DiffuseLawMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance DiffuseLawCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

def diffuseStates : Set State := {s | ∀ x, (s.2 : Measure Sphere) {x} = 0}

theorem no_atoms_iff_diagonal (μ : SphereProbability) :
    (∀ x, (μ : Measure Sphere) {x} = 0) ↔
      (μ : Measure Sphere).prod μ {x | x.1 = x.2} = 0 := by
  constructor
  · intro h
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [eq_comm, h]
  · intro h x
    have hh : (μ : Measure Sphere) {x} * (μ : Measure Sphere) {x} = 0 := by
      apply le_antisymm _ (bot_le)
      change (μ : Measure Sphere) {x} * (μ : Measure Sphere) {x} ≤ 0
      rw [← Measure.prod_prod, ← h]
      apply measure_mono
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change a = b
      exact ha.trans hb.symm
    exact (mul_eq_zero.mp hh).elim id id

theorem measurableSet_diffuseStates : MeasurableSet diffuseStates := by
  let κ : Kernel State Sphere := ⟨fun s => s.2, state_area_measurable⟩
  let : IsMarkovKernel κ := ⟨fun s => s.2.prop⟩
  have hm : Measurable (fun s : State =>
      (s.2 : Measure Sphere).prod s.2 {x | x.1 = x.2}) := by
    have hh := (κ ×ₖ κ).measurable_coe (measurableSet_eq_fun measurable_fst measurable_snd)
    simpa only [Kernel.prod_apply, κ, Kernel.coe_mk] using hh
  have he : diffuseStates = {s : State |
      (s.2 : Measure Sphere).prod s.2 {x | x.1 = x.2} = 0} := by
    ext s
    exact no_atoms_iff_diagonal s.2
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

theorem criticalCylinderState_diffuse_of (h : S01.E2_5) :
    ∀ᵐ ω ∂shapeLaw, criticalCylinderState ω ∈ diffuseStates := by
  filter_upwards [h.2.2, criticalCylinderState_area_of h] with ω hω ha
  change ∀ x, ((criticalCylinderState ω).2 : Measure Sphere) {x} = 0
  rw [ha]
  exact P11.map_pt_no_atoms hω.2.2.2.1.2.1

theorem resampledState_diffuse (s : State) (hs : s ∈ diffuseStates) (p : Fin 3 → Sphere) :
    resampledState s p ∈ diffuseStates := by
  change ∀ x, ((resampledState s p).2 : Measure Sphere) {x} = 0
  rw [resampledState_area]
  intro x
  rw [Measure.map_apply (normalizingMap p).symm.continuous.measurable
    (measurableSet_singleton x)]
  have he : (normalizingMap p).symm ⁻¹' {x} = {normalizingMap p x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, Homeomorph.symm_apply_eq]
  rw [he]
  exact hs _

theorem resampleKernel_diffuse (h : S01.U2_4_Pullback) (s : State)
    (hs : s ∈ diffuseStates) : ∀ᵐ t ∂resampleKernel s, t ∈ diffuseStates := by
  rw [resampleKernel_eq h]
  have hm : Measurable (fun p : Fin 3 → Sphere => safeResample (s, p)) :=
    (measurable_safeResample h).comp measurable_prodMk_left
  apply (ae_map_iff hm.aemeasurable measurableSet_diffuseStates).mpr
  filter_upwards [threeAreaMarks_distinct (s.2 : Measure Sphere) hs] with p hp
  rw [safeResample_eq hp]
  exact resampledState_diffuse s hs p

end CriticalFK.P49
