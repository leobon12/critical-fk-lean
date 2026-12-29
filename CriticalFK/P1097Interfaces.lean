import CriticalFK.P1097Endpoint

/-! Separate geometric and probabilistic interfaces for selecting one
component. The event and every measurability assertion stay on the given
sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1097
open P1020

/-- A component chart with its high ray on the inner Jordan boundary.
Only the open ray has a physical extension. Its closure reaches the
parent boundary; no extension on the rest of the real line is requested. -/
def ArcChart (U E W : Window) (chart : ℂ → ℂ) : Prop :=
  IsConformalBijection chart (points hWin) (points W) ∧
  (∃ z ∈ points (U ⊓ E),
    points W = connectedComponentIn (points (U ⊓ E)) z) ∧
  ∃ b : ℝ → ST3.Sphere,
    (∀ x : ℝ, 0 < x → b x ∈ frontier (onSphere E) ∩ onSphere U) ∧
    (∀ x : ℝ, 0 < x →
      Tendsto (fun z => pt (chart z)) (𝓝[H] (x : ℂ)) (𝓝 (b x))) ∧
    (closure (b '' Ioi 0) ∩ frontier (onSphere U)).Nonempty

theorem ArcChart.sub {U E W : Window} {chart : ℂ → ℂ}
    (h : ArcChart U E W chart) : W ≤ U ⊓ E := by
  obtain ⟨z, _, he⟩ := h.2.1
  change points W ⊆ points (U ⊓ E)
  rw [he]
  exact connectedComponentIn_subset _ _

theorem ArcChart.endpoint {U E W : Window} {chart : ℂ → ℂ}
    (h : ArcChart U E W chart) :
    ∀ N : Set ℂ, IsOpen N → N ⊆ H →
      {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N →
      (closure (pt '' (chart '' N)) ∩ frontier (onSphere U)).Nonempty := by
  obtain ⟨b, _, hl, hc⟩ := h.2.2
  exact step_endpoint hl hc

/-- Selection can retain a smaller positive measurable success event.
All selectors are measurable for the original intersection record. -/
structure ChartSelection (D : DiskSample) (M : MarkedIntersection D) where
  G : Set D.Ω
  measurable_G : MeasurableSet[M.record] G
  sub_G : G ⊆ M.G
  W : D.Ω → Window
  chart : D.Ω → ℂ → ℂ
  measurable_W : Measurable[M.record] W
  measurable_chart : Measurable[M.record] chart
  good : ∀ᵐ ω ∂D.P, ω ∈ G → ArcChart D.U (M.E ω) (W ω) (chart ω)

/-- The field on all discarded components is included in the new record.
The harmonic representative is read jointly with its spatial argument,
so its evaluation at the random chart is measurable. -/
structure RetainedComponent (D : DiskSample) (M : MarkedIntersection D)
    (C : ChartSelection D M) where
  record : MeasurableSpace D.Ω
  le : M.record ≤ record
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  measurable_v : @Measurable (D.Ω × ℂ) ℝ
    (record.prod inferInstance) inferInstance (fun p => v p.1 p.2)
  full : P801.FullRecordOn (mΩ := D.mΩ) record D.P D.U C.G D.h g C.W
  mean : ∀ᵐ ω ∂D.P, ω ∈ C.G →
    Harmonic (points (C.W ω)) (v ω) ∧
    ∀ φ : Test D.U, tsupport φ ⊆ points (C.W ω) →
      g ω φ = ∫ z, v ω z * φ z
  agrees : ∀ᵐ ω ∂D.P, ω ∈ C.G →
    ∀ z ∈ points (C.W ω), v ω z = M.v ω z

def ChartSelection.empty (D : DiskSample) (M : MarkedIntersection D) :
    ChartSelection D M where
  G := ∅
  measurable_G := @MeasurableSet.empty D.Ω M.record
  sub_G := empty_subset _
  W := fun _ => ⊥
  chart := fun _ z => z
  measurable_W := measurable_const
  measurable_chart := measurable_const
  good := ae_of_all _ fun _ h => h.elim

def RetainedComponent.empty (D : DiskSample) (M : MarkedIntersection D) :
    RetainedComponent D M (ChartSelection.empty D M) where
  record := D.mΩ
  le := M.full.le
  g := D.h
  v := fun _ _ => 0
  measurable_v := measurable_const
  full := fullRecordOn_empty D ⊥
  mean := ae_of_all _ fun _ h => h.elim
  agrees := ae_of_all _ fun _ h => h.elim

#print axioms ArcChart.endpoint
#print axioms RetainedComponent.empty
end CriticalFK.P1097
