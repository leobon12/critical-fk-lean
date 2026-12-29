import CriticalFK.P418Core

/-! P418: the finite observation of S22DefsJoint rewritten with the objects of ST4, which contain no open
theorem, and U11.7b, E11.22 for it, with standard axioms. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P418.Repaired
open ST1

/-- `S22.finiteGraphInTarget` with `ST4.uniformization`. -/
def finiteGraphInTarget {n : ℕ+} (s : Sample n) (a : ℝ≥0) : ST3.DistanceGraph :=
  let M := (representative s.1).1
  let f := fun uv : Vertex M.val × Vertex M.val =>
    ({ first := ST4.uniformization M s.2 (vertexPoint M.val uv.1)
       second := ST4.uniformization M s.2 (vertexPoint M.val uv.2)
       height := a * (graphDistance M.val uv.1 uv.2 : ℝ≥0) } : ST3.GraphPoint)
  { carrier := Set.range f
    isCompact' := (Set.finite_range f).isCompact
    nonempty' := ⟨f ((vertexGraph M.val).connectedComponentMk (root n),
      (vertexGraph M.val).connectedComponentMk (root n)), _, rfl⟩ }

/-- `S22.finiteObservation` with the area, loops and mesh of ST4. -/
def finiteObservation {n : ℕ+} (a : ℝ≥0) (s : Sample n) : ST3.JointWithMesh :=
  (ST3.jointState (ST4.embeddedArea (representative s.1).1 s.2) (finiteGraphInTarget s a)
    (ST4.loopCollection (representative s.1).1 (representative s.1).2 s.2),
    ST4.flagMesh (representative s.1).1 s.2)

def finiteJointMeasure (n : ℕ+) (a : ℝ≥0) : Measure ST3.JointWithMesh :=
  (sampleMeasure n).map (finiteObservation a)

/-- U11.7b, p.212. -/
def U11_7b : Prop :=
  (∀ n : ℕ+, Measurable (@S22.sampledDistance n) ∧
    IsProbabilityMeasure (S22.sampledDistanceLaw n) ∧
    ∀ s : ST1.Sample n, ∀ i : Fin 2,
      ST1.rho (ST4.uniformization (ST1.representative s.1).1 s.2
        (ST1.vertexPoint (ST1.representative s.1).1.val (S22.sampledVertex s i.castSucc)))
        (ST1.targetMark i.castSucc) ≤ ST4.flagMesh (ST1.representative s.1).1 s.2) ∧
  (∀ (n : ℕ+) (a : ℝ≥0), Measurable (@finiteObservation n a) ∧
    IsProbabilityMeasure (finiteJointMeasure n a)) ∧
  (∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    IsProbabilityMeasure (S22.targetDistanceLaw D) ∧
    (∀ᵐ z ∂S22.targetDistanceLaw D, 0 < z) ∧
    0 < S22.calibrationResponse (S22.targetDistanceLaw D) 1 ∧
    S22.calibrationResponse (S22.targetDistanceLaw D) 1 < 1 ∧
    ∀ c : ℝ≥0, Measurable (S22.targetObservation D c) ∧
      IsProbabilityMeasure (S22.targetJointMeasure D c))

/-- E11.22, p.212. -/
def E11_22 : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (b : ℕ → ℝ) (s : ℕ → ℕ) (c : ℝ≥0),
    (∀ n, 0 < b n) → Tendsto s atTop atTop → 0 < c →
    S03.WeakLimit (fun k => finiteJointMeasure ⟨s k+1, Nat.succ_pos _⟩
      (b (s k))⁻¹.toNNReal) (S22.targetJointMeasure D c) →
    S03.WeakLimit (fun k => (S22.sampledDistanceLaw ⟨s k+1, Nat.succ_pos _⟩).map
      (fun y => y/b (s k))) ((S22.targetDistanceLaw D).map (fun z => (c : ℝ)*z))

theorem finiteObservation_eq {n : ℕ+} (a : ℝ≥0) (s : Sample n) :
    finiteObservation a s = ST4.finiteValue a s := rfl

theorem finiteJoint_eq (n : ℕ+) (a : ℝ≥0) : finiteJointMeasure n a = finiteLaw n a := rfl

theorem U11_7b_proved : U11_7b :=
  ⟨fun n => ⟨sampledDistance_measurable n, sampledDistanceLaw_probability n,
      fun s i => vertex_near_mark s i.castSucc⟩,
    fun n a => ⟨P266.finiteObservablesMeasurable n a, finiteLaw_probability n a⟩, target_clause⟩

theorem E11_22_proved : E11_22 := fun _ _ hD b s c hb _ _ hw => moving_limit hD b s c hb hw

#print axioms U11_7b_proved
#print axioms E11_22_proved
end CriticalFK.P418.Repaired
