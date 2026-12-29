import CriticalFK.I01StatementsTrunks
import CriticalFK.P266Geometry

/-! Moving the three area marks changes the coordinate homeomorphism, not
the finite incidence data. All uniformization facts below are proved from
P266, without using the open ST1 uniformization lemmas. -/
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P508
open I01

theorem measurable_sigma {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {f : (Σ i, X i) → Y} (h : ∀ i, Measurable (fun x => f ⟨i,x⟩)) :
    Measurable f := by
  intro s hs
  change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro i
  exact h i hs

theorem uniformization_continuous {n : ℕ+} (M : ST1.PlanarMap n) :
    Continuous (fun p : ST1.MarkTriple M.val × ST1.FlagSphere M.val =>
      ST4.uniformization M p.1 p.2) := by
  exact P266.uniformization_jointly_continuous M

def placement {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    ST1.FlagSphere M.val ≃ₜ ST1.Sphere :=
  P266.normed (P266.exists_normed M).choose x

theorem placement_apply {n : ℕ+} (M : ST1.PlanarMap n)
    (x : ST1.MarkTriple M.val) (p : ST1.FlagSphere M.val) :
    placement M x p = ST4.uniformization M x p := by
  exact congrFun (((P266.exists_normed M).choose_spec x).2 _
    (ST4.uniformization_spec_of P266.uniformizationExists M x)).symm p

theorem location_measurable (n : ℕ) (u : S19.FiniteDart n) :
    Measurable (fun s : S19.FiniteSample n => S19.location s u) := by
  apply measurable_sigma
  intro c
  unfold S19.location
  exact ((uniformization_continuous (ST1.representative c).1).comp
    (continuous_id.prodMk (continuous_const (y := ST1.vertexPoint
      (ST1.representative c).1.val
      ((ST1.vertexGraph (ST1.representative c).1.val).connectedComponentMk u))))).measurable

theorem primalDistance_measurable (n : ℕ) (u v : S19.FiniteDart n) :
    Measurable (fun s : S19.FiniteSample n => S19.primalDistance s u v) := by
  apply measurable_sigma
  intro c
  exact measurable_const (a := (ST1.graphDistance (ST1.representative c).1.val
    ((ST1.vertexGraph (ST1.representative c).1.val).connectedComponentMk u)
    ((ST1.vertexGraph (ST1.representative c).1.val).connectedComponentMk v) : ℝ))

theorem endpointFailure_measurable (b : ℕ → ℝ) (n : ℕ) (r ε : ℝ) :
    MeasurableSet (S19.EndpointFailure b n r ε) := by
  simp only [S19.EndpointFailure, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.iUnion
  intro v
  exact (measurableSet_le ((location_measurable n u).dist
    (location_measurable n v)) measurable_const).inter
      (measurableSet_lt measurable_const (primalDistance_measurable n u v))

end CriticalFK.P508
