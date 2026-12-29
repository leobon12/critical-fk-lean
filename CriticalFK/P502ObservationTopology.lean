import CriticalFK.I01StatementsFinite
import CriticalFK.P546Loops
import Mathlib.Topology.CompactOpen

/-! Open buffered tests on continuous real-parameter curves. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P502

theorem isOpen_const_set {X : Type*} [TopologicalSpace X] (P : Prop) :
    IsOpen {x : X | P} := by
  by_cases h : P <;> simp [h]

theorem accepts_open {X : Type*} [TopologicalSpace X] (t : S12.BufferedTest X)
    (hp : ∀ i, IsOpen (t.port i)) (hc : IsOpen t.confinement)
    (hs : ∀ q ∈ t.subpaths, IsOpen q.2.2) :
    IsOpen {p : C(ℝ, X) | t.Accepts p} := by
  unfold S12.BufferedTest.Accepts
  simp only [setOf_exists]
  apply isOpen_iUnion
  intro visit
  have hport : IsOpen {p : C(ℝ, X) | ∀ i, visit i ∈ Icc 0 1 ∧ p (visit i) ∈ t.port i} := by
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_const_set _).inter ((hp i).preimage (continuous_eval_const _))
  have hconf : IsOpen {p : C(ℝ, X) | p '' Icc 0 1 ⊆ t.confinement} :=
    by simpa only [mapsTo_iff_image_subset] using
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hc
  have hsub : IsOpen {p : C(ℝ, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
      p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
    have he : {p : C(ℝ, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
        p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} =
        ⋂ q ∈ t.subpaths.toFinset, {p : C(ℝ, X) | q.1 ≤ q.2.1 ∧
          p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
      ext p
      simp
    rw [he]
    apply isOpen_biInter_finset
    intro q hq
    have hr : IsOpen {p : C(ℝ, X) | p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
      simpa only [mapsTo_iff_image_subset] using
        ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (hs q (by simpa using hq))
    exact (isOpen_const_set _).inter hr
  exact (isOpen_const_set _).inter (hport.inter (hconf.inter hsub))

theorem region_open (c : I01.RegionCode) (slack : ℝ) : IsOpen (I01.region c slack) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem tests_open (q k : ℕ) :
    (∀ i, IsOpen ((I01.tests q k).port i)) ∧
    IsOpen (I01.tests q k).confinement ∧
    ∀ s ∈ (I01.tests q k).subpaths, IsOpen s.2.2 := by
  refine ⟨fun _ => region_open _ _, region_open _ _, ?_⟩
  intro s hs
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hs
  split_ifs at ha with h
  · cases Option.some.inj ha
    exact region_open _ _

theorem loops_open (q k : ℕ) : ∀ s ∈ (I01.tests q k).loops, IsOpen s.1 ∧ IsOpen s.2 := by
  intro s hs
  obtain ⟨n, -, A, B, -, -, rfl⟩ := I01.mem_loopRegions.1 hs
  exact ⟨region_open _ _, region_open _ _⟩

/-- Reading a test is a Borel condition on the path; it is not open, since a path near a closed one need not be closed. -/
theorem reads_measurableSet [MeasurableSpace C(ℝ, ST1.Sphere)] [BorelSpace C(ℝ, ST1.Sphere)] (q k : ℕ) :
    MeasurableSet {p : C(ℝ, ST1.Sphere) | (I01.tests q k).Reads p} := by
  have e : {p : C(ℝ, ST1.Sphere) | (I01.tests q k).Reads p} = {p : C(ℝ, ST1.Sphere) | (I01.tests q k).Accepts p} ∩
      ⋂ s ∈ {s | s ∈ (I01.tests q k).loops}, {p : C(ℝ, ST1.Sphere) | S12.Encloses p s.1 s.2} := by
    ext p; simp [S12.BufferedTest.Reads]
  rw [e]
  exact (accepts_open _ (tests_open q k).1 (tests_open q k).2.1 (tests_open q k).2.2).measurableSet.inter
    (.biInter (List.finite_toSet _).countable fun s hs =>
      P546.encloses_measurableSet (loops_open q k s hs).1 (loops_open q k s hs).2)

end CriticalFK.P502
