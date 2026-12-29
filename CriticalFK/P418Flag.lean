import CriticalFK.P266Observables
import CriticalFK.S22DefsJoint

/-! P418: the flag of a sampled point and its primal vertex, p.212. No hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

theorem find_measurable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] (S : T → Set X)
    (hS : ∀ t, MeasurableSet (S t)) (d : T) (l : List T) :
    Measurable fun x => (l.find? (fun t => decide (x ∈ S t))).getD d := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have h : (fun x => ((a :: l).find? (fun t => decide (x ∈ S t))).getD d) =
        fun x => if x ∈ S a then a else (l.find? (fun t => decide (x ∈ S t))).getD d := by
      funext x
      by_cases hx : x ∈ S a <;> simp [hx]
    rw [h]
    exact Measurable.ite (hS a) measurable_const ih

variable {n : ℕ+}

theorem flagRange_measurable (σ : Rotation n) (t : ST1.Flag n) :
    MeasurableSet (range (flagInclusion σ t)) := by
  have := P70.flagSphere_t2 σ
  exact (isCompact_range (P84.inclusion_continuous σ t)).measurableSet

theorem containingFlag_measurable (M : PlanarMap n) : Measurable (S22.containingFlag M) :=
  find_measurable (fun t => range (flagInclusion M.val t)) (flagRange_measurable M.val) _ _

theorem containingFlag_mem (M : PlanarMap n) (x : FlagSphere M.val) :
    x ∈ range (flagInclusion M.val (S22.containingFlag M x)) := by
  unfold S22.containingFlag
  cases h : (Finset.univ : Finset (ST1.Flag n)).toList.find?
      (fun t => decide (x ∈ range (flagInclusion M.val t))) with
  | some t => simpa using List.find?_some h
  | none =>
    obtain ⟨⟨t, p⟩, rfl⟩ := Quotient.exists_rep x
    have := List.find?_eq_none.mp h t (by simp)
    exact (this (decide_eq_true ⟨p, rfl⟩)).elim

/-- All darts of a vertex, on both sides, have one corner. -/
theorem corner_rotate (σ : Rotation n) (d : Dart n) :
    flagInclusion σ (d, false) (triangleCorner 0) = flagInclusion σ (d, true) (triangleCorner 0) := by
  apply Quotient.sound
  refine Relation.EqvGen.rel _ _ ⟨2, ?_, ?_⟩
  · simp [barycentric, triangleCorner]
  · simp [across]

theorem corner_next (σ : Rotation n) (d : Dart n) :
    flagInclusion σ (d, false) (triangleCorner 0) =
      flagInclusion σ (σ d, false) (triangleCorner 0) := by
  rw [corner_rotate σ (σ d)]
  apply Quotient.sound
  refine Relation.EqvGen.rel _ _ ⟨1, ?_, ?_⟩
  · simp [barycentric, triangleCorner]
  · simp [across]

theorem corner_flag (σ : Rotation n) (t : ST1.Flag n) :
    flagInclusion σ t (triangleCorner 0) = flagInclusion σ (t.1, false) (triangleCorner 0) := by
  obtain ⟨d, b⟩ := t
  cases b
  · rfl
  · exact (corner_rotate σ d).symm

theorem vertexPoint_mk (σ : Rotation n) (d : Dart n) :
    vertexPoint σ ((vertexGraph σ).connectedComponentMk d) =
      flagInclusion σ (d, false) (triangleCorner 0) := by
  have h : (vertexGraph σ).Reachable (Quot.out ((vertexGraph σ).connectedComponentMk d)) d :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  have hs : ∀ a b, (vertexGraph σ).Reachable a b →
      flagInclusion σ (a, false) (triangleCorner 0) = flagInclusion σ (b, false) (triangleCorner 0) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih =>
      refine Eq.trans ?_ ih
      rcases h.2 with h | h
      · rw [← h]; exact corner_next σ _
      · rw [← h]; exact (corner_next σ _).symm
  exact hs _ _ h

/-- The vertex of the flag of `x` lies on that flag. -/
theorem vertex_on_flag (M : PlanarMap n) (x : FlagSphere M.val) :
    vertexPoint M.val ((vertexGraph M.val).connectedComponentMk (S22.containingFlag M x).1) =
      flagInclusion M.val (S22.containingFlag M x) (triangleCorner 0) := by
  rw [vertexPoint_mk, ← corner_flag]

theorem sigma_measurable {Y : Type*} [MeasurableSpace Y] {f : ST1.Sample n → Y}
    (h : ∀ c, Measurable fun x => f ⟨c, x⟩) : Measurable f := by
  intro s hs
  change MeasurableSet[⨅ c, MeasurableSpace.map (Sigma.mk c) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  exact fun c => h c hs

theorem pair_measurable {X T Y : Type*} [MeasurableSpace X] [MeasurableSpace T] [Finite T]
    [MeasurableSingletonClass T] [MeasurableSpace Y] {f g : X → T} (hf : Measurable f)
    (hg : Measurable g) (F : T → T → Y) : Measurable fun x => F (f x) (g x) :=
  (measurable_of_finite fun p : T × T => F p.1 p.2).comp (hf.prodMk hg)

theorem markFlag_measurable (M : PlanarMap n) (i : Fin 3) :
    Measurable fun x : MarkTriple M.val => S22.containingFlag M (x.val i) :=
  (containingFlag_measurable M).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

end CriticalFK.P418
