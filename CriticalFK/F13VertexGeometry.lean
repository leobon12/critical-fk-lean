import CriticalFK.ST4GHP

/-! Vertex corners of the flag quotient: equality and injectivity, including loops. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical
namespace CriticalFK.F13

theorem vertex_mk_rotation {n : ℕ+} (σ : ST1.Rotation n) (d : ST1.Dart n) :
    (ST1.vertexGraph σ).connectedComponentMk (σ d) =
      (ST1.vertexGraph σ).connectedComponentMk d := by
  by_cases h : σ d = d
  · rw [h]
  · apply SimpleGraph.ConnectedComponent.eq.mpr
    exact SimpleGraph.Adj.reachable ⟨h, Or.inr rfl⟩

/-- Reading the vertex label only at primal corners survives every gluing. -/
def cornerVertexLabel {n : ℕ+} (σ : ST1.Rotation n)
    (q : ST1.Flag n × ST1.Triangle) : Option (ST1.Vertex σ) :=
  if q.2 = ST1.triangleCorner 0 then some ((ST1.vertexGraph σ).connectedComponentMk q.1.1)
  else none

theorem cornerVertexLabel_gluing {n : ℕ+} (σ : ST1.Rotation n)
    {q r : ST1.Flag n × ST1.Triangle} (h : ST1.FlagGluing σ q r) :
    cornerVertexLabel σ q = cornerVertexLabel σ r := by
  obtain ⟨i, hi, rfl⟩ := h
  by_cases hp : q.2 = ST1.triangleCorner 0
  · simp only [cornerVertexLabel, hp, ↓reduceIte]
    congr 1
    fin_cases i
    · norm_num [hp, ST1.barycentric, ST1.triangleCorner] at hi
    · cases hb : q.1.2
      · simpa [ST1.across, hb] using (vertex_mk_rotation σ q.1.1).symm
      · have hσ := vertex_mk_rotation σ (σ.symm q.1.1)
        simpa [ST1.across, hb] using hσ
    · simp [ST1.across]
  · simp [cornerVertexLabel, hp]

def vertexLabel {n : ℕ+} (σ : ST1.Rotation n) :
    ST1.FlagSphere σ → Option (ST1.Vertex σ) :=
  Quotient.lift (cornerVertexLabel σ) (by
    intro q r h
    induction h with
    | rel q r h => exact cornerVertexLabel_gluing σ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih')

theorem vertexPoint_injective {n : ℕ+} (σ : ST1.Rotation n) :
    Function.Injective (ST4.vertexPoint σ) := by
  intro u v h
  have hh := congrArg (vertexLabel σ) h
  simp only [vertexLabel, ST4.vertexPoint, ST1.flagInclusion, Quotient.lift_mk,
    cornerVertexLabel, ↓reduceIte] at hh
  change some ((ST1.vertexGraph σ).connectedComponentMk u.out) =
    some ((ST1.vertexGraph σ).connectedComponentMk v.out) at hh
  have hu : (ST1.vertexGraph σ).connectedComponentMk u.out = u := Quot.out_eq u
  have hv : (ST1.vertexGraph σ).connectedComponentMk v.out = v := Quot.out_eq v
  simpa only [hu, hv, Option.some.injEq] using hh

theorem corner_bit_eq {n : ℕ+} (σ : ST1.Rotation n) (d : ST1.Dart n) (b : Bool) :
    ST1.flagInclusion σ (d, b) (ST1.triangleCorner 0) =
      ST1.flagInclusion σ (d, false) (ST1.triangleCorner 0) := by
  cases b
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨2, ?_, ?_⟩
    · norm_num [ST1.barycentric, ST1.triangleCorner]
    · simp [ST1.across]

theorem corner_rotation_eq {n : ℕ+} (σ : ST1.Rotation n) (d : ST1.Dart n) :
    ST1.flagInclusion σ (d, false) (ST1.triangleCorner 0) =
      ST1.flagInclusion σ (σ d, false) (ST1.triangleCorner 0) := by
  calc
    _ = ST1.flagInclusion σ (σ d, true) (ST1.triangleCorner 0) := by
      apply Quotient.sound
      apply Relation.EqvGen.rel
      refine ⟨1, ?_, ?_⟩
      · norm_num [ST1.barycentric, ST1.triangleCorner]
      · simp [ST1.across]
    _ = _ := corner_bit_eq σ (σ d) true

theorem corner_eq_of_reachable {n : ℕ+} (σ : ST1.Rotation n)
    {d e : ST1.Dart n} (h : (ST1.vertexGraph σ).Reachable d e) :
    ST1.flagInclusion σ (d, false) (ST1.triangleCorner 0) =
      ST1.flagInclusion σ (e, false) (ST1.triangleCorner 0) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    apply Eq.trans _ ih
    rcases huv.2 with h | h
    · simpa only [h] using corner_rotation_eq σ u
    · simpa only [h] using (corner_rotation_eq σ v).symm

theorem vertexPoint_mk {n : ℕ+} (σ : ST1.Rotation n) (d : ST1.Dart n) (b : Bool) :
    ST4.vertexPoint σ ((ST1.vertexGraph σ).connectedComponentMk d) =
      ST1.flagInclusion σ (d, b) (ST1.triangleCorner 0) := by
  apply Eq.trans _ (corner_bit_eq σ d b).symm
  apply corner_eq_of_reachable
  apply SimpleGraph.ConnectedComponent.eq.mp
  exact Quot.out_eq _

end CriticalFK.F13
