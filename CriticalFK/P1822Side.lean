import CriticalFK.P1822Gauge
import CriticalFK.P705Areas
import CriticalFK.P705Match

/-! P1822: a side of a loop of the critical sphere is found by its area. So (C) follows from the existence of the side. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1822
open I01 P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- **(C')** The limit cell of a positive node is the closure of a side of a loop, and the node has the area of this side. -/
def NodeHasSide : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ᵐ ω ∂x.primary.law, ∀ e, Node (x.primary.limit ω).tree e → ∃ (i : Occurrence (x.sphere ω).1.1.2) (b : Bool),
    limitCell x ω e = closure (S08.sideDomain (occurrenceLoop i) b) ∧
    ENNReal.ofReal (Real.exp (2 * x.height ω)) *
      ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop i) b) = nodeArea (x.primary.limit ω).tree e

/-- No two different sides have the same area. -/
def SidesApart (y : S09.SphereSample) : Prop := ∀ (i j : Occurrence y.1.2) (b c : Bool),
  (y.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop i) b) =
    (y.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop j) c) →
  S08.sideDomain (occurrenceLoop i) b = S08.sideDomain (occurrenceLoop j) c

theorem sides_apart (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ y ∂S09.sphereSamplingLaw, SidesApart y := by
  filter_upwards [P705.DistinctAreas_of hC h9,P705.half_area hC h9,P192.loops_two_sided h9,P705.good_sample hC h9] with y h1 h2 h3 h4 i j b c h
  have sum (i : Occurrence y.1.2) (b : Bool) := P705.sides_sum (h4.2 i).1 (h4.2 i).2.1 (P192.two_sided_facts (h3 i)).2.1 b
  have hL : occurrenceLoop i = occurrenceLoop j := by
    cases b with
    | false => exact h1 i j c h
    | true =>
      refine h1 i j (!c) ?_
      rw [sum i false, sum j (!c), Bool.not_not]
      exact congrArg (1 - ·) h
  rw [← hL] at h ⊢
  cases b <;> cases c
  · rfl
  · exact absurd h (h2 i)
  · exact absurd h.symm (h2 i)
  · rfl

/-- **(C) from (C').** -/
theorem nodeIsSide_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h : NodeHasSide) : NodeIsSide := by
  intro κ Ω _ x hx
  filter_upwards [h κ Ω x hx,surface_ae hx (sides_apart hC h9)] with ω h1 h2 e he
  obtain ⟨i,b,h3,h4⟩ := h1 e he
  rw [h3]
  congr 1
  ext z
  constructor
  · exact fun hz => ⟨i,b,hz,h4⟩
  · rintro ⟨j,c,hz,h5⟩
    have h6 := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 (h5.trans h4.symm)
    rwa [h2 j i c b h6] at hz

end CriticalFK.P1822
#print axioms CriticalFK.P1822.nodeIsSide_of
