import CriticalFK.P1827Chain
import CriticalFK.P704Defs

/-! P1827: the number `mainBlue` of the finite maps converges to the blue area of the most even loop of the limit, for
every colouring of the limit loops with the alternation rule whose central loop has the bounded side blue. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open S09 S03 ST1 P539

/-- The blue side of any loop, seen in a placement, is one of the two sides. -/
theorem blue_side {x : FiniteSample} {H : Source x ≃ₜ Sph} {I : SourceLoop x} {η : ST3.ParametrizedLoop}
    (h : Function.Injective η ∧ range η = H '' tr x I) (hi : (OnePoint.infty : ST3.Sphere) ∉ (ST3.loopOf η).trace) :
    ∃ c, H '' blueSide (representative x.2.1) I = S08.sideDomain (ST3.loopOf η) c := by
  have hs : (ST3.loopOf η).IsSimple := ⟨η, rfl, h.1⟩
  have h2 := P495.sideDomains_twoSides hs hi
  set M := representative x.2.1
  have hx : flagInclusion M.1.val I.out (triangleCorner 0) ∈ (interfaceTrace M.1.val M.2 I)ᶜ := P539.corner_off M I _
  have hT : (ST3.loopOf η).trace = H '' interfaceTrace M.1.val M.2 I := (ST3.trace_loopOf η).trans h.2
  have h3 : H '' blueSide M I = connectedComponentIn (ST3.loopOf η).traceᶜ
      (H (flagInclusion M.1.val I.out (triangleCorner 0))) :=
    (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T
      (H (flagInclusion M.1.val I.out (triangleCorner 0))))
        ((image_compl_eq H.bijective).trans (congrArg compl hT.symm)))
  have h4 : H (flagInclusion M.1.val I.out (triangleCorner 0)) ∉ (ST3.loopOf η).trace := by
    rw [hT]; exact fun h5 => hx ((H.injective.mem_set_image).1 h5)
  obtain ⟨c, hc⟩ := side_exists hs hi h4
  refine ⟨c, h3.trans ?_⟩
  cases c
  · exact h2.compA hc
  · exact h2.symm.compA hc

def even (a : ℝ) : ℝ := min a (1 - a)

theorem even_continuous : Continuous even := by unfold even; fun_prop

/-- Area of the side b of the loop i. -/
def sideMass (s : SphereSample) (i : ST3.Occurrence s.1.2) (b : Bool) : ℝ :=
  ((s.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop i) b)).toReal

/-- The loop i cuts the sphere more evenly than all others. -/
def MostEven (s : SphereSample) (i : ST3.Occurrence s.1.2) : Prop :=
  0 < even (sideMass s i false) ∧ ∀ j, j ≠ i → even (sideMass s j false) < even (sideMass s i false)

/-- The alternation rule: loops with nothing between them face each other with sides of one colour; `col i` is the blue side. -/
def Alternates {Γ : ST3.LoopCollection} (col : ST3.Occurrence Γ → Bool) : Prop :=
  ∀ i j, i ≠ j → between i j = ∅ → ∀ c d, (ST3.occurrenceLoop j).trace ⊆ S08.sideDomain (ST3.occurrenceLoop i) c →
    (ST3.occurrenceLoop i).trace ⊆ S08.sideDomain (ST3.occurrenceLoop j) d → (col i = c ↔ col j = d)

/-- A connected set off a loop lies on one side. -/
theorem conn_side {L : ST3.Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) {S : Set ST3.Sphere}
    (hS : IsConnected S) (hd : Disjoint S L.trace) : ∃ c, S ⊆ S08.sideDomain L c := by
  obtain ⟨p, hp⟩ := hS.nonempty
  have T := P495.sideDomains_twoSides hs hi
  obtain ⟨c, hc⟩ := side_exists hs hi (disjoint_left.1 hd hp)
  refine ⟨c, fun q hq => ?_⟩
  have h1 : q ∈ connectedComponentIn L.traceᶜ p := joins_of hS.isPreconnected hd hp hq
  cases c
  · rwa [T.compA hc] at h1
  · rwa [T.symm.compA hc] at h1

/-- A small loop is far from even. -/
theorem even_small {μ : Measure ST3.Sphere} [IsProbabilityMeasure μ] {r ε : ℝ} (hsm : ∀ z, μ (Metric.closedBall z r) < ENNReal.ofReal ε)
    {S : Set ST3.Sphere} (hSm : MeasurableSet S) (h : ∃ z, S ⊆ Metric.closedBall z r ∨ Sᶜ ⊆ Metric.closedBall z r) : even (μ S).toReal < ε := by
  obtain ⟨z, h | h⟩ := h
  · exact (min_le_left _ _).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 ((measure_mono h).trans_lt (hsm z)))
  · refine (min_le_right _ _).trans_lt ?_
    have h1 := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 ((measure_mono h).trans_lt (hsm z))
    have h2 := probReal_compl_eq_one_sub (μ := μ) hSm
    simp only [Measure.real] at h2
    rwa [← h2]

theorem mainBlue_eq {x : P704.Bare} {I : ST1.Interface (representative x.2.1).1.val (representative x.2.1).2}
    (h : ∀ K, K ≠ I → even (blueArea (representative x.2.1) K) < even (blueArea (representative x.2.1) I)) :
    P704.mainBlue x = blueArea (representative x.2.1) I := by
  unfold P704.mainBlue
  have : {a | ∃ L, a = blueArea (representative x.2.1) L ∧ ∀ L', min (blueArea (representative x.2.1) L')
      (1 - blueArea (representative x.2.1) L') ≤ min a (1 - a)} = {blueArea (representative x.2.1) I} := by
    ext a
    constructor
    · rintro ⟨L, rfl, hL⟩
      by_cases hLI : L = I
      · rw [hLI]; rfl
      · exact absurd (hL I) (not_le.2 (h L hLI))
    · rintro rfl
      refine ⟨I, rfl, fun L' => ?_⟩
      by_cases hLI : L' = I
      · rw [hLI]
      · exact (h L' hLI).le
  exact (congrArg sInf this).trans (csInf_singleton _)

end CriticalFK.P1827
#print axioms CriticalFK.P1827.mainBlue_eq
#print axioms CriticalFK.P1827.blue_side
