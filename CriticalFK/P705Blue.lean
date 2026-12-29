import CriticalFK.P705Areas
import CriticalFK.P705Companion
import CriticalFK.P539Volume
import CriticalFK.P539Sides

/-! P705: the position of the marks 0 and 2 with respect to the central loop passes to the limit (`SidesLimit`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3 S09 P539

/-- What is used of the limit: a good sample whose central loop is one of the loops. -/
def GoodMarked (S : SphereMarked) : Prop :=
  GoodSample S.1 ∧ (∃ i : Occurrence S.1.1.2, occurrenceLoop i = S.2.1) ∧
    ∀ i : Occurrence S.1.1.2, (S.1.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 ∧
      (∀ b, 0 < (S.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) b)) ∧
      (S.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) false) ≠
        (S.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) true)

theorem good_marked (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ S ∂sphereMarkedLaw, GoodMarked S := by
  have h1 : ∀ᵐ y ∂sphereSamplingLaw, ∀ i : Occurrence y.1.2, (y.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 ∧
      ∀ b, 0 < (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) b) :=
    (P192.loops_two_sided h9).mono fun y hy i => (P192.two_sided_facts (hy i)).2
  filter_upwards [P192.marked_of_sample (good_sample hC h9), P192.marked_is_loop, P192.marked_of_sample h1,
    P192.marked_of_sample (half_area hC h9)] with S a b c d
  exact ⟨a, b, fun i => ⟨(c i).1, (c i).2, d i⟩⟩

/-- For the free maps the opposite ends are seen in the finite maps from some index on. -/
theorem SidesLimit_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : SidesLimit := by
  intro Ω _ y hy
  filter_upwards [hy.1.2.2.2.2.2, free_ae hy (p := fun S => GoodMarked S ∧ S.2.2 = false)
    ((good_marked hC h9).mono fun S h1 h2 => ⟨h1, h2⟩)] with ω h1 ⟨⟨h2, ⟨i, hi⟩, _⟩, h3⟩
  obtain ⟨-, -, -, -, h4, ⟨η, h5, h6⟩, -⟩ := h1
  have h7 := h2.2 i
  rw [hi] at h7
  exact ends_limit (z := fun j => y.primary.finite j ω) h3 h7.1 h7.2.1 h7.2.2.1 h7.2.2.2
    (H := y.primary.placement ω) h5 h6 h4

end CriticalFK.P705
#print axioms CriticalFK.P705.SidesLimit_of
