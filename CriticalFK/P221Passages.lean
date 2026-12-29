import CriticalFK.P221Literature

/-! Paper p. 101: passing from a null family of Jordan cells to finitely many
local passages which can be connected outside a buffered ball. This permits
infinitely many small internal cells. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P221

/-- Cutting a component commutes with first restricting to that component. -/
theorem component_cut {X : Type*} [TopologicalSpace X]
    (D O : Set X) {x : X} (hx : x ∈ D ∩ O) :
    connectedComponentIn (D ∩ O) x =
      connectedComponentIn (connectedComponentIn D x ∩ O) x := by
  apply subset_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    exact subset_inter (connectedComponentIn_mono x inter_subset_left)
      ((connectedComponentIn_subset (D ∩ O) x).trans inter_subset_right)
  · exact connectedComponentIn_mono x (inter_subset_inter_left O
      (connectedComponentIn_subset D x))

/-- Only global components which also reach the outer buffer can contribute
an externally regroupable local component. Each such global component has
finitely many buffered passages by its closed-disk parametrization. -/
theorem finite_external_passages (D : Set ℂ) (z : ℂ) (r R : ℝ) (hrR : r < R)
    (hlarge : (connectedComponentIn D ''
      {x ∈ D ∩ closedBall z r |
        ¬ closure (connectedComponentIn D x) ⊆ ball z R}).Finite)
    (hchart : ∀ x ∈ D, ∃ f : ℂ → ℂ,
      ContinuousOn f (closedBall 0 1) ∧ f '' ball 0 1 = connectedComponentIn D x) :
    let A := D ∩ ball z R
    (connectedComponentIn A ''
      {x ∈ A ∩ closedBall z r |
        ¬ closure (connectedComponentIn A x) ⊆ ball z R}).Finite := by
  let I := connectedComponentIn D ''
    {x ∈ D ∩ closedBall z r | ¬ closure (connectedComponentIn D x) ⊆ ball z R}
  have hf (G : Set ℂ) (hG : G ∈ I) :
      (connectedComponentIn (G ∩ ball z R) ''
        ((G ∩ ball z R) ∩ closedBall z r)).Finite := by
    obtain ⟨x, hx, rfl⟩ := hG
    obtain ⟨f, hf, hfg⟩ := hchart x hx.1.1
    rw [← hfg]
    exact FiniteBufferedComponents_of f hf z r R hrR
  apply (hlarge.biUnion hf).subset
  rintro G ⟨x, hx, rfl⟩
  have hxD : x ∈ D := hx.1.1.1
  have hext : ¬ closure (connectedComponentIn D x) ⊆ ball z R := by
    intro h
    exact hx.2 ((closure_mono (connectedComponentIn_mono x inter_subset_left)).trans h)
  refine mem_iUnion₂.mpr ⟨connectedComponentIn D x,
    ⟨x, ⟨⟨hxD, hx.1.2⟩, hext⟩, rfl⟩, x, ?_, ?_⟩
  · exact ⟨⟨mem_connectedComponentIn hxD, hx.1.1.2⟩, hx.1.2⟩
  · exact (component_cut D (ball z R) hx.1.1).symm

/-- A null family of bounded global components supplies the finite large
family above. A local passage can be arbitrarily thin: the diameter lower
bound comes from crossing the buffer, not from an assumed inradius. -/
theorem finite_external_passages_of_null_family (D : Set ℂ)
    (hD : Bornology.IsBounded D) (z : ℂ) (r R : ℝ) (hrR : r < R)
    (hnull : ∀ ε > 0, (connectedComponentIn D ''
      {x ∈ D | ε ≤ diam (closure (connectedComponentIn D x))}).Finite)
    (hchart : ∀ x ∈ D, ∃ f : ℂ → ℂ,
      ContinuousOn f (closedBall 0 1) ∧ f '' ball 0 1 = connectedComponentIn D x) :
    let A := D ∩ ball z R
    (connectedComponentIn A ''
      {x ∈ A ∩ closedBall z r |
        ¬ closure (connectedComponentIn A x) ⊆ ball z R}).Finite := by
  apply finite_external_passages D z r R hrR _ hchart
  apply (hnull (R - r) (sub_pos.mpr hrR)).subset
  rintro G ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyR⟩ := Set.not_subset.mp hx.2
  refine ⟨x, ⟨hx.1.1, ?_⟩, rfl⟩
  have hlow : R ≤ dist y z := le_of_not_gt hyR
  have hxy : dist y x ≤ diam (closure (connectedComponentIn D x)) :=
    dist_le_diam_of_mem ((hD.subset (connectedComponentIn_subset D x)).closure)
      hy (subset_closure (mem_connectedComponentIn hx.1.1))
  have hxz : dist x z ≤ r := hx.1.2
  have ht := dist_triangle y x z
  linarith

end CriticalFK.P221
