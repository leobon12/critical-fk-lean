import CriticalFK.P1013Defs
import CriticalFK.P801Witness
import CriticalFK.P202SideWindow

/-! The bounded branch of P1013.Gap2. Every realization has the required
null carpets and sign multiplicities; the pole cannot occur in its root. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1076
open S10 P801 P1013

theorem pole_not_mem_of_bounded {A : Set ST3.Sphere} (hA : IsOpen A)
    (hb : Bornology.IsBounded (pt ⁻¹' A)) : pole ∉ A := by
  intro hp
  obtain ⟨n, hn⟩ := P209.exists_far hA hp
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let t : ℝ := max (n : ℝ) R + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht]
  have hz := hR (hn (show (n : ℝ) ≤ ‖(t : ℂ)‖ by
    rw [he]; dsimp [t]; linarith [le_max_left (n : ℝ) R]))
  rw [Metric.mem_closedBall, dist_zero_right, he] at hz
  dsimp [t] at hz
  linarith [le_max_right (n : ℝ) R]

theorem open_eq_onSphere_of_bounded {A : Set ST3.Sphere} (hA : IsOpen A)
    {U : Window} (hU : Bornology.IsBounded (points U))
    (he : points U = pt ⁻¹' A) : A = onSphere U := by
  have hp := pole_not_mem_of_bounded hA (he ▸ hU)
  ext x
  cases x using OnePoint.rec with
  | infty => simp only [show (OnePoint.infty : ST3.Sphere) = pole from rfl,
      hp, false_iff]; rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  | coe z =>
    change z ∈ pt ⁻¹' A ↔ pt z ∈ pt '' points U
    rw [← he]
    exact OnePoint.coe_injective.mem_set_image.symm

theorem realizes_active {U : Window} {c : ℝ} {h : Fld U} {D : JordanHierarchy}
    (hd : RealizesHierarchy (diskHierarchy U c h) D) (a : Address) :
    D.tree.active a ↔ S43.ActiveNode U c h a := by
  simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq] using hd.1 a

theorem regular_of_realizes {U : Window} {c : ℝ} {h : Fld U} {D : JordanHierarchy}
    (hd : RealizesHierarchy (diskHierarchy U c h) D)
    (hn : ∀ a, S43.ActiveNode U c h a →
      volume ((S43.nodeLayer U c h a).trace ∩ points (S43.nodeState U c h a).1) = 0)
    (hs : ∀ a, S43.ActiveNode U c h a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.Infinite {i : ℕ | S43.ActiveNode U c h (i :: a) ∧
        (S43.nodeState U c h (i :: a)).2 =
          (S43.nodeState U c h a).2 + σ * (2 * heightGap)}) : TreeRegular D := by
  constructor
  · intro a ha
    apply measure_mono_null (t := (S43.nodeLayer U c h a).trace ∩
      points (S43.nodeState U c h a).1) ?_ (hn a ((realizes_active hd a).1 ha))
    intro z hz
    have hzU : z ∈ points (S43.nodeState U c h a).1 :=
      (hd.2.1 a ha).symm ▸ hz.1
    refine ⟨?_, hzU⟩
    by_contra hzt
    obtain ⟨i, hi⟩ := P201.exists_cell_iff.2 (show z ∈
      P201.off (S43.nodeState U c h a).1 (S43.nodeLayer U c h a) from ⟨hzU, hzt⟩)
    have hidx : CellIndex (S43.nodeState U c h a).1 (S43.nodeLayer U c h a) i := by
      by_contra hnot
      simp only [cell, ite_eq_right hnot, win, points, interior_empty] at hi
      exact hi
    have hia : D.tree.active (i :: a) :=
      (realizes_active hd _).2 ⟨(realizes_active hd a).1 ha, hidx⟩
    have hi' : z ∈ pt ⁻¹' D.tree.domain (i :: a) := by
      rw [← hd.2.1 (i :: a) hia]
      exact hi
    apply hz.2
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hia, hi'⟩⟩
  · intro a ha σ hσ
    apply (hs a ((realizes_active hd a).1 ha) σ hσ).mono
    rintro i ⟨hi, he⟩
    have hia := (realizes_active hd _).2 hi
    refine ⟨hia, ?_⟩
    rw [hd.2.2 (i :: a) hia, hd.2.2 a ha]
    exact he

theorem ae_node_null (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U)
    (c : ℝ) : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ a, S43.ActiveNode U c h a →
      volume ((S43.nodeLayer U c h a).trace ∩ points (S43.nodeState U c h a).1) = 0 := by
  filter_upwards [P38.ae_all_node_properties_null hF.1 (P38.null_rootRegular hF.1)
    (fun _ hV b => P38.ae_rootRegular hF.1 hV b) hU c] with h hh a ha
  simpa only [P38.s43_nodeLayer, P38.s43_nodeState, P38.rootLayer,
    P38.nodeLayer, P202.restrict_self] using
    (hh a ((P38.s43_activeNode U c h a).1 ha)).2.2.1

/-- The root equality is recovered from boundedness and openness, not
assumed from the planar-preimage clause of RealizesHierarchy. -/
theorem ae_disk_regular (hF : S43.U6_1a) (hB : BoundaryComparison)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∃ D : JordanHierarchy,
      D.tree.domain [] = onSphere U ∧
      RealizesHierarchy (diskHierarchy U c h) D ∧ TreeRegular D := by
  filter_upwards [ae_diskHierarchy_realized hF hU c, ae_node_null hF hU c,
    hB.1 U hU c] with h ⟨D, hd⟩ hn hs
  refine ⟨D, ?_, hd, regular_of_realizes hd hn hs⟩
  exact open_eq_onSphere_of_bounded (D.tree.isOpen []) hU.2
    (hd.2.1 [] D.root_active)

#print axioms ae_node_null
#print axioms ae_disk_regular
end CriticalFK.P1076
