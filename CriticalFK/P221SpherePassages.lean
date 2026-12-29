import CriticalFK.P221Literature
import CriticalFK.P221Passages
import CriticalFK.S10DefsLayers
import IGBlueprint.Lib.HydroTrack

/-! The closed-disk passage argument in the sphere, including the exterior
side containing the coordinate pole. Paper p. 101, second proof paragraph.
Only the observation buffer must stay in the plane chart. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221

theorem finite_components_from_patches_general {X I : Type*} [TopologicalSpace X]
    (A B : Set X) {T : Set I} (hT : T.Finite) (P : I → Set X)
    (hcov : A ∩ B ⊆ ⋃ i ∈ T, P i)
    (hP : ∀ i ∈ T, IsPreconnected (P i) ∧ P i ⊆ A) :
    (connectedComponentIn A '' (A ∩ B)).Finite := by
  have hlocal : ∀ i ∈ T, (connectedComponentIn A '' P i).Finite := by
    intro i hi
    apply Set.Subsingleton.finite
    rintro C ⟨x, hx, rfl⟩ D ⟨y, hy, rfl⟩
    exact connectedComponentIn_eq
      ((hP i hi).1.subset_connectedComponentIn hx (hP i hi).2 hy)
  apply (hT.biUnion hlocal).subset
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion₂.mpr ⟨i, hi, x, hxi, rfl⟩

/-- A closed observation set contained in an open buffer gives finitely
many passages through a continuous disk image in any topological target. -/
theorem finite_buffered_disk_image {X : Type*} [TopologicalSpace X]
    (f : ℂ → X) (hf : ContinuousOn f (closedBall 0 1))
    (K O : Set X) (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    let A := (f '' ball 0 1) ∩ O
    (connectedComponentIn A '' (A ∩ K)).Finite := by
  let S := closedBall (0 : ℂ) 1 ∩ f ⁻¹' K
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall hK) inter_subset_left
  have he (y : S) : ∃ ε > 0, ball y.val ε ∩ closedBall 0 1 ⊆ f ⁻¹' O :=
    Metric.mem_nhdsWithin_iff.mp
      ((hf y.val y.property.1).eventually (hO.mem_nhds (hKO y.property.2)))
  choose ε hε hεO using he
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun y : S => ball y.val (ε y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr
      ⟨⟨y, hy⟩, mem_ball_self (hε ⟨y, hy⟩)⟩)
  let Q (i : S) := ball (0 : ℂ) 1 ∩ ball i.val (ε i)
  let A := (f '' ball 0 1) ∩ O
  apply finite_components_from_patches_general A K T.finite_toSet (fun i => f '' Q i)
  · rintro _ ⟨⟨⟨y, hy, rfl⟩, _⟩, hfy⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hT ⟨ball_subset_closedBall hy, hfy⟩)
    exact mem_iUnion₂.mpr ⟨i, hi, y, ⟨hy, hyi⟩, rfl⟩
  · intro i _
    refine ⟨((convex_ball (0 : ℂ) 1).inter (convex_ball i.val (ε i))).isPreconnected.image
      f (hf.mono (fun _ h => ball_subset_closedBall h.1)), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, hεO i ⟨hy.2, ball_subset_closedBall hy.1⟩⟩

theorem jordan_sphere_parametrization (D : Set Sph) (hD : JordanDisk D) :
    ∃ f : ℂ → Sph, ContinuousOn f (closedBall 0 1) ∧ f '' ball 0 1 = D := by
  obtain ⟨F, hF, _⟩ := hD
  have hcl : closure disc = pt '' closedBall 0 1 := by
    change closure (pt '' ball (0 : ℂ) 1) = _
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    apply subset_antisymm
    · apply closure_minimal (image_mono subset_closure)
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  refine ⟨F ∘ pt, hF.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => hcl ▸ mem_image_of_mem pt hz), ?_⟩
  rw [image_comp]
  exact hF.1.2.2.1.image_eq

theorem finite_spherical_jordan_passages (D : Set Sph) (hD : JordanDisk D)
    (K O : Set Sph) (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    (connectedComponentIn (D ∩ O) '' ((D ∩ O) ∩ K)).Finite := by
  obtain ⟨f, hf, he⟩ := jordan_sphere_parametrization D hD
  rw [← he]
  exact finite_buffered_disk_image f hf K O hK hO hKO

/-- In particular, an exterior spherical Jordan disk has finitely many
planar buffered passages. No boundedness or exclusion of the pole in D is
assumed. -/
theorem finite_planar_jordan_passages (D : Set Sph) (hD : JordanDisk D)
    (z : ℂ) (r R : ℝ) (hrR : r < R) :
    let A := pt ⁻¹' D ∩ ball z R
    (connectedComponentIn A '' (A ∩ closedBall z r)).Finite := by
  let A := pt ⁻¹' D ∩ ball z R
  have he : pt '' A = D ∩ pt '' ball z R := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.1, v, hv.2, rfl⟩
    · rintro ⟨hw, v, hv, rfl⟩
      exact ⟨v, ⟨hw, hv⟩, rfl⟩
  have hf := finite_spherical_jordan_passages D hD (pt '' closedBall z r)
    (pt '' ball z R)
    ((isCompact_closedBall z r).image OnePoint.continuous_coe).isClosed
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    (image_mono (closedBall_subset_ball hrR))
  apply (hf.image (fun L : Set Sph => pt ⁻¹' L)).subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨connectedComponentIn (D ∩ pt '' ball z R) (pt x),
    ⟨pt x, ⟨?_, mem_image_of_mem pt hx.2⟩, rfl⟩, ?_⟩
  · rw [← he]
    exact mem_image_of_mem pt hx.1
  · rw [← he, ← IGBlueprint.Lib.HydroTrack.pt_image_connectedComponentIn]
    exact preimage_image_eq _ OnePoint.coe_injective

/-- The finite macroscopic family may be supplied in a spherical chart;
none of its members is required to be bounded in plane coordinates. -/
theorem finite_external_passages_of_spherical_charts (D : Set ℂ)
    (z : ℂ) (r R : ℝ) (hrR : r < R)
    (hlarge : (connectedComponentIn D ''
      {x ∈ D ∩ closedBall z r |
        ¬ closure (connectedComponentIn D x) ⊆ ball z R}).Finite)
    (hchart : ∀ x ∈ D, ∃ G : Set Sph,
      JordanDisk G ∧ pt ⁻¹' G = connectedComponentIn D x) :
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
    obtain ⟨S, hS, he⟩ := hchart x hx.1.1
    rw [← he]
    exact finite_planar_jordan_passages S hS z r R hrR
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

end CriticalFK.P221
