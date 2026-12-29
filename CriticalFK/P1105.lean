import CriticalFK.P1105Charts
import CriticalFK.P1007
import CriticalFK.P615Plane
import CriticalFK.P615Chart
import CriticalFK.P612DiskMatch
import CriticalFK.P613NestedGeometry
import IGBlueprint.Lib.N72_5FinLap

/-! P1105: a simple spherical rim inside the open root disk is the exposed
boundary of the marked cell, and it surrounds the mark. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1105
open S49 ST3 P719 P889 InteractingSLE.WangWu

/-- The spherical boundary of the half-plane is the image of the unit circle. -/
theorem rootChart_edge {w : ℂ} (hw : w ∈ H) :
    P612.rootChart w hw '' (pt '' sphere (0 : ℂ) 1) = frontier half := by
  rw [← Lib.N72_5Fin.frontier_disc_eq, (P612.rootChart w hw).image_frontier,
    P612.rootChart_disc hw]

theorem rootChart_ball {w : ℂ} (hw : w ∈ H) :
    P612.rootChart w hw '' (pt '' closedBall (0 : ℂ) 1) = closure half := by
  rw [← Lib.N77_2Fin.closure_disc_eq]
  exact P612.rootChart_closed hw

/-- A plane map which embeds the closed disk in the open disk, fixes zero and is
holomorphic inside gives the ring chart of the image of the circle. -/
theorem boundary_of_embedding {f : ℂ → ℂ} {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ S43.disk 1) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
    (h0 : f 0 = 0) (he : flat L.trace = f '' sphere 0 1) :
    (L.trace ⊆ pt '' points pWin ∧ S08.surroundsZero L) ∧ Boundary f L := by
  have hp : pole ∉ L.trace := fun h => OnePoint.infty_notMem_image_coe (hsub h)
  have hin : f '' ball 0 1 = flat (loopInterior L) := by
    rw [P613.flat_inner_eq hs hp, he, P615.cell_eq hc hi]
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hzero : ∀ u ∈ closedBall (0 : ℂ) 1, f u = 0 → u = 0 := fun u hu h =>
    hi hu hz (h.trans h0.symm)
  have hr : ring 0 = ball (0 : ℂ) 1 \ {0} := by
    ext u
    simp only [ring, mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, norm_pos_iff]
    exact and_comm
  have hb : S04.boundaryCircle = sphere (0 : ℂ) 1 := by
    ext u
    simp only [S04.boundaryCircle, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  have hu : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    rw [hr, hb]
    exact union_subset (sdiff_subset.trans ball_subset_closedBall) sphere_subset_closedBall
  refine ⟨⟨fun z hzL => ?_, ?_⟩, ⟨le_rfl, one_pos⟩, ?_, hc.mono hu, hi.mono hu, ?_, ?_, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hsub hzL
    have hwL : w ∈ f '' sphere 0 1 := he ▸ hzL
    refine ⟨w, ?_, rfl⟩
    rw [P615.points_ringWin, hr]
    refine ⟨hw, ?_⟩
    rintro rfl
    obtain ⟨u, hu1, hu2⟩ := hwL
    rw [hzero u (sphere_subset_closedBall hu1) hu2] at hu1
    simp at hu1
  · change (0 : ℂ) ∈ flat (loopInterior L)
    rw [← hin]
    exact ⟨0, by simp, h0⟩
  · rw [hr]
    exact hd.mono sdiff_subset
  · rw [inside, ← hin, hr]
    ext z
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨mem_image_of_mem f hu1, fun h => hu2 (hzero u (ball_subset_closedBall hu1) h)⟩
    · rintro ⟨⟨u, hu1, rfl⟩, hu2⟩
      exact ⟨u, ⟨hu1, fun h => hu2 (by rw [mem_singleton_iff.1 h]; exact h0)⟩, rfl⟩
  · rw [hb, he]

/-- The criterion at one sample whose cell chart is injective. -/
theorem rim_at {p : MDuo} {s : Side} {σ : List ℕ} (hAt : p ∈ At s σ)
    (hinj : ∀ v, S44.cell s p.1 σ = some v → InjOn v.chart (closure half))
    {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ S43.disk 1) (hr : P1008.Rim s σ p L) :
    (L.trace ⊆ pt '' points pWin ∧ S08.surroundsZero L) ∧ Boundary (cellIncl s σ p) L := by
  obtain ⟨hconf, h0⟩ := P1007.cellIncl_disk hAt
  obtain ⟨hp, v, hv, ht⟩ := hr
  have hw : (content s σ p).2 ∈ H := by
    obtain ⟨v', hv', hz⟩ := hAt
    exact (P1007.content_mark hv' hz).1
  set R := P612.rootChart (content s σ p).2 hw with hR
  let G : SphereMap := P612.diskChart p.2 hp ∘ v.chart ∘ R
  have hf : cellIncl s σ p = localCoord G := by
    funext u
    simp only [cellIncl, dite_eq_left hp, dite_eq_left hw, hv, Option.elim_some]
    rfl
  have hRm : MapsTo R (pt '' closedBall (0 : ℂ) 1) (closure half) :=
    image_subset_iff.1 (rootChart_ball hw).le
  have hGc : ContinuousOn G (pt '' closedBall (0 : ℂ) 1) :=
    (P612.diskChart p.2 hp).continuous.comp_continuousOn
      ((P468.cell_cont hv).comp R.continuous.continuousOn hRm)
  have hGi : InjOn G (pt '' closedBall (0 : ℂ) 1) :=
    (P612.diskChart p.2 hp).injective.comp_injOn
      ((hinj v hv).comp R.injective.injOn hRm)
  have hGs : G '' (pt '' sphere (0 : ℂ) 1) = L.trace := by
    rw [ht, ← rootChart_edge hw]
    simp only [G, image_comp]
    rfl
  -- all values are finite: inside by the half-plane, on the circle by the hypothesis on `L`
  have hGm : MapsTo G (pt '' closedBall (0 : ℂ) 1) (pt '' ball (0 : ℂ) 1) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← ball_union_sphere] at hu
    rcases hu with hu | hu
    · have h1 : R (pt u) ∈ half := by
        rw [← P612.rootChart_disc hw]
        exact mem_image_of_mem _ (mem_image_of_mem pt hu)
      have h2 : G (pt u) ∈ disc := by
        rw [← P612.diskChart_half hp]
        exact mem_image_of_mem _ ((P468.cell_charted hv).maps h1)
      exact h2
    · exact hsub (hGs ▸ mem_image_of_mem G (mem_image_of_mem pt hu))
  have hpt : ∀ u ∈ closedBall (0 : ℂ) 1, pt (localCoord G u) = G (pt u) := by
    intro u hu
    obtain ⟨z, -, hz⟩ := hGm (mem_image_of_mem pt hu)
    change pt (value (G (pt u))) = G (pt u)
    rw [← hz]
    rfl
  rw [hf] at hconf h0 ⊢
  refine boundary_of_embedding hs hsub ?_ (P612.plane_cont_of_sphere hGm hGc) ?_ h0 ?_
  · have h := hconf.diff
    rw [P1007.points_disk] at h
    exact h
  · intro u hu z hz he
    exact OnePoint.coe_injective (hGi (mem_image_of_mem pt hu) (mem_image_of_mem pt hz)
      ((hpt u hu).symm.trans ((congrArg pt he).trans (hpt z hz))))
  · have h1 : L.trace = pt '' (localCoord G '' sphere (0 : ℂ) 1) := by
      rw [← hGs, ← image_comp, ← image_comp]
      exact image_congr fun u hu => (hpt u (sphere_subset_closedBall hu)).symm
    rw [h1]
    exact preimage_image_eq _ OnePoint.coe_injective

theorem Gap2_of : CriticalFK.P1008.Gap2 := by
  intro c1 c2
  filter_upwards [P607.ae_mark (goodCuts_ae c1 c2)] with p hg s σ hAt L hs hsub hr
  exact rim_at hAt (fun _ hv => cell_inj hg hv) hs hsub hr

end CriticalFK.P1105
#print axioms CriticalFK.P1105.Gap2_of
