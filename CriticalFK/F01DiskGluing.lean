import CriticalFK.F01DiskCells
import CriticalFK.F01SymmetricUniformization

/-! Gluing two peripheral disk coordinates by uniformizing their double. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem CellDiskMap.exists_doubled_chart (T : X ≃ₜ Sph) (C : DiskCell) {F : X → ℂ}
    (hF : A.CellDiskMap (diskParameter T '' C.closed)
      (diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region)) F) :
    ∃ (G : OpenPartialHomeomorph Sph Sph) (E : Set Sph), IsSymmetricChart G ∧
      G.source = doubleSource C.region ∧
      (∀ x, G x = doubledMap (F ∘ diskParameter T) x) ∧
      IsConnected G.source ∧ IsClosed E ∧ IsConnected E ∧ E.Nontrivial ∧ G.target = Eᶜ := by
  have hv := (diskParameter_injective T).injOn (s := closedBall (0 : ℂ) 1)
  have hgc := hF.pullback_continuous C.subset_disk (diskParameter_continuous T).continuousOn
  have hgb := hF.pullback_bijOn C.subset_disk hv
  have hb := hF.pullback_circle C.peripheral_subset hv
  have hs := hF.pullback_inner
  have hcont := hgc.mono C.peripheral_subset
  have hinj := hgb.injOn.mono C.peripheral_subset
  have hmaps := hgb.mapsTo.mono_left C.peripheral_subset
  let G := sphericalPartial (doubleSource_open C.open_region)
    (doubledMap_continuous hcont hb) (doubledMap_injOn hinj hmaps hs)
  let E := pt '' ((F ∘ diskParameter T) '' C.cut)
  have hEcompact : IsCompact E :=
    (C.cut_compact.image_of_continuousOn (hgc.mono C.cut_subset)).image OnePoint.continuous_coe
  have hEconn : IsConnected E :=
    (C.cut_connected.image _ (hgc.mono C.cut_subset)).image pt OnePoint.continuous_coe.continuousOn
  have hEn : E.Nontrivial := by
    obtain ⟨p, hp, q, hq, hpq⟩ := C.cut_nontrivial
    refine ⟨pt (F (diskParameter T p)), ⟨_, ⟨p, hp, rfl⟩, rfl⟩,
      pt (F (diskParameter T q)), ⟨_, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
    intro he
    exact hpq (hgb.injOn (C.cut_subset hp) (C.cut_subset hq) (OnePoint.coe_injective he))
  refine ⟨G, E, doubledMap_symmetric_chart C.open_region hcont hb hinj hmaps hs,
    rfl, fun _ => rfl, doubleSource_connected C.peripheral_connected C.boundary_nonempty,
    hEcompact.isClosed, hEconn, hEn, ?_⟩
  change doubledMap (F ∘ diskParameter T) '' doubleSource C.region = Eᶜ
  exact doubledMap_image_compl hb
    (hF.pullback_cut C.subset_disk C.peripheral_subset hv C.cut_subset C.cut_disjoint)
    (hF.pullback_image_gap C.subset_disk hv C.cut_subset C.gap)

theorem glue_disk_cells (T : X ≃ₜ Sph) (C : Bool → DiskCell)
    (hcover : closedBall (0 : ℂ) 1 ⊆ ⋃ i, (C i).region)
    (F : Bool → X → ℂ)
    (hF : ∀ i, A.CellDiskMap (diskParameter T '' (C i).closed)
      (diskParameter T '' (ball (0 : ℂ) 1 ∩ (C i).region)) (F i)) :
    ∃ b : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart b ∧
      b.source = T ⁻¹' sphereDisk := by
  have hD (i : Bool) := (hF i).exists_doubled_chart A T (C i)
  choose G E hG hGs hGa hGc hEc hEconn hEn hGt using hD
  have hb (i : Bool) := (hF i).exists_chart A T
    (diskParameter_open_image T (isOpen_ball.inter (C i).open_region))
  choose b hbhol hbs hbt hba using hb
  have hGcov : ∀ x : Sph, ∃ i, x ∈ (G i).source := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (diskFold_mem x))
    exact ⟨i, (hGs i).symm ▸ hi⟩
  have hinner (i j : Bool) (z : ℂ)
      (hz : pt z ∈ (G i).target ∩ (G i).symm ⁻¹' (G j).source) (hn : ‖z‖ < 1) :
      DifferentiableAt ℂ (fun w => value (G j ((G i).symm (pt w)))) z :=
    A.cell_transition_inner (diskParameter T) (F i) (F j) (C i).region (C j).region
      (b i) (hbhol i) (hbs i) (hbt i) (hba i) (G i) (G j) (hGs i) (hGs j)
      (hGa i) (hGa j) (hF j).holomorphic hz hn
  obtain ⟨M, c, H, hc, hH⟩ := uniformize_symmetric_cover G hG hGcov hGc E hEc hEconn hEn hGt hinner
  let W (i : Bool) := diskParameter T '' (ball (0 : ℂ) 1 ∩ (C i).region)
  have hW (i : Bool) : IsOpen (W i) := diskParameter_open_image T
    (isOpen_ball.inter (C i).open_region)
  have hWcov : T ⁻¹' sphereDisk ⊆ ⋃ i, W i := by
    rw [← diskParameter_disk T]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (ball_subset_closedBall hz))
    exact mem_iUnion.mpr ⟨i, z, ⟨hz, hi⟩, rfl⟩
  have hmaps (i : Bool) : MapsTo T (W i) (c i).source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hc i).2.1, hGs i]
    change diskFold (T (T.symm (pt z))) ∈ (C i).region
    rw [T.apply_symm_apply, diskFold_pt (ball_subset_closedBall hz.1)]
    exact hz.2
  have hhol (i : Bool) : A.IsHolomorphicOn (fun x => c i (T x)) (W i) := by
    apply A.projected_cell_holomorphic T (C i) (hF i) (M i) (hc i).1 (c i)
    · intro x
      rw [(hc i).2.2.1, hGa i]
    · intro x hx
      rw [← hGa i]
      exact (hc i).2.2.2 x ((hGs i).symm ▸ hx)
  apply A.chart_of_uniformized_cover T H c W (sphereDisk_open.preimage T.continuous)
    (T.symm pole) _ hW hWcov hmaps hhol hH
  change T (T.symm pole) ∉ sphereDisk
  rw [T.apply_symm_apply]
  exact fun hp => sphereClosedDisk_not_pole (sphereDisk_subset_closedDisk hp)

end CriticalFK.F01.ComplexAtlas
