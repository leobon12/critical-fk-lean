import CriticalFK.F01CellTransitions
import CriticalFK.F01AtlasPullback

/-! Topological data for a cell meeting the boundary of a parameter disk. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

structure DiskCell where
  closed : Set ℂ
  cut : Set ℂ
  region : Set ℂ
  open_region : IsOpen region
  subset_disk : closed ⊆ closedBall 0 1
  cut_subset : cut ⊆ closed
  gap : closed \ cut = closedBall 0 1 ∩ region
  cut_compact : IsCompact cut
  cut_connected : IsConnected cut
  cut_nontrivial : cut.Nontrivial
  peripheral_connected : IsConnected (closedBall 0 1 ∩ region)
  boundary_nonempty : (sphere 0 1 ∩ region).Nonempty

theorem DiskCell.peripheral_subset (C : DiskCell) :
    closedBall (0 : ℂ) 1 ∩ C.region ⊆ C.closed := by
  rw [← C.gap]
  exact sdiff_subset

theorem DiskCell.cut_disjoint (C : DiskCell) : Disjoint C.cut C.region := by
  apply disjoint_left.mpr
  intro z hz hw
  have hd : z ∈ C.closed \ C.cut := by
    rw [C.gap]
    exact ⟨C.subset_disk (C.cut_subset hz), hw⟩
  exact hd.2 hz

def diskParameter {X : Type*} [TopologicalSpace X] (T : X ≃ₜ Sph) : ℂ → X :=
  fun z => T.symm (pt z)

theorem diskParameter_continuous {X : Type*} [TopologicalSpace X] (T : X ≃ₜ Sph) :
    Continuous (diskParameter T) := T.symm.continuous.comp OnePoint.continuous_coe

theorem diskParameter_injective {X : Type*} [TopologicalSpace X] (T : X ≃ₜ Sph) :
    Function.Injective (diskParameter T) := T.symm.injective.comp OnePoint.coe_injective

theorem diskParameter_open_image {X : Type*} [TopologicalSpace X] (T : X ≃ₜ Sph)
    {V : Set ℂ} (hV : IsOpen V) : IsOpen (diskParameter T '' V) := by
  have hpt : IsOpen (pt '' V) := OnePoint.isOpenMap_coe _ hV
  have h := T.symm.isOpenMap _ hpt
  change IsOpen ((fun z => T.symm (pt z)) '' V)
  simpa only [image_image] using h

theorem diskParameter_disk {X : Type*} [TopologicalSpace X] (T : X ≃ₜ Sph) :
    diskParameter T '' ball (0 : ℂ) 1 = T ⁻¹' sphereDisk := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, T.apply_symm_apply (pt z) |>.symm⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz, T.symm_apply_eq.mpr he⟩

namespace ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem CellDiskMap.exists_chart (T : X ≃ₜ Sph) {K O : Set X} {F : X → ℂ}
    (hF : A.CellDiskMap K O F) (hO : IsOpen O) :
    ∃ b : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart b ∧
      b.source = O ∧ b.target = ball 0 1 ∧ ∀ x, b x = F x := by
  refine ⟨A.chartFromInjection T hO hF.holomorphic.1 hF.bij_open.injOn,
    A.chartFromInjection_holomorphic T hO hF.holomorphic hF.bij_open.injOn,
    rfl, hF.bij_open.image_eq, fun _ => rfl⟩

theorem projected_cell_holomorphic (T : X ≃ₜ Sph) (C : DiskCell) {F : X → ℂ}
    (hF : A.CellDiskMap (diskParameter T '' C.closed)
      (diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region)) F)
    (M : Sph ≃ₜ Sph) (hM : QLE.StatementC.IsMobius M)
    (c : OpenPartialHomeomorph Sph ℂ)
    (hca : ∀ x, c x = value (M (doubledMap (F ∘ diskParameter T) x)))
    (hfin : ∀ x ∈ doubleSource C.region, M (doubledMap (F ∘ diskParameter T) x) ≠ pole) :
    A.IsHolomorphicOn (fun x => c (T x))
      (diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region)) := by
  have he : ∀ x ∈ diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region),
      doubledMap (F ∘ diskParameter T) (T x) = pt (F x) := by
    rintro _ ⟨z, hz, rfl⟩
    change doubledMap (F ∘ diskParameter T) (T (T.symm (pt z))) = _
    rw [T.apply_symm_apply, doubledMap_pt _ (ball_subset_closedBall hz.1)]
    rfl
  have hmaps : MapsTo T (diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region))
      (doubleSource C.region) := by
    rintro _ ⟨z, hz, rfl⟩
    change diskFold (T (T.symm (pt z))) ∈ C.region
    rw [T.apply_symm_apply, diskFold_pt (ball_subset_closedBall hz.1)]
    exact hz.2
  have hfinite : ∀ x ∈ diskParameter T '' (ball (0 : ℂ) 1 ∩ C.region), M (pt (F x)) ≠ pole := by
    intro x hx
    rw [← he x hx]
    exact hfin _ (hmaps hx)
  apply IsHolomorphicOn.congr A (hF.holomorphic.mobius_value A M hM hfinite)
    (diskParameter_open_image T (isOpen_ball.inter C.open_region))
  intro x hx
  change c (T x) = value (M (pt (F x)))
  rw [hca, he x hx]

end ComplexAtlas
end CriticalFK.F01
