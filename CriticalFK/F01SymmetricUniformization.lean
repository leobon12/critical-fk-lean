import CriticalFK.F01SymmetricCharts
import CriticalFK.F01ProjectedTransitions
import CriticalFK.F01SphericalProjection
import CriticalFK.F01AtlasRiemann
import CriticalFK.F01AtlasCover

/-! Uniformization of a double from its two symmetric spherical cell charts. -/
noncomputable section
open Set Metric
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01

theorem uniformize_symmetric_cover (G : Bool → OpenPartialHomeomorph Sph Sph)
    (hG : ∀ i, IsSymmetricChart (G i))
    (hcover : ∀ x : Sph, ∃ i, x ∈ (G i).source)
    (hconn : ∀ i, IsConnected (G i).source)
    (F : Bool → Set Sph) (hF : ∀ i, IsClosed (F i)) (hFc : ∀ i, IsConnected (F i))
    (hFn : ∀ i, (F i).Nontrivial) (hGt : ∀ i, (G i).target = (F i)ᶜ)
    (hinner : ∀ i j, ∀ z : ℂ,
      pt z ∈ (G i).target ∩ (G i).symm ⁻¹' (G j).source → ‖z‖ < 1 →
      DifferentiableAt ℂ (fun w => value (G j ((G i).symm (pt w)))) z) :
    ∃ (M : Bool → Sph ≃ₜ Sph) (c : Bool → OpenPartialHomeomorph Sph ℂ) (H : Sph ≃ₜ Sph),
      (∀ i, IsMobius (M i) ∧ (c i).source = (G i).source ∧
        (∀ x, c i x = value (M i (G i x))) ∧
        (∀ x ∈ (G i).source, M i (G i x) ≠ pole)) ∧
      ∀ i, ∀ z ∈ (c i).target, DifferentiableAt ℂ
        (fun w => coordNear (H ((c i).symm z)) (H ((c i).symm w))) z := by
  have hex (i : Bool) := project_spherical_complement (G i).open_source (hconn i)
    (G i).continuousOn (G i).injOn (hF i) (hFc i) (hFn i)
    ((G i).image_source_eq_target.trans (hGt i))
  choose M c hM hcs hca hfin hcc hcsc hcne using hex
  have hcov : ∀ x : Sph, ∃ i, x ∈ (c i).source := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, (hcs i).symm ▸ hi⟩
  have htrans (i j : Bool) :
      DifferentiableOn ℂ (fun z => c j ((c i).symm z)) (overlap (c i) (c j)) :=
    projected_transition_holomorphic (G i) (G j) (c i) (c j) (M i) (M j)
      (hM i) (hM j) (hcs i) (hcs j) (hca i) (hca j) (hfin i) (hfin j)
      (symmetric_transition_holomorphic (G i) (G j) (hG i) (hG j) (hinner i j))
  let A := ComplexAtlas.ofCover c hcov htrans
  have hchart (i : Bool) : A.IsHolomorphicChart (c i) :=
    A.chart_mem_holomorphic (mem_range_self i)
  have htwo : (c false).source ∪ (c true).source = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i, hi⟩ := hcov x
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  obtain ⟨H, hH⟩ := A.exists_uniformization_of_two_simplyConnected_charts
    (Homeomorph.refl Sph) (c false) (c true) (hchart false) (hchart true)
    (hcc false) (hcsc false) (hcne false) htwo
  exact ⟨M, c, H, fun i => ⟨hM i, hcs i, hca i, hfin i⟩,
    fun i z hz => hH (c i) (mem_range_self i) z hz⟩

end CriticalFK.F01
