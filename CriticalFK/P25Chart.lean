import CriticalFK.P25Statement
import CriticalFK.P202Fibre
import CriticalFK.P25Union
import IGBlueprint.Lib.N4_1NoiseTransport
import MoT.S05M7B

/-! P25: a bounded simply connected domain seen from the half-plane: the sets and their cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal
namespace CriticalFK.P25
open S10

/-- The domain has a chart from the half-plane. -/
theorem exists_chart {U : Window} (hU : BoundedDisk U) :
    ∃ φ, IsConformalBijection φ (points hWin) (points U) := by
  obtain ⟨⟨f, hf⟩, -⟩ := hU
  have h1 := MoT.S05M7.disc_half hf
  have hdom : pole ∉ onSphere U := by
    rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
  obtain ⟨-, -, hb, -, hd⟩ := h1
  set F := f ∘ Lib.HydroBdry.T with hF
  have hm : ∀ z ∈ H, F (IGBlueprint.pt z) ∈ onSphere U := fun z hz => hb.mapsTo ⟨z, hz, rfl⟩
  have hl : ∀ z ∈ H, F (IGBlueprint.pt z) = IGBlueprint.pt (localCoord F z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hm z hz
    show F (IGBlueprint.pt z) = IGBlueprint.pt (value (F (IGBlueprint.pt z)))
    rw [← hw]; rfl
  have hinj : Function.Injective IGBlueprint.pt := OnePoint.coe_injective
  refine ⟨localCoord F, fun z hz => ?_, fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
  · exact (hd z ⟨z, hz, rfl⟩ fun h => hdom (h ▸ hm z hz)).differentiableWithinAt
  · obtain ⟨w, hw, e⟩ := hm z hz
    rw [hl z hz] at e
    exact hinj e ▸ hw
  · exact hinj (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [hl z hz, hl w hw, e]))
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show IGBlueprint.pt w ∈ onSphere U from ⟨w, hw, rfl⟩)
    exact ⟨z, hz, hinj ((hl z hz).symm.trans e)⟩

/-- A closed set of the plane, seen in the half-plane. -/
def setH (φ : ℂ → ℂ) (T : Set ℂ) : Set ℂ := H ∩ φ ⁻¹' T

section Geo
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U)) {T : Set ℂ}
include hφ

theorem setH_compl (T : Set ℂ) : H \ setH φ T = H ∩ φ ⁻¹' (points U \ T) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, hφ.2.mapsTo h1, fun h => h2 ⟨h1, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2.2 h.2⟩

theorem setH_open (hT : IsClosed T) : setH φ T ⊆ H ∧ IsOpen (H \ setH φ T) := by
  refine ⟨inter_subset_left, ?_⟩
  rw [setH_compl hφ]
  exact hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (U.isOpen.sdiff hT)

theorem image_open {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) : IsOpen (φ '' O) := by
  exact Disc.isOpen_image hO (hφ.1.mono hOH) (hφ.2.injOn.mono hOH)

theorem setH_hit {O : Set ℂ} (hOH : O ⊆ H) :
    (setH φ T ∩ O).Nonempty ↔ (T ∩ φ '' O).Nonempty := by
  constructor
  · rintro ⟨x, ⟨-, h1⟩, h2⟩; exact ⟨φ x, h1, x, h2, rfl⟩
  · rintro ⟨_, h1, x, h2, rfl⟩; exact ⟨x, ⟨hOH h2, h1⟩, h2⟩

theorem setH_image (T : Set ℂ) : φ '' (H \ setH φ T) = points U \ T := by
  rw [setH_compl hφ, image_inter_preimage, show φ '' H = points U from hφ.2.image_eq]
  exact inter_eq_right.2 sdiff_subset

theorem setH_null (h0 : volume (T ∩ points U) = 0) : volume (setH φ T) = 0 := by
  set g := Function.invFunOn φ H with hg
  have hgd : DifferentiableOn ℂ g (points U) := by
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hφ.1 hφ.2.injOn
      (fun z hz => hφ.2.injOn.leftInvOn_invFunOn hz)
    have he : φ '' QuantumZipper.H = points U := hφ.2.image_eq
    rw [he] at h; exact h
  have e : setH φ T ⊆ g '' (T ∩ points U) := fun x hx =>
    ⟨φ x, ⟨hx.2, hφ.2.mapsTo hx.1⟩, hφ.2.injOn.leftInvOn_invFunOn hx.1⟩
  refine measure_mono_null e ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hgd.restrictScalars ℝ).mono inter_subset_right) h0

theorem setH_injOn {T' : Set ℂ} (h : setH φ T = setH φ T') : T ∩ points U = T' ∩ points U := by
  have k : ∀ {S S' : Set ℂ}, setH φ S ⊆ setH φ S' → S ∩ points U ⊆ S' ∩ points U := by
    rintro S S' h w ⟨h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn h2
    exact ⟨(h ⟨hx, h1⟩).2, h2⟩
  exact (k h.le).antisymm (k h.ge)

end Geo

/-- Cells of the complement of a connected set are simply connected. -/
theorem cells_sc {V : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V) (hc : IsConnected Vᶜ)
    {y : ℂ} (hy : y ∈ V) : IsSimplyConnected (connectedComponentIn V y) := by
  set W := connectedComponentIn V y with hW
  have hWo : IsOpen W := hV.connectedComponentIn
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hWo
    (isConnected_connectedComponentIn_iff.2 hy) fun a ha hba => ?_
  have hVu : ¬ Bornology.IsBounded Vᶜ := fun h => by
    have := hb.union h; rw [union_compl_self] at this
    exact NoncompactSpace.noncompact_univ (X := ℂ) (isCompact_of_isClosed_isBounded isClosed_univ this)
  obtain ⟨b, hbF, hbK⟩ : ∃ b ∈ Vᶜ, b ∈ connectedComponentIn Wᶜ a := by
    by_cases haF : a ∈ Vᶜ
    · exact ⟨a, haF, mem_connectedComponentIn ha⟩
    · have haV : a ∈ V := not_not.1 haF
      set W' := connectedComponentIn V a
      have hW'o : IsOpen W' := hV.connectedComponentIn
      have haW' : a ∈ W' := mem_connectedComponentIn haV
      have hdisj : Disjoint W W' := by
        rw [Set.disjoint_left]
        intro w hw hw'
        exact ha (by rw [hW, connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']; exact haW')
      have hne : W' ≠ univ := fun h => hVu (by
        have : V = univ := univ_subset_iff.1 (h ▸ connectedComponentIn_subset _ _)
        rw [this, compl_univ]; exact Bornology.isBounded_empty)
      obtain ⟨b, hb⟩ := nonempty_frontier_iff.2 ⟨⟨a, haW'⟩, hne⟩
      have hbW' : b ∉ W' := fun h => by
        rw [frontier, hW'o.interior_eq] at hb; exact hb.2 h
      have hbF : b ∈ Vᶜ := by
        intro hbV
        obtain ⟨w, hwb, hw'⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hb) _
          (hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hbV))
        exact hbW' (by
          show b ∈ connectedComponentIn V a
          rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hwb]
          exact mem_connectedComponentIn hbV)
      have hcl : closure W' ⊆ Wᶜ := fun z hz hzW =>
        Set.disjoint_left.1 (hdisj.closure_right hWo) hzW hz
      exact ⟨b, hbF, (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure haW') hcl (frontier_subset_closure hb)⟩
  have h2 : Vᶜ ⊆ connectedComponentIn Wᶜ a := by
    rw [connectedComponentIn_eq hbK]
    exact hc.isPreconnected.subset_connectedComponentIn hbF (compl_subset_compl.2 hWV)
  exact hVu (hba.subset h2)

/-- The cells in the half-plane. -/
theorem setH_cells {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
    (hb : Bornology.IsBounded (points U)) {T : Set ℂ} (hT : IsClosed T)
    (hc : IsConnected (T ∪ (points U)ᶜ)) :
    ∀ y ∈ H \ setH φ T, IsSimplyConnected (connectedComponentIn (H \ setH φ T) y) := by
  intro y hy
  obtain ⟨-, ho⟩ := setH_open hφ hT
  set W := connectedComponentIn (H \ setH φ T) y with hW
  have hWH : W ⊆ H := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hWo : IsOpen W := ho.connectedComponentIn
  have hUo : IsOpen (points U \ T) := U.isOpen.sdiff hT
  have hcp : (points U \ T)ᶜ = T ∪ (points U)ᶜ := by ext x; simp; tauto
  have hφy : φ y ∈ points U \ T := setH_image hφ T ▸ mem_image_of_mem φ hy
  have hsc := cells_sc hUo (hb.subset sdiff_subset) (hcp ▸ hc) hφy
  -- the image of the cell is the cell of the image
  set g := Function.invFunOn φ H with hg
  have hgl : ∀ z ∈ H, g (φ z) = z := fun z hz => hφ.2.injOn.leftInvOn_invFunOn hz
  have hgr : ∀ w ∈ points U, φ (g w) = w := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn hw; rw [hgl x hx]
  have hgd : DifferentiableOn ℂ g (points U) := by
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hφ.1 hφ.2.injOn hgl
    have he : φ '' QuantumZipper.H = points U := hφ.2.image_eq
    rw [he] at h; exact h
  have hgm : ∀ w ∈ points U \ T, g w ∈ H \ setH φ T := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn hw.1
    rw [hgl x hx]; exact ⟨hx, fun h => hw.2 h.2⟩
  have him : BijOn g (connectedComponentIn (points U \ T) (φ y)) W := by
    have hsub : connectedComponentIn (points U \ T) (φ y) ⊆ points U \ T :=
      connectedComponentIn_subset _ _
    refine ⟨?_, fun a ha b hb e => ?_, ?_⟩
    · have h1 : IsPreconnected (g '' connectedComponentIn (points U \ T) (φ y)) :=
        isPreconnected_connectedComponentIn.image _ (hgd.continuousOn.mono (hsub.trans sdiff_subset))
      have h2 := h1.subset_connectedComponentIn (x := y) (F := H \ setH φ T)
        ⟨φ y, mem_connectedComponentIn hφy, hgl y hy.1⟩
        (by rintro _ ⟨w, hw, rfl⟩; exact hgm w (hsub hw))
      exact fun w hw => h2 ⟨w, hw, rfl⟩
    · rw [← hgr a (hsub ha).1, e, hgr b (hsub hb).1]
    · intro x hx
      refine ⟨φ x, ?_, hgl x (hWH hx)⟩
      have h1 : IsPreconnected (φ '' W) :=
        isPreconnected_connectedComponentIn.image _ (hφ.1.continuousOn.mono hWH)
      exact h1.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, rfl⟩
        (by rintro _ ⟨w, hw, rfl⟩
            rw [← setH_image hφ T]; exact ⟨w, connectedComponentIn_subset _ _ hw, rfl⟩) ⟨x, hx, rfl⟩
  exact InteractingSLE.isSimplyConnected_of_isConformalBijection hUo.connectedComponentIn
    ⟨hgd.mono ((connectedComponentIn_subset _ _).trans sdiff_subset), him⟩ hsc

end CriticalFK.P25
