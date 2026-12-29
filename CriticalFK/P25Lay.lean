import CriticalFK.P25Isl
import CriticalFK.P25TransferSet
import CriticalFK.P201Dir

/-! P25, existence: a layer of the domain from an open set of the half-plane and its values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- The closed set of the layer. -/
def mkC (U : Window) (φ : ℂ → ℂ) (D : Set ℂ) : Layer :=
  ⟨⟨closure (closure (points U) \ φ '' D), isClosed_closure⟩, fun _ => 0⟩

/-- The inverse of the chart. -/
def ig (φ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn φ H

/-- The layer: the closed set, and the labels at the indices of the cells. -/
def mkL (U : Window) (φ : ℂ → ℂ) (c : ℝ) (D : Set ℂ) (m : ℂ → ℝ) : Layer :=
  ⟨(mkC U φ D).closed, fun n => if CellIndex U (mkC U φ D) n then c + m (ig φ (rationalPoint n)) else 0⟩

theorem mkL_index {U : Window} {φ : ℂ → ℂ} {c : ℝ} {D : Set ℂ} {m : ℂ → ℝ} {n : ℕ} :
    CellIndex U (mkL U φ c D m) n ↔ CellIndex U (mkC U φ D) n := Iff.rfl

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem ig_left {x : ℂ} (hx : x ∈ H) : ig φ (φ x) = x := hφ.2.injOn.leftInvOn_invFunOn hx

theorem ig_right {y : ℂ} (hy : y ∈ points U) : ig φ y ∈ H ∧ φ (ig φ y) = y := by
  have h : y ∈ φ '' H := by rw [show φ '' H = points U from hφ.2.image_eq]; exact hy
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem ig_diff : DifferentiableOn ℂ (ig φ) (points U) := by
  have h := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hφ.1 hφ.2.injOn
    (fun z hz => hφ.2.injOn.leftInvOn_invFunOn hz)
  have he : φ '' QuantumZipper.H = points U := hφ.2.image_eq
  rw [he] at h; exact h

variable {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} {c : ℝ}
include hD hDH

theorem img_sub : φ '' D ⊆ points U := by
  rintro _ ⟨x, hx, rfl⟩; exact hφ.2.mapsTo (hDH hx)

theorem mkL_trace : (mkL U φ c D m).trace = closure (points U) \ φ '' D :=
  (isClosed_closure.sdiff (image_open hφ hD hDH)).closure_eq

theorem mkL_off : points U \ (mkL U φ c D m).trace = φ '' D := by
  rw [mkL_trace hφ hD hDH]
  ext x
  constructor
  · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨subset_closure h1, h⟩
  · exact fun h => ⟨img_sub hφ hD hDH h, fun h' => h'.2 h⟩

theorem mkL_valid : ValidLayer U (mkL U φ c D m) := by
  refine ⟨?_, ?_, fun n hn => ?_, fun z hz => P202.exists_cell hz, fun n k hne => ?_⟩
  · rw [mkL_trace hφ hD hDH]
    intro x hx
    refine ⟨frontier_subset_closure hx, fun h => ?_⟩
    have h1 : x ∈ points U := img_sub hφ hD hDH h
    have h2 : frontier (points U) = closure (points U) \ points U := U.isOpen.frontier_eq
    rw [h2] at hx; exact hx.2 h1
  · rw [mkL_trace hφ hD hDH]; exact sdiff_subset
  · rw [P202.points_cell hn]; exact isConnected_connectedComponentIn_iff.2 hn.1
  · exact disjoint_left.2 fun z h1 h2 => hne (P202.cell_unique h1 h2)

theorem mkL_null (h0 : volume (H \ D) = 0) : volume ((mkL U φ c D m).trace ∩ points U) = 0 := by
  have e : (mkL U φ c D m).trace ∩ points U ⊆ φ '' (H \ D) := by
    rw [mkL_trace hφ hD hDH]
    rintro x ⟨⟨-, h1⟩, h2⟩
    obtain ⟨y, hy, rfl⟩ := hφ.2.surjOn h2
    exact ⟨y, ⟨hy, fun h => h1 ⟨y, h, rfl⟩⟩, rfl⟩
  refine measure_mono_null e ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hφ.1.restrictScalars ℝ).mono sdiff_subset) h0

theorem mkL_conn (hU : BoundedDisk U) (hN : NI H D) :
    IsConnected ((mkL U φ c D m).trace ∪ (points U)ᶜ) := by
  have e : (mkL U φ c D m).trace ∪ (points U)ᶜ = (φ '' D)ᶜ := by
    have h1 := mkL_off hφ hD hDH (m := m) (c := c)
    rw [← h1]; ext x; simp only [mem_union, mem_compl_iff, Set.mem_sdiff]; tauto
  have hUc : IsConnected (points U)ᶜ := (P201.dirichlet_iff1.1 hU).2.2
  have hO : IsOpen (φ '' D) := image_open hφ hD hDH
  have hOU := img_sub hφ hD hDH
  rw [e]
  refine ⟨hUc.nonempty.mono (compl_subset_compl.2 hOU), ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hO.isClosed_compl]
  have hNU : NI (points U) (φ '' D) := hN.image QuantumZipper.isOpen_H hφ.1.continuousOn
    (ig_diff hφ).continuousOn (fun _ hy => (ig_right hφ hy).1) (fun _ hx => ig_left hφ hx)
    (fun _ hy => (ig_right hφ hy).2) hDH
  have key : ∀ K F : Set ℂ, IsClosed K → IsClosed F → (φ '' D)ᶜ ⊆ K ∪ F → Disjoint K F →
      (points U)ᶜ ⊆ K → (φ '' D)ᶜ ⊆ K := by
    intro K F hK hF hc hd hs
    set B := (φ '' D)ᶜ ∩ F with hB
    have hBU : B ⊆ points U := fun x hx => by
      by_contra h; exact disjoint_left.1 hd (hs h) hx.2
    have h1 := hNU B (Metric.isCompact_of_isClosed_isBounded (hO.isClosed_compl.inter hF)
      (hU.2.subset hBU)) hBU (disjoint_left.2 fun x hx hx' => hx.1 hx') (by
        have e : φ '' D ∪ B = φ '' D ∪ Kᶜ := by
          ext x
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr fun h' => disjoint_left.1 hd h' h.2
          · rintro (h | h)
            · exact Or.inl h
            · by_cases hx : x ∈ φ '' D
              · exact Or.inl hx
              · exact Or.inr ⟨hx, (hc hx).resolve_left h⟩
        rw [e]; exact hO.union hK.isOpen_compl)
    intro x hx
    refine (hc hx).resolve_right fun h => ?_
    have : x ∈ B := ⟨hx, h⟩
    rw [h1] at this; exact this
  intro K F hK hF hc hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed U.isOpen.isClosed_compl).1
    hUc.isPreconnected K F hK hF ((compl_subset_compl.2 hOU).trans hc) hd with h | h
  · exact Or.inl (key K F hK hF hc hd h)
  · exact Or.inr (key F K hF hK (by rwa [union_comm]) hd.symm h)

variable {a b : ℝ} (hv : ∀ z ∈ D, m z = -a ∨ m z = b)

theorem index_mem {n : ℕ} (hn : CellIndex U (mkL U φ c D m) n) :
    rationalPoint n ∈ φ '' D ∧ ig φ (rationalPoint n) ∈ D := by
  have h1 : rationalPoint n ∈ φ '' D := by rw [← mkL_off hφ hD hDH (m := m) (c := c)]; exact hn.1
  obtain ⟨x, hx, e⟩ := h1
  exact ⟨⟨x, hx, e⟩, by rw [← e, ig_left hφ (hDH hx)]; exact hx⟩

theorem mkL_label (n : ℕ) (hn : CellIndex U (mkL U φ c D m) n) :
    (mkL U φ c D m).label n = c + m (ig φ (rationalPoint n)) := ite_eq_left hn

include hv

theorem mkL_two (n : ℕ) (hn : CellIndex U (mkL U φ c D m) n) :
    (mkL U φ c D m).label n = c - a ∨ (mkL U φ c D m).label n = c + b := by
  rw [mkL_label hφ hD hDH n hn]
  rcases hv _ (index_mem hφ hD hDH hn).2 with h | h <;> rw [h]
  · left; ring
  · right; rfl

/-- The mean of the layer. -/
theorem mkL_mean (hc : ContinuousOn m D) {x : ℂ} (hx : x ∈ D) :
    layerMean U (mkL U φ c D m) (φ x) = c + m x := by
  have h1 : φ x ∈ points U \ (mkL U φ c D m).trace := by
    rw [mkL_off hφ hD hDH]; exact ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := P202.exists_cell h1
  have hi := P202.index_of_mem hn
  rw [P202.layerMean_of_mem hn, mkL_label hφ hD hDH n hi]
  rw [P202.points_cell hi] at hn
  set S := connectedComponentIn (points U \ (mkL U φ c D m).trace) (rationalPoint n) with hS
  have hS' : IsPreconnected S := isPreconnected_connectedComponentIn
  have hSD : S ⊆ φ '' D := by
    rw [← mkL_off hφ hD hDH (m := m) (c := c)]; exact connectedComponentIn_subset _ _
  have hgS : MapsTo (ig φ) S D := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hSD hy
    rw [ig_left hφ (hDH hx)]; exact hx
  have hfin : ({-a, b} : Set ℝ).Finite := toFinite _
  have h2 : m (ig φ (rationalPoint n)) = m (ig φ (φ x)) :=
    hS'.constant_of_mapsTo (T := ({-a, b} : Set ℝ)) (f := fun y => m (ig φ y)) hfin.isDiscrete
    (hc.comp ((ig_diff hφ).continuousOn.mono (hSD.trans (img_sub hφ hD hDH))) hgS)
    (fun y hy => hv _ (hgS hy)) (mem_connectedComponentIn hi.1) hn
  rw [h2, ig_left hφ (hDH hx)]

end
end CriticalFK.P25
