import CriticalFK.P25MeasDens
import CriticalFK.P1137Transport
import InteractingSLE.Spec.Coupling.WholeField8Shift

/-! P1187: a bounded plane window, moved upwards into the half-plane, as the
complement of a relatively closed set of the half-plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open IGBlueprint hiding H
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1187
open P25 hiding I

/-- The points of the half-plane which do not come from `W`. -/
def up (a : ℂ) (W : Window) : Set ℂ := {z | z ∈ H ∧ z - a ∉ points W}

theorem compl_up (a : ℂ) (W : Window) : H \ up a W = {z | z ∈ H ∧ z - a ∈ points W} := by
  ext z
  constructor
  · exact fun h => ⟨h.1, by_contra fun k => h.2 ⟨h.1, k⟩⟩
  · exact fun h => ⟨h.1, fun k => k.2 h.2⟩

theorem up_rel (a : ℂ) (W : Window) : up a W ⊆ H ∧ IsOpen (H \ up a W) := by
  refine ⟨fun z h => h.1, ?_⟩
  rw [compl_up]
  exact QuantumZipper.isOpen_H.inter (W.isOpen.preimage (continuous_sub_right a))

theorem measurable_up (a : ℂ) : Measurable[_, hittingSigma] (up a) := by
  refine @measurable_generateFrom Window (Set ℂ) _ _ _ ?_
  rintro _ ⟨O, hO, hOH, rfl⟩
  have e : up a ⁻¹' {S | (S ∩ O).Nonempty} =
      {V : Window | (((fun z => z + a) ⁻¹' O) \ points V).Nonempty} := by
    ext V
    constructor
    · rintro ⟨z, h, hz⟩
      exact ⟨z - a, by simpa using hz, h.2⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z + a, ⟨hOH hz, by simpa using h⟩, hz⟩
  rw [e]
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨_, hO.preimage (continuous_add_const a), rfl⟩

theorem up_inf (a : ℂ) (W W' : Window) : up a (W ⊓ W') = up a W ∪ up a W' := by
  ext z
  constructor
  · rintro ⟨h, k⟩
    by_cases h1 : z - a ∈ points W
    · exact Or.inr ⟨h, fun h2 => k ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h, h1⟩
  · rintro (h | h)
    · exact ⟨h.1, fun k => h.2 k.1⟩
    · exact ⟨h.1, fun k => h.2 k.2⟩

/-- `a` moves the window into the half-plane. -/
def Lifts (a : ℂ) (U : Window) : Prop := ∀ z ∈ points U, z + a ∈ H

theorem exists_lifts {U : Window} (hU : Bornology.IsBounded (points U)) : ∃ a, Lifts a U := by
  obtain ⟨R, hR⟩ := hU.subset_ball 0
  refine ⟨((R : ℝ) : ℂ) * Complex.I, fun z hz => ?_⟩
  have h1 : ‖z‖ < R := by simpa using hR hz
  have h2 := (abs_le.1 (Complex.abs_im_le_norm z)).1
  show 0 < (z + (R : ℂ) * Complex.I).im
  simp; linarith

theorem Lifts.mono {a : ℂ} {U W : Window} (h : Lifts a U) (hW : W ≤ U) : Lifts a W :=
  fun z hz => h z (hW hz)

theorem compl_up_eq {a : ℂ} {W : Window} (h : Lifts a W) :
    H \ up a W = (fun z => z - a) ⁻¹' points W := by
  rw [compl_up]
  ext z
  exact ⟨fun k => k.2, fun k => ⟨by simpa using h _ k, k⟩⟩

/-- The covariance of a moved bump is the one of the original test. -/
theorem covJ_up {a : ℂ} {W : Window} (h : Lifts a W) {δ : ℝ} (hδ : 0 < δ) {y : ℂ}
    (hy : δ < y.im) {φ : ℂ → ℝ} (hφ : φ = bumpFun (y - a) δ) :
    covJ δ hδ (up a W) y y = greenCov (points W) φ φ := by
  rw [covJ_eq hδ _ hy hy]
  have hc : Continuous (bumpFun y δ) := (contDiff_bumpFun y δ).continuous
  have h1 := WholeField.zeroGFFTestCov_comp_add (a := a) (H \ up a W) hc hc
  have e1 : (fun z => z + a) ⁻¹' (H \ up a W) = points W := by
    rw [compl_up_eq h]; ext z; simp
  have e2 : (fun z => bumpFun y δ (z + a)) = φ := by
    rw [hφ]; funext z; simp only [bumpFun]; congr 2; ring
  rw [e1, e2] at h1
  exact h1.symm

/-- A free point: the disc lies in the window. -/
theorem free_ball {a : ℂ} {W : Window} {δ : ℝ} (hδ : 0 < δ) {y : ℂ}
    (h : Fr (2 * δ) (up a W) y) : closedBall (y - a) δ ⊆ points W := by
  intro z hz
  have h1 : z + a ∈ closedBall y δ := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rwa [show z + a - y = z - (y - a) by ring]
  have h2 := h.sub hδ h1
  rw [compl_up] at h2
  simpa using h2.2

/-- Components of a moved window. -/
theorem up_component {a : ℂ} {W : Window} (h : Lifts a W) (z : ℂ) :
    connectedComponentIn (H \ up a W) z =
      (fun z => z - a) ⁻¹' connectedComponentIn (points W) (z - a) := by
  rw [compl_up_eq h]
  by_cases hz : z - a ∈ points W
  · have := (Homeomorph.subRight a).symm.image_connectedComponentIn hz
    rw [Homeomorph.image_symm] at this
    have e : (Homeomorph.subRight a).symm (z - a) = z := (Homeomorph.subRight a).left_inv z
    rw [e] at this
    exact this.symm
  · rw [connectedComponentIn_eq_empty hz, connectedComponentIn_eq_empty
      (show z ∉ (fun z => z - a) ⁻¹' points W from hz), preimage_empty]

theorem up_simply {a : ℂ} {W : Window} (h : Lifts a W)
    (hs : ∀ y ∈ points W, IsSimplyConnected (connectedComponentIn (points W) y)) :
    ∀ y ∈ H \ up a W, IsSimplyConnected (connectedComponentIn (H \ up a W) y) := by
  intro y hy
  rw [compl_up] at hy
  rw [up_component h]
  have ho : IsOpen (connectedComponentIn (points W) (y - a)) := W.isOpen.connectedComponentIn
  refine InteractingSLE.isSimplyConnected_of_isConformalBijection (φ := fun z => z + a) ho
    ⟨by fun_prop, fun z hz => by simpa using hz, fun x _ x' _ e => by simpa using e,
      fun z hz => ⟨z - a, hz, by simp⟩⟩ (hs _ hy.2)

end CriticalFK.P1187
