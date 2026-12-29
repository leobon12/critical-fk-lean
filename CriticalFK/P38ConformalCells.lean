import CriticalFK.P38ConformalLayer

/-! Exact transport of complementary components and their labels. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open S10

theorem conformal_image_component {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {D : Set ℂ} (hDU : D ⊆ points U)
    {z : ℂ} (hz : z ∈ D) :
    f '' connectedComponentIn D z = connectedComponentIn (f '' D) (f z) := by
  let g := Function.invFunOn f (points U)
  have hg := Reversal.inverse_conformal hf
  have hleft (x : ℂ) (hx : x ∈ points U) : g (f x) = x :=
    hf.2.injOn.leftInvOn_invFunOn hx
  have him : g '' (f '' D) = D := by
    ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [hleft w (hDU hw)]
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hleft x (hDU hx)⟩
  apply Subset.antisymm ((hf.1.continuousOn.mono hDU).image_connectedComponentIn_subset hz)
  intro y hy
  have hyD := connectedComponentIn_subset _ _ hy
  have hgy := (hg.1.continuousOn.mono
    (show f '' D ⊆ points V from (image_mono hDU).trans hf.2.image_eq.le)).mapsTo_connectedComponentIn
      (show f z ∈ f '' D from ⟨z, hz, rfl⟩) hy
  change g y ∈ connectedComponentIn (g '' (f '' D)) (g (f z)) at hgy
  rw [him, hleft z (hDU hz)] at hgy
  obtain ⟨w, hw, rfl⟩ := hyD
  exact ⟨g (f w), hgy, congrArg f (hleft w (hDU hw))⟩

theorem conformalPullLayer_component {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) {z : ℂ}
    (hz : z ∈ points (P201.off U (conformalPullLayer U V f A))) :
    f '' connectedComponentIn (points (P201.off U (conformalPullLayer U V f A))) z =
      connectedComponentIn (points (P201.off V A)) (f z) := by
  rw [conformal_image_component hf
    (D := points (P201.off U (conformalPullLayer U V f A))) (P201.off_le _ _) hz,
    conformalPullLayer_image_off hf]

theorem conformalPullLayer_image_cell {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) {n : ℕ}
    (hn : CellIndex U (conformalPullLayer U V f A) n) :
    f '' points (cell U (conformalPullLayer U V f A) n) =
      points (cell V A (P201.ix (P201.off V A) (f (rationalPoint n)))) := by
  have hz : f (rationalPoint n) ∈ P201.off V A := by
    have := hn.1
    change rationalPoint n ∈ points (P201.off U (conformalPullLayer U V f A)) at this
    rw [conformalPullLayer_off hf] at this
    exact this.2
  rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).1 hn), P201.cell_eq,
    P201.cel_idx (P201.ix_spec hz).1]
  change f '' connectedComponentIn _ _ = connectedComponentIn _ _
  exact (conformalPullLayer_component hf A hn.1).trans
    (connectedComponentIn_eq (P201.ix_spec hz).2).symm

theorem conformalPullLayer_image_mem_cell {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) {n : ℕ} {z : ℂ}
    (hz : z ∈ points (cell U (conformalPullLayer U V f A) n)) :
    f z ∈ points (cell V A (P201.ix (P201.off V A) (f (rationalPoint n)))) := by
  have hn : CellIndex U (conformalPullLayer U V f A) n :=
    (P201.mem_cel.1 (P201.mem_cell.1 hz)).2.2
  rw [← conformalPullLayer_image_cell hf A hn]
  exact ⟨z, hz, rfl⟩

theorem conformalPullLayer_mean {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) {z : ℂ} (hz : z ∈ points U) :
    layerMean U (conformalPullLayer U V f A) z = layerMean V A (f z) := by
  by_cases hA : f z ∈ A.trace
  · have hleft : z ∉ P201.off U (conformalPullLayer U V f A) :=
      fun h => h.2 ((conformalPullLayer_mem_trace hf A hz).2 hA)
    have hright : f z ∉ P201.off V A := fun h => h.2 hA
    simp only [P201.layerMean_eq, ite_eq_right hleft, ite_eq_right hright]
  · have hleft : z ∈ P201.off U (conformalPullLayer U V f A) :=
      ⟨hz, fun h => hA ((conformalPullLayer_mem_trace hf A hz).1 h)⟩
    have hzcell : z ∈ points (cell U (conformalPullLayer U V f A)
        (P201.ix (P201.off U (conformalPullLayer U V f A)) z)) :=
      P201.mem_cell.2 (P201.mem_cel_ix hleft)
    rw [P202.layerMean_of_mem hzcell,
      P202.layerMean_of_mem (conformalPullLayer_image_mem_cell hf A hzcell)]
    rfl

theorem conformalPullLayer_labels {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {A : Layer} {c a b : ℝ}
    (hA : ∀ n, CellIndex V A n → A.label n = c - a ∨ A.label n = c + b) :
    ∀ n, CellIndex U (conformalPullLayer U V f A) n →
      (conformalPullLayer U V f A).label n = c - a ∨
        (conformalPullLayer U V f A).label n = c + b := by
  intro n hn
  have hz := hn.1
  change rationalPoint n ∈ points (P201.off U (conformalPullLayer U V f A)) at hz
  rw [conformalPullLayer_off hf] at hz
  exact hA _ ((P201.cellIndex_iff _ _ _).2 (P201.ix_spec hz.2).1)

theorem conformalPullLayer_mean_integral {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) (φ : Test U) :
    (∫ z, layerMean U (conformalPullLayer U V f A) z * φ z) =
      ∫ z, layerMean V A z * confPushTest hf φ z := by
  rw [ZBConformal.integral_mul_confPushTest]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change layerMean U (conformalPullLayer U V f A) z * φ z = layerMean V A (f z) * φ z
  by_cases hz : z ∈ points U
  · rw [conformalPullLayer_mean hf A hz]
  · rw [φ.zero_on_compl hz]
    simp

theorem conformalPullLayer_green {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) (φ : Test U) :
    greenCov (points U \ (conformalPullLayer U V f A).trace) φ φ =
      greenCov (points V \ A.trace) (confPushTest hf φ) (confPushTest hf φ) := by
  exact (Lib.N4_1.greenCov_subdomain_transport hf (P201.off_le _ _)
    (P201.off U (conformalPullLayer U V f A)).isOpen (P201.off V A).isOpen
    (conformalPullLayer_image_off hf A) φ φ).symm

#print axioms conformalPullLayer_image_cell
#print axioms conformalPullLayer_mean_integral
#print axioms conformalPullLayer_green

end CriticalFK.P38
