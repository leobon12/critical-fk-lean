import CriticalFK.P02ConformalFields
import CriticalFK.P02ReferenceCovariance
import IGBlueprint.Lib.N25_6FieldTransport
import SupercriticalConformalCovariance.GPull.Greenian
import LQGMetric.Field.ZeroBoundaryAffine

/-! Restricting a fixed conformal coordinate change to small target patches. -/
noncomputable section
open Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance
namespace CriticalFK.P02

variable {U V : Window} {φ : ℂ → ℂ}

def conformalHomeomorph (hφ : IsConformalBijection φ U V) : U ≃ₜ V where
  toFun := Root.mapsToCM hφ
  invFun := Root.mapsToCM (Reversal.inverse_conformal hφ)
  left_inv x := Subtype.ext (hφ.2.injOn.leftInvOn_invFunOn x.2)
  right_inv y := Subtype.ext (hφ.2.surjOn.rightInvOn_invFunOn y.2)
  continuous_toFun := (Root.mapsToCM hφ).continuous
  continuous_invFun := (Root.mapsToCM (Reversal.inverse_conformal hφ)).continuous

def preimageWindow (hφ : IsConformalBijection φ U V) (W : Window) : Window :=
  ⟨(U : Set ℂ) ∩ φ ⁻¹' W, hφ.1.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩

theorem preimageWindow_le (hφ : IsConformalBijection φ U V) (W : Window) :
    preimageWindow hφ W ≤ U := inter_subset_left

theorem conformal_preimageWindow (hφ : IsConformalBijection φ U V)
    {W : Window} (hWV : W ≤ V) :
    IsConformalBijection φ (preimageWindow hφ W) W := by
  refine ⟨hφ.1.mono inter_subset_left, ?_, hφ.2.injOn.mono inter_subset_left, ?_⟩
  · exact fun _ hx => hx.2
  · intro y hy
    obtain ⟨x, hx, he⟩ := hφ.2.surjOn (hWV hy)
    refine ⟨x, ⟨hx, ?_⟩, he⟩
    change φ x ∈ (W : Set ℂ)
    rwa [he]

theorem connected_preimageWindow (hφ : IsConformalBijection φ U V)
    {W : Window} (hWV : W ≤ V) (hW : IsConnected (W : Set ℂ)) :
    IsConnected (preimageWindow hφ W : Set ℂ) := by
  have hi := Reversal.inverse_conformal hφ
  have he : (preimageWindow hφ W : Set ℂ) = Function.invFunOn φ U '' (W : Set ℂ) := by
    ext x
    constructor
    · intro hx
      exact ⟨φ x, hx.2, hφ.2.injOn.leftInvOn_invFunOn hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hi.2.mapsTo (hWV hy), by
        change φ (Function.invFunOn φ U y) ∈ (W : Set ℂ)
        rwa [hφ.2.surjOn.rightInvOn_invFunOn (hWV hy)]⟩
  rw [he]
  exact hW.image _ (hi.1.continuousOn.mono hWV)

theorem confPullbackField_restrict (Q : ℝ) (hφ : IsConformalBijection φ U V)
    {A B : Window} (hAU : A ≤ U) (hBV : B ≤ V)
    (hψ : IsConformalBijection φ A B) (η : Fld V) :
    restrictField A (confPullbackField Q hφ η) =
      confPullbackField Q hψ (restrictField B η) := by
  have hc : ContinuousOn (fun z => Q * Real.log ‖deriv φ z‖) (U : Set ℂ) :=
    continuousOn_const.mul (((hφ.1.deriv U.isOpen).continuousOn.norm).log
      (fun z hz => norm_ne_zero_iff.mpr
        (QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hφ.1 hφ.2.injOn hz)))
  simp only [P03.confPullbackField_eq_pullAdd]
  rw [IGBlueprint.Lib.N21_2.restrictField_pullAdd hAU hφ.1 hφ.2.injOn hφ.2.mapsTo hc]
  exact IGBlueprint.Lib.N25_6.pullAdd_source_restrict hBV hψ.1 hψ.2.injOn
    hψ.2.mapsTo (hc.mono hAU) η

theorem disk_greenian (z : ℂ) (r : ℝ) : IsGreenian (disk z r) :=
  LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball

end CriticalFK.P02
