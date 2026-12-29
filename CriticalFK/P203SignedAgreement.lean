import CriticalFK.P203SignedSubtree
import CriticalFK.P38BoundaryAlignment
import IGBlueprint.Lib.N21_2FinModA

/-! Joint field and signed readouts inside a common cell. Boundary heights
are read from the fields, so no separate alignment of labels is assumed.
The common cell itself remains an explicit geometric premise. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

structure SignedCellReading (U : Window) (c : ℝ) (k : Fld U) : Prop where
  period : ∀ (n : ℤ) s, ActiveNode U c k s →
    HeightCompatible ((n : ℝ) * commonPeriod)
      (nodeState U c k s).1 (nodeState U c k s).2
      (restrictField (nodeState U c k s).1 k)
  height : ∀ s, ActiveNode U c k s →
    BoundaryHeight (nodeState U c k s).1 (nodeState U c k s).2
      (restrictField (nodeState U c k s).1 k)

theorem ae_signedCellReading (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), SignedCellReading U c k := by
  have hp := ae_all_iff.2 fun n : ℤ =>
    s43_ae_node_heightCompatible hF hU c ((n : ℝ) * commonPeriod)
  filter_upwards [hp, s43_ae_node_boundaryHeight hF hU c] with k hk hh
  exact ⟨hk, hh⟩

theorem restrict_signed_shift_of_reduce_eq
    {U V N W : Window} (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    {k : Fld U} {l : Fld V}
    (he : reduceField commonPeriod (restrictField N k) =
      reduceField commonPeriod (restrictField N l)) :
    ∃ n : ℤ, restrictField W l =
      fieldHeightEquiv W ((n : ℝ) * commonPeriod) (restrictField W k) := by
  obtain ⟨n, hn⟩ := Lib.N21_2Fin.reduce_eq_iff.mp he
  refine ⟨n, ?_⟩
  change restrictField N l = fieldHeightEquiv N ((n : ℝ) * commonPeriod)
    (restrictField N k) at hn
  have hres := congrArg (restrictField W) hn
  rw [P202.restrict_restrict hNV hWN, restrict_fieldHeightEquiv hWN,
    P202.restrict_restrict hNU hWN] at hres
  exact hres

theorem SignedCellReading.agree_of_common_domain
    {U V N W : Window} {c b : ℝ} {k : Fld U} {l : Fld V}
    (hk : SignedCellReading U c k) (hl : SignedCellReading V b l)
    (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    (hW : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hWs : (nodeState U c k s).1 = W)
    (hWt : (nodeState V b l t).1 = W)
    (he : reduceField commonPeriod (restrictField N k) =
      reduceField commonPeriod (restrictField N l)) :
    signedSubtreeSystem U c k s = signedSubtreeSystem V b l t := by
  obtain ⟨n, hn⟩ := restrict_signed_shift_of_reduce_eq hNU hNV hWN he
  have h₁ := hk.height s hs
  have h₂ := hl.height t ht
  rw [hWs] at h₁
  rw [hWt] at h₂
  have ha := boundaryHeight_eq_of_field_shift hW h₁ h₂ hn
  exact signedSubtreeSystem_eq_of_common_cell n (hk.period n) hs ht
    (Prod.ext hWs rfl) (Prod.ext hWt ha) hn

/-- The local field is retained in the observation, not sampled again
after an unsigned-loop coupling. -/
theorem SignedCellReading.joint_agree_of_common_domain
    {U V N W : Window} {c b : ℝ} {k : Fld U} {l : Fld V}
    (hk : SignedCellReading U c k) (hl : SignedCellReading V b l)
    (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    (hW : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hWs : (nodeState U c k s).1 = W)
    (hWt : (nodeState V b l t).1 = W)
    (he : reduceField commonPeriod (restrictField N k) =
      reduceField commonPeriod (restrictField N l)) :
    (reduceField commonPeriod (restrictField N k), signedSubtreeSystem U c k s) =
      (reduceField commonPeriod (restrictField N l), signedSubtreeSystem V b l t) :=
  Prod.ext he (hk.agree_of_common_domain hl hNU hNV hWN hW hs ht hWs hWt he)

end CriticalFK.P203
