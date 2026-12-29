import CriticalFK.P203SignedReadout
import CriticalFK.P38CellAgreement

/-! The signed observations below a common cell are exact readouts of its
restricted field. The common-cell and matching-height assumptions in the
comparison theorem remain geometric obligations for the limit coupling. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def signedSubtreeSystem (U : Window) (c : ℝ) (h : Fld U) (t : List ℕ) :
    WallSystem := fun n =>
  match Encodable.decode₂ (List ℕ) n with
  | none => none
  | some s => if s ≠ [] ∧ ActiveNode U c h (s ++ t) then
      some (nodeWall U c h (s ++ t)) else none

theorem signedSubtreeSystem_eq (U : Window) (c : ℝ) (h : Fld U) (t : List ℕ)
    (ht : ActiveNode U c h t) :
    signedSubtreeSystem U c h t =
      signedDiskSystem (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) := by
  funext n
  unfold signedSubtreeSystem signedDiskSystem
  cases Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s =>
    simp only [signedNode, activeNode_append, ht, true_and]
    split_ifs with hs
    · rw [nodeWall_append U c h hs.1]
    · rfl

theorem measurable_signedSubtreeSystem (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (t : List ℕ) :
    Measurable (fun p : ℝ × Fld U => signedSubtreeSystem U p.1 p.2 t) := by
  apply measurable_pi_iff.2
  intro n
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => simpa only [signedSubtreeSystem, hd] using
      (measurable_const : Measurable (fun _ : ℝ × Fld U => (none : Option S10.Wall)))
  | some s =>
    simp only [signedSubtreeSystem, hd]
    change Measurable (fun p : ℝ × Fld U =>
      if s ≠ [] ∧ ActiveNode U p.1 p.2 (s ++ t) then
        some (nodeWall U p.1 p.2 (s ++ t)) else none)
    exact (measurable_someWall.comp (measurable_nodeWall hF hU (s ++ t))).ite
        ((MeasurableSet.const _).inter (measurableSet_activeNode hF U (s ++ t))) measurable_const

theorem signedSubtreeSystem_eq_of_common_cell
    {U V W : Window} {c b a : ℝ} {k : Fld U} {l : Fld V} (n : ℤ)
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible ((n : ℝ) * commonPeriod)
        (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hW : nodeState U c k s = (W, a))
    (hW' : nodeState V b l t = (W, a + (n : ℝ) * commonPeriod))
    (hfield : restrictField W l =
      fieldHeightEquiv W ((n : ℝ) * commonPeriod) (restrictField W k)) :
    signedSubtreeSystem U c k s = signedSubtreeSystem V b l t := by
  rw [signedSubtreeSystem_eq U c k s hs, signedSubtreeSystem_eq V b l t ht,
    hW, hW']
  have hsub := heightCompatible_subtree hh s hs
  rw [hW] at hsub
  dsimp only at hsub ⊢
  rw [hfield, signedDiskSystem_period n hsub]

/-- A single full-probability event suffices for all cells and all period shifts. -/
theorem ae_signedSubtreeSystem_periods (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ t, ActiveNode U c h t → ∀ n : ℤ,
      signedDiskSystem (nodeState U c h t).1
        ((nodeState U c h t).2 + (n : ℝ) * commonPeriod)
        (fieldHeightEquiv (nodeState U c h t).1 ((n : ℝ) * commonPeriod)
          (restrictField (nodeState U c h t).1 h)) = signedSubtreeSystem U c h t := by
  have ha := ae_all_iff.2 fun n : ℤ =>
    s43_ae_node_heightCompatible hF hU c ((n : ℝ) * commonPeriod)
  filter_upwards [ha] with h hh t ht n
  rw [signedSubtreeSystem_eq U c h t ht]
  exact signedDiskSystem_period n (heightCompatible_subtree (hh n) t ht)

end CriticalFK.P203
