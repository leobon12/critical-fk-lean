import CriticalFK.P203SignedRecovery
import CriticalFK.P203Directions
import IGBlueprint.Lib.N22_1FiberUniqueRead

/-! In a disk with a fixed boundary height, the directions determine all
physical heights. Absolute midpoint marks can therefore be discarded
without losing the field. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

theorem directed_eq_node {U : Window} {c : ℝ} {h k : Fld U}
    (he : directedDiskSystem U c h = directedDiskSystem U c k)
    {s : List ℕ} (hn : s ≠ []) (ha : ActiveNode U c h s) :
    ActiveNode U c k s ∧
      eraseWallLevel (nodeWall U c h s) = eraseWallLevel (nodeWall U c k s) := by
  have hh := congrFun he (Encodable.encode s)
  by_cases hk : ActiveNode U c k s
  · refine ⟨hk, ?_⟩
    simpa [directedDiskSystem, eraseLevels, signedDiskSystem_encode, signedNode,
      hn, ha, hk] using hh
  · simp [directedDiskSystem, eraseLevels, signedDiskSystem_encode, signedNode,
      hn, ha, hk] at hh

theorem node_height_eq_of_directed_eq {U : Window} {c : ℝ} {h k : Fld U}
    (he : directedDiskSystem U c h = directedDiskSystem U c k)
    (hh : ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h))
    (hk : ∀ s, ActiveNode U c k s → RootLabelSteps (nodeState U c k s).1
      (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k))
    {s : List ℕ} (ha : ActiveNode U c h s) :
    (nodeState U c h s).2 = (nodeState U c k s).2 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hb, hw⟩ := directed_eq_node he (List.cons_ne_nil _ _) ha
    have hp := ih ha.1
    have h1 := hh s ha.1 i ha.2
    have h2 := hk s hb.1 i hb.2
    change (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 - 2 * heightGap ∨
      (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 + 2 * heightGap at h1
    change (nodeState U c k (i :: s)).2 = (nodeState U c k s).2 - 2 * heightGap ∨
      (nodeState U c k (i :: s)).2 = (nodeState U c k s).2 + 2 * heightGap at h2
    have hw' := congrArg S10.Wall.leftPoint hw
    change (if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 then pole
        else pt (rationalPoint i)) =
      (if (nodeState U c k s).2 < (nodeState U c k (i :: s)).2 then pole
        else pt (rationalPoint i)) at hw'
    have hg := heightGap_pos
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2, hp]
    · rw [if_neg (by linarith), if_pos (by linarith)] at hw'
      exact (OnePoint.coe_ne_infty _ hw').elim
    · rw [if_pos (by linarith), if_neg (by linarith)] at hw'
      exact (OnePoint.coe_ne_infty _ hw'.symm).elim
    · rw [h1, h2, hp]

theorem signed_eq_of_directed_eq {U : Window} {c : ℝ} {h k : Fld U}
    (he : directedDiskSystem U c h = directedDiskSystem U c k)
    (hh : ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h))
    (hk : ∀ s, ActiveNode U c k s → RootLabelSteps (nodeState U c k s).1
      (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k)) :
    signedDiskSystem U c h = signedDiskSystem U c k := by
  have ha : ∀ s, ActiveNode U c h s ↔ ActiveNode U c k s := by
    intro s
    by_cases hn : s = []
    · subst s; rfl
    · exact ⟨fun hs => (directed_eq_node he hn hs).1,
        fun hs => (directed_eq_node he.symm hn hs).1⟩
  funext n
  unfold signedDiskSystem
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s =>
    change signedNode U c h s = signedNode U c k s
    unfold signedNode
    rw [← ha s]
    split_ifs with hs
    · congr 1
      cases s with
      | nil => exact (hs.1 rfl).elim
      | cons i s =>
        have hw := (directed_eq_node he hs.1 hs.2).2
        have hp := node_height_eq_of_directed_eq he hh hk hs.2.1
        have hc := node_height_eq_of_directed_eq he hh hk hs.2
        have hl := congrArg S10.Wall.loop hw
        simp only [eraseWallLevel, nodeWall] at hl
        simp only [nodeWall, hl, hp, hc]
    · rfl

theorem disk_field_from_directed_walls (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : WallSystem → Fld U, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (directedDiskSystem U c h) = h := by
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  letI : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  obtain ⟨R, hRm, hRe⟩ := disk_field_from_signed_walls hF hU c
  let E : Set (Fld U) := {h | R (signedDiskSystem U c h) = h ∧
    ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h)}
  have hE : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ E :=
    hRe.and (ae_node_labelSteps hF.1 hU c)
  have hm : Measurable (directedDiskSystem U c) :=
    (measurable_directedDiskSystem hF hU.2).comp (measurable_const.prodMk measurable_id)
  obtain ⟨_, F, hF, he⟩ := Lib.N22_1.recovers_of_conull_fiber_unique hm
    (measurable_id : Measurable (id : Fld U → Fld U)) hE
    (fun h hh k hk he => hh.1.symm.trans
      ((congrArg R (signed_eq_of_directed_eq he hh.2 hk.2)).trans hk.1))
  exact ⟨F, hF, he⟩

end CriticalFK.P203
