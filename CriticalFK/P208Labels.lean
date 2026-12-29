import CriticalFK.P205Level
import CriticalFK.P208PreliminaryContact
import CriticalFK.P208Sampling

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- The two designated sides of equal unrooted loops agree or are exchanged. -/
theorem sides_eq_or_swap {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    (he : W.loop = V.loop) :
    (W.left = V.left ∧ W.right = V.right) ∨
      (W.left = V.right ∧ W.right = V.left) := by
  have hs := P209.wall_sides hW
  have hp : V.leftPoint ∈ W.loop.traceᶜ := he ▸ hV.2
  rcases (hs.union ▸ hp : V.leftPoint ∈ W.left ∪ W.right) with hl | hr
  · have hleft : V.left = W.left := by
      change connectedComponentIn V.loop.traceᶜ V.leftPoint = W.left
      rw [← he]; exact hs.compA hl
    exact Or.inl ⟨hleft.symm, by simp only [Wall.right, he, hleft]⟩
  · have hleft : V.left = W.right := by
      change connectedComponentIn V.loop.traceᶜ V.leftPoint = W.right
      rw [← he]; exact hs.symm.compA hr
    have hright : V.right = W.left := by
      unfold Wall.right
      rw [← he, hleft, ← hs.union, union_sdiff_right]
      exact hs.disj.sdiff_eq_left
    exact Or.inr ⟨hright.symm, hleft.symm⟩

/-- The trace value on the same physical side changes only by the common
real shift between two lifts. -/
theorem datum_eq_of_side_eq {W V : Wall} {s t : Side} (hW : W.Valid)
    {h k : PlaneField} {d : ℝ} (hk : k = shift h d)
    (hh : AngularTrace h (sideChart W s) (W.datum s))
    (hv : AngularTrace k (sideChart V t) (V.datum t))
    (he : W.side s = V.side t) : W.datum s + d = V.datum t := by
  have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
  have H := angularTrace_shift (P205.sideChart_spec hW s).1 hh d
  rw [← hk, hc] at H
  exact P205.trace_unique H hv

/-- A physical wall cannot be reoriented in another lift of the same
field: doing so would reverse the nonzero jump across its two sides. -/
theorem sameWall_of_loop_eq {J : AuxiliaryField} {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) (he : W.loop = V.loop)
    (hWl : 0 ≤ W.level ∧ W.level < 4) (hVl : 0 ≤ V.level ∧ V.level < 4)
    {h k : PlaneField} (hh : LiftAtWall J W h) (hk : LiftAtWall J V k) :
    SameWall W V := by
  obtain ⟨j, hj⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ h k).mp (hh.1.trans hk.1.symm)
  have H := fun s t he => datum_eq_of_side_eq hW hj (hh.2 s) (hk.2 t) he
  rcases sides_eq_or_swap hW hV he with hsame | hswap
  · have hd := H Side.left Side.left hsame.1
    have hn : W.level + 4 * j = V.level := by
      have hr : ((W.level : ℝ) + 4 * j - V.level) * heightGap = 0 := by
        simp only [Wall.datum, sideHeight, integerHeight, Side.sign, commonPeriod] at hd
        linear_combination hd
      have hg : heightGap ≠ 0 := ne_of_gt (by unfold heightGap; positivity)
      have hr' := (mul_eq_zero.mp hr).resolve_right hg
      exact_mod_cast (show (W.level : ℝ) + 4 * j = V.level by linarith)
    exact ⟨he, hsame.1, by omega⟩
  · have h1 := H Side.left Side.right hswap.1
    have h2 := H Side.right Side.left hswap.2
    simp only [Wall.datum, sideHeight, integerHeight, Side.sign] at h1 h2
    have hg : 0 < heightGap := by unfold heightGap; positivity
    exfalso
    linarith

/-- Equality of the unrooted loops suffices for equality of their physical
marks, simultaneously under the preliminary conditional experiment. -/
theorem conditional_sameWall_of_loop_eq (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → W.loop = V.loop → SameWall W V := by
  filter_upwards [conditional_pairs_valid_lifts hb p q] with x hx W V hW hV he
  have hw := hx.1.1.1 W hW
  have hv := hx.2.1.1 V hV
  exact sameWall_of_loop_eq hw.1 hv.1 he hw.2.2 hv.2.2 (hx.1.2 W hW) (hx.2.2 V hV)

/-- This relation forgets every mark as well as the enumeration. It is
used only as an intermediate geometric equality, never as an assumption
in a final statement wrapper. -/
def SameLoops (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → ∃ V, Occurs T V ∧ W.loop = V.loop) ∧
  (∀ V, Occurs T V → ∃ W, Occurs S W ∧ W.loop = V.loop)

theorem sameSystem_sameLoops {S T : WallSystem} (h : SameSystem S T) : SameLoops S T := by
  constructor
  · intro W hW
    obtain ⟨V, hV, he⟩ := h.1 W hW
    exact ⟨V, hV, he.1⟩
  · intro V hV
    obtain ⟨W, hW, he⟩ := h.2 V hV
    exact ⟨W, hW, he.1⟩

/-- Real-lift trace rigidity removes all marking issues from the remaining
conditional determination argument. -/
theorem U6_1h_iff_joint_sameLoops (hb : S10.U6_1b) :
    S10.U6_1h ↔ ∀ p : Bool,
      ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
        SameLoops x.2.1 x.2.2 := by
  rw [U6_1h_iff_joint_sameSystem hb]
  constructor
  · exact fun h p => (h p).mono fun _ hx => sameSystem_sameLoops hx
  · intro h p
    filter_upwards [h p, conditional_sameWall_of_loop_eq hb p p] with x hx hm
    constructor
    · intro W hW
      obtain ⟨V, hV, he⟩ := hx.1 W hW
      exact ⟨V, hV, hm W V hW hV he⟩
    · intro V hV
      obtain ⟨W, hW, he⟩ := hx.2 V hV
      exact ⟨W, hW, hm W V hW hV he⟩

end CriticalFK.P208
