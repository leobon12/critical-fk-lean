import CriticalFK.P801RecoveryDefs
import CriticalFK.P208Traces
import CriticalFK.P205Palm

/-! Deterministic transfers for the exact pair-law certificates. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.P1017
open S10 P801

/-- Changing the auxiliary point or enumeration preserves the side trees. -/
theorem sideTree_sameSystem {h : PlaneField} {S T : WallSystem}
    {W V : S10.Wall} {s : Side} {D : JordanHierarchy}
    (hs : SameSystem S T) (hw : SameWall W V) (hd : SideTree h S W s D) :
    SideTree h T V s D := by
  refine ⟨hd.1.trans (P208.sameWall_side hw s), ?_, ?_, ?_⟩
  · simpa only [realSideMean, P208.sameWall_actualLevel hw] using hd.2.1
  · intro a ha hactive
    obtain ⟨X, t, hX, hx, hh⟩ := hd.2.2.1 a ha hactive
    obtain ⟨Y, hY, he⟩ := hs.1 X hX
    refine ⟨Y, t, hY, (P208.sameWall_side he t).symm.trans hx, ?_⟩
    simpa only [realSideMean, P208.sameWall_actualLevel he] using hh
  · intro Y hY hy
    obtain ⟨X, hX, he⟩ := hs.2 Y hY
    have hx : X.loop.trace ⊆ W.side s := by
      simpa only [he.1, P208.sameWall_side hw s] using hy
    obtain ⟨a, t, ha, hactive, ht⟩ := hd.2.2.2 X hX hx
    exact ⟨a, t, ha, hactive, (P208.sameWall_side he t).symm.trans ht⟩

theorem sphericalHierarchy_sameSystem {h : PlaneField} {S T : WallSystem}
    (hs : SameSystem S T) (hg : SphericalHierarchy h S) : SphericalHierarchy h T := by
  constructor
  · intro V hV
    obtain ⟨W, hW, he⟩ := hs.2 V hV
    simpa only [IsActualLevel, he.2.2, P208.sameWall_actualLevel he,
      P208.sameWall_sideChart he] using hg.1 W hW
  · intro V hV s
    obtain ⟨W, hW, he⟩ := hs.2 V hV
    obtain ⟨D, hd, hnull, hsign⟩ := hg.2 W hW s
    exact ⟨D, sideTree_sameSystem hs he hd, hnull, hsign⟩

/-- One constant changes every real level by the same amount. The chosen
levels are genuine, so no assertion about junk epsilon values is needed. -/
theorem actualLevel_change_lift {J : AuxiliaryField} {h k : PlaneField}
    (hh : IsRealLift J h) (hk : IsRealLift J k) {W : S10.Wall}
    (hW : W.Valid) (hl : LiftAtWall J W (liftAtWall J W))
    {φ : PlaneTest} (hφ : mass φ = 1) :
    actualLevel k W = actualLevel h W + (k φ - h φ) := by
  rw [(P205.actualLevel_eq hW hk hl hφ).2,
    (P205.actualLevel_eq hW hh hl hφ).2]
  ring

/-- A shift changes no cell geometry or active addresses. -/
def heightShift (D : JordanHierarchy) (d : ℝ) : JordanHierarchy where
  tree := D.tree
  height := fun a => D.height a + d
  root_active := D.root_active
  jordan := D.jordan
  steps := by
    intro i a ha
    rcases D.steps i a ha with he | he
    · left; linarith
    · right; linarith
  finite_large := D.finite_large
  dense_children := D.dense_children
  shrink := D.shrink

theorem sideTree_change_height {h k : PlaneField} {S : WallSystem}
    {W : S10.Wall} {s : Side} {D : JordanHierarchy} {d : ℝ}
    (hW : Occurs S W)
    (he : ∀ V, Occurs S V → actualLevel k V = actualLevel h V + d)
    (hd : SideTree h S W s D) : SideTree k S W s (heightShift D d) := by
  have hm (V : S10.Wall) (hV : Occurs S V) (t : Side) :
      realSideMean k V t = realSideMean h V t + d := by
    simp only [realSideMean, he V hV, sideHeight]
    ring
  refine ⟨hd.1, ?_, ?_, hd.2.2.2⟩
  · change D.height [] + d = realSideMean k W s
    rw [hd.2.1, hm W hW s]
  · intro a ha hactive
    obtain ⟨V, t, hV, ht, hv⟩ := hd.2.2.1 a ha hactive
    refine ⟨V, t, hV, ht, ?_⟩
    change realSideMean k V t = D.height a + d
    rw [hm V hV t, hv]

theorem sphericalHierarchy_change_lift {J : AuxiliaryField} {h k : PlaneField}
    {p : Bool} {S : WallSystem} (hv : ValidSystem p S)
    (hh : IsRealLift J h) (hk : IsRealLift J k)
    (hl : ∀ W, Occurs S W → LiftAtWall J W (liftAtWall J W))
    (hg : SphericalHierarchy h S) : SphericalHierarchy k S := by
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  let d := k φ - h φ
  have he (W : S10.Wall) (hW : Occurs S W) :
      actualLevel k W = actualLevel h W + d :=
    actualLevel_change_lift hh hk (hv.1 W hW).1 (hl W hW) hφ
  constructor
  · intro W hW
    exact (P205.actualLevel_eq (hv.1 W hW).1 hk (hl W hW) hφ).1
  · intro W hW s
    obtain ⟨D, hd, hnull, hsign⟩ := hg.2 W hW s
    refine ⟨heightShift D d, sideTree_change_height hW he hd, hnull, ?_⟩
    intro a ha σ hσ
    apply (hsign a ha σ hσ).mono
    rintro i ⟨hi, heq⟩
    refine ⟨hi, ?_⟩
    change D.height (i :: a) + d = D.height a + d + σ * (2 * heightGap)
    rw [heq]
    ring

/-- The wall-normalized level difference is independent of the common
real lift, including when the stored residues straddle the period cut. -/
theorem actualLevel_normalization {J : AuxiliaryField} {h : PlaneField}
    {W V : S10.Wall} (hh : IsRealLift J h) (hW : W.Valid) (hV : V.Valid)
    (hlW : LiftAtWall J W (liftAtWall J W))
    (hlV : LiftAtWall J V (liftAtWall J V)) :
    actualLevel (liftAtWall J V) W - V.datum Side.left =
      actualLevel h W - realSideMean h V Side.left := by
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  rw [(P205.actualLevel_eq hW hlV.1 hlW hφ).2,
    (P205.actualLevel_eq hW hh hlW hφ).2]
  unfold realSideMean
  rw [(P205.actualLevel_eq hV hh hlV hφ).2]
  simp only [Wall.datum, sideHeight]
  ring

/-- Contained-loop preservation already includes LOC' for strict descendants. -/
theorem descendants_of_contained {O : Region} {S T : WallSystem}
    (hc : SameContainedWalls O S T) :
    DescendantAgreement O S T ∧ DescendantAgreement O T S := by
  constructor
  · intro W s _ hs V hV hsub
    exact hc.1 V hV (hsub.trans hs)
  · intro W s _ hs V hV hsub
    obtain ⟨X, hX, he⟩ := hc.2 V hV (hsub.trans hs)
    exact ⟨X, hX, P208.sameWall_symm he⟩

end CriticalFK.P1017
