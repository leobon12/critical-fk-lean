import CriticalFK.P221AtlasBounds

/-! Deterministic assembly of exact caller records from whole wall histories.
The hypotheses about actual caller readouts and graph passages remain explicit. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def GraphPassages (S : WallSystem) (root : ℕ) : Prop :=
  ∀ n (z : ℂ) (r R : ℝ), r < R →
    let D := (pt ⁻¹' fullWallBall S root n)ᶜ
    let A := D ∩ ball z R
    (connectedComponentIn A ''
      {x ∈ A ∩ closedBall z r |
        ¬ closure (connectedComponentIn A x) ⊆ ball z R}).Finite

theorem finite_patterns_from_atlas {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {U : Window}
    (A : HistoryAtlas d J roots K U)
    (hJ : ∀ s, WallNullFamily (comparisonWalls (J s)))
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome)
    (hp : ∀ s, GraphPassages (comparisonWalls (J s)) (roots s))
    {T : Type*} (C : T → UnroutedCaller) (copy : T → ℕ)
    (hD : ∀ t, ∃ x, x ∈ points (C t).node.domain ∧ points (C t).node.domain =
      connectedComponentIn (callerGraphLevel (comparisonWalls (J (copy t)))
        (roots (copy t)) (C t) 0) x)
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k = frontier (points (C t).node.domain) ∪
      (points (C t).node.domain \ callerGraphLevel (comparisonWalls (J (copy t)))
        (roots (copy t)) (C t) ⟨k.val + 1, by omega⟩))
    (hcross : ∀ t, ¬ closure (points (C t).node.domain) ⊆ points U)
    (h : T → PlaneField)
    (hlocalField : ∀ s t, localField U (J s) = localField U (J t))
    (hlift : ∀ t, IsRealLift (J (copy t)) (h t))
    (hfield : ∀ t, (C t).node.field = restrictField (C t).node.domain (h t))
    (hN : ∀ t, RawDirichletReads (C t).node) :
    (range (fun t => restrictCaller (C t) (A.unionWindow 1)
      (A.origins (copy t)))).Finite := by
  let G (t : T) := callerGraphLevel (comparisonWalls (J (copy t))) (roots (copy t)) (C t)
  choose x hx hDx using hD
  have hG (t : T) (k : Fin 3) : IsOpen (G t k) :=
    ((fullWallBall_closed _ (hJ (copy t)) _ _).preimage
      OnePoint.continuous_coe).isOpen_compl
  have hmono (t : T) (k : Fin 2) : G t ⟨k.val + 1, by omega⟩ ⊆ G t 0 :=
    callerGraphLevel_antitone _ _ _ (by omega)
  have hpass (t : T) (i : A.Index) (k : Fin 3) (a b : ℝ) (hab : a < b) :
      let L := G t k ∩ points (A.patch b i)
      (connectedComponentIn L ''
        {y ∈ L ∩ points (A.patch a i) |
          ¬ closure (connectedComponentIn L y) ⊆ points (A.patch b i)}).Finite := by
    have hf := hp (copy t) ((C t).depth + k.val) i.val.val
      (a * A.radius i.val) (b * A.radius i.val)
      (mul_lt_mul_of_pos_right hab (A.positive i.val))
    apply hf.subset (image_mono ?_)
    intro y hy
    exact ⟨⟨hy.1.1, ball_subset_closedBall hy.1.2⟩, hy.2⟩
  obtain ⟨lo, hi, hb⟩ := atlas_used_depth_bounds hd A hJ hm hr
  have hbounds (t : T) (i : A.Index) :=
    hb (copy t) (C t) ⟨x t, hx t, hDx t⟩ (hT t) (hcross t) i
  have hlocal := atlas_finite_used_levels hd A C copy lo hi hbounds
  have hVB : ∀ i : A.Index, A.patch 1 i ≤ A.patch 2 i :=
    fun i => A.patch_mono (by norm_num) i
  have hBO : ∀ i : A.Index, A.patch 2 i ≤ A.patch 3 i :=
    fun i => A.patch_mono (by norm_num) i
  have hpassD := fun t i => hpass t i 0 2 3 (by norm_num)
  have hpassG := fun t i (k : Fin 2) =>
    hpass t i ⟨k.val + 1, by omega⟩ 1 2 (by norm_num)
  obtain ⟨hdom, htrace, hcomp⟩ := finite_geometry_of_patches C G x
    (A.patch 1) (A.patch 2) (A.patch 3) hVB hBO
    (fun i => (convex_ball i.val.val (3 * A.radius i.val)).isPreconnected)
    hG hmono hDx hT hlocal
    (fun t i hc => hcross t (hc.trans (subset_closure.trans
      (A.patch_closure (by norm_num) i)))) hpassD hpassG
  have hstage := finite_stage_passages_of_patches C G x
    (A.patch 1) (A.patch 2) hVB hmono hDx hT hpassG
  apply finite_patterns_of_patch_readouts C (A.patch 1) (A.patch 2)
    (A.unionWindow 1) (A.unionWindow 2) U rfl rfl hVB
    (subset_closure.trans (A.union_closure (by norm_num))) (A.union_bounded 2)
    hdom htrace hcomp hstage (fun t => J (copy t)) h
    (fun s t => hlocalField (copy s) (copy t)) hlift hfield hN
    (fun t => ⟨x t, hx t⟩) (fun t => A.origins (copy t))
    (A.chartList.map (A.patch 3)) (fun t => A.origins_charts (copy t))
    (fun _ => lo) (fun _ => hi)
  intro t e he huse
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact hbounds t i huse

end CriticalFK.P221
