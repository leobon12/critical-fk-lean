import CriticalFK.P203SignedConditional

/-! Erasing absolute midpoint levels retains the entire oriented tree.
Its law is independent of the constant boundary height. This is needed
before removing the first-layer labels from a conditional subtree law. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def eraseWallLevel (W : S10.Wall) : S10.Wall := ⟨W.loop, W.leftPoint, 0⟩

def eraseLevels (S : WallSystem) : WallSystem := fun n =>
  (S n).map eraseWallLevel

theorem measurable_eraseWallLevel : Measurable eraseWallLevel := by
  apply measurable_comap_iff.mpr
  exact P206.measurable_wallCode.fst.prodMk
    (P206.measurable_wallCode.snd.fst.prodMk measurable_const)

theorem measurable_eraseLevels : Measurable eraseLevels := by
  apply measurable_pi_iff.2
  intro n
  have hm := Lib.N34_2.measurable_option_elim
    (measurable_someWall.comp measurable_eraseWallLevel) (none : Option S10.Wall)
  convert hm.comp (show Measurable (fun S : WallSystem => S n) from
    measurable_pi_apply n) using 1
  funext S
  simp only [eraseLevels, Function.comp_apply]
  cases S n <;> rfl

def directedDiskSystem (U : Window) (c : ℝ) (h : Fld U) : WallSystem :=
  eraseLevels (signedDiskSystem U c h)

theorem measurable_directedDiskSystem (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) :
    Measurable (fun p : ℝ × Fld U => directedDiskSystem U p.1 p.2) :=
  measurable_eraseLevels.comp (measurable_signedDiskSystem hF.1 hU)

theorem directedDiskSystem_heightShift {U : Window} {c d : ℝ} {h : Fld U}
    (hh : ∀ s, ActiveNode U c h s →
      HeightCompatible d (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h)) :
    directedDiskSystem U (c + d) (fieldHeightEquiv U d h) =
      directedDiskSystem U c h := by
  funext n
  unfold directedDiskSystem eraseLevels signedDiskSystem
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s =>
    simp only [signedNode, (heightCompatible_tree hh s).1]
    split_ifs with hs
    · cases s with
      | nil => exact (hs.1 rfl).elim
      | cons i s =>
        have hp := (heightCompatible_tree hh s).2 hs.2.1
        have hc := (heightCompatible_tree hh (i :: s)).2 hs.2
        simp only [Option.map_some, eraseWallLevel, nodeWall, nestingLoopReader,
          hp, hc, add_lt_add_iff_right]
    · rfl

theorem ae_directedDiskSystem_heightShift (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c d : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      directedDiskSystem U (c + d) (fieldHeightEquiv U d h) =
        directedDiskSystem U c h :=
  (s43_ae_node_heightCompatible hF hU c d).mono
    fun _ hh => directedDiskSystem_heightShift hh

theorem directedDiskSystem_law_independent_height (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    (gffLaw U (fun _ => c)).map (directedDiskSystem U c) =
      (gffLaw U (fun _ => 0)).map (directedDiskSystem U 0) := by
  have hs := ae_directedDiskSystem_heightShift hF hU 0 c
  have hmap := gff_map_fieldHeightEquiv (LQGMetric.zbAdmissible_of_isBounded hU.2) 0 c
  simp only [zero_add] at hs hmap
  have hm : Measurable (directedDiskSystem U c) :=
    (measurable_directedDiskSystem hF hU.2).comp
      (measurable_const.prodMk measurable_id)
  rw [← hmap, Measure.map_map hm (fieldHeightEquiv U c).measurable]
  exact Measure.map_congr hs

/-- Conditional on the labelled first layer, the entire oriented subtrees
have a product law that depends only on the cell domains. In particular,
none of the first-layer labels remains in the right-hand side. -/
theorem fibre_directedSubtrees_product (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ (n : ℕ) (i : Fin n → ℕ),
      Function.Injective i → (∀ j, CellIndex U (rootLayer U c h) (i j)) →
      let C := fun j => cell U (rootLayer U c h) (i j)
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
        (fun k => fun j => eraseLevels (signedSubtreeSystem U c k [i j])) =
      Measure.pi (fun j => (gffLaw (C j) (fun _ => 0)).map (directedDiskSystem (C j) 0)) := by
  let P := signedRootCoupling U c
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map hF.1 hU c).2
  letI : IsProbabilityMeasure P := hP.1
  have hm := measurable_rootLayer hF.1 U c
  have hp := fibre_cell_readouts_product (LQGMetric.zbAdmissible_of_isBounded hU.2) hP
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hp
  have hgeo := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hP.2.2.1
  filter_upwards [hr, fibre_graph (P := P) hm rfl, hgeo] with h hh hg hx n i hi ha
  let C (j : Fin n) := cell U (rootLayer U c h) (i j)
  let l (j : Fin n) := (rootLayer U c h).label (i j)
  let F (j : Fin n) := directedDiskSystem (C j) (l j)
  have hC (j : Fin n) : S43.BoundedDisk (C j) :=
    boundedDisk_cell hU hx.1 hx.2.2.1 (ha j)
  have hFm (j : Fin n) : Measurable (F j) :=
    (measurable_directedDiskSystem hF (hC j).2).comp
      (measurable_const.prodMk measurable_id)
  calc
    _ = Measure.pi (fun j => (gffLaw (C j) (fun _ => l j)).map (F j)) := by
      refine Eq.trans ?_ (hh n i hi ha (fun _ => WallSystem) F hFm)
      apply Measure.map_congr
      have hs : ∀ j, ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
          signedSubtreeSystem U c k [i j] =
            signedDiskSystem (C j) (l j) (restrictField (C j) k) :=
        fun j => signed_subtree_eq_in_fibre hg (ha j)
      filter_upwards [ae_all_iff.2 hs] with k hk
      exact funext fun j => congrArg eraseLevels (hk j)
    _ = _ := by
      congr 1
      funext j
      exact directedDiskSystem_law_independent_height hF (hC j) (l j)

end CriticalFK.P203
