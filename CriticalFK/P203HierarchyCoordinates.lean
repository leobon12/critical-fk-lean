import CriticalFK.P203EnumeratedSigns
import CriticalFK.P203DirectedRecovery

/-! The root geometry, all oriented strict subtrees, and the root signs
retain the original disk field. This makes sign resampling a statement
about joint field laws, not just loop marginals. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

abbrev RootCoordinates := ((ℕ → Bool) × (ℕ → WallSystem)) × (ℕ → Bool)

def rootCoordinates (U : Window) (c : ℝ) (h : Fld U) : RootCoordinates :=
  (hierarchyFuture U c h, enumeratedSigns U c h)

theorem measurable_rootCoordinates (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Measurable (rootCoordinates U c) :=
  (measurable_hierarchyFuture hF hU c).prodMk (measurable_enumeratedSigns hF U c)

theorem active_sign_eq_of_rootCoordinates_eq {U : Window} {c : ℝ} {h k : Fld U}
    (he : rootCoordinates U c h = rootCoordinates U c k) {i : ℕ}
    (hi : CellIndex U (rootLayer U c h) i) :
    layerSign c (rootLayer U c h) i = layerSign c (rootLayer U c k) i := by
  have ht := (traceCode_eq_iff _ _).1 (congrArg (fun x : RootCoordinates => x.1.1) he)
  obtain ⟨n, hn⟩ := activeCellEnumeration_surjective hi
  have hs := congrFun (congrArg Prod.snd he) n
  change layerSign c (rootLayer U c h) (activeCellEnumeration U (rootLayer U c h) n) =
    layerSign c (rootLayer U c k) (activeCellEnumeration U (rootLayer U c k) n) at hs
  rw [← activeCellEnumeration_trace U ht, hn] at hs
  exact hs

theorem directed_eq_of_rootCoordinates_eq {U : Window} {c : ℝ} {h k : Fld U}
    (he : rootCoordinates U c h = rootCoordinates U c k) :
    directedDiskSystem U c h = directedDiskSystem U c k := by
  have ht := (traceCode_eq_iff _ _).1 (congrArg (fun x : RootCoordinates => x.1.1) he)
  have hsub : allDirectedSubtrees U c h = allDirectedSubtrees U c k :=
    congrArg (fun x : RootCoordinates => x.1.2) he
  have hone (i : ℕ) :
      (signedNode U c h [i]).map eraseWallLevel =
        (signedNode U c k [i]).map eraseWallLevel := by
    have ha : ActiveNode U c h [i] ↔ ActiveNode U c k [i] := by
      rw [activeNode_singleton, activeNode_singleton]
      exact cellIndex_of_trace_eq U ht i
    unfold signedNode
    rw [← ha]
    split_ifs with hi
    · simp only [Option.map_some]
      congr 1
      have hs := active_sign_eq_of_rootCoordinates_eq he
        ((activeNode_singleton U c h i).1 hi.2)
      have hs' : (c < (rootLayer U c h).label i) ↔
          (c < (rootLayer U c k).label i) := by
        change decide (c < (rootLayer U c h).label i) =
          decide (c < (rootLayer U c k).label i) at hs
        constructor
        · intro hp
          apply of_decide_eq_true
          rw [← hs]
          simp only [hp, decide_true]
        · intro hp
          apply of_decide_eq_true
          rw [hs]
          simp only [hp, decide_true]
      simp only [eraseWallLevel, nodeWall, nestingLoopReader, nodeState,
        P202.restrict_self]
      change S10.Wall.mk (compactJordanReader (windowBoundary (cell U (rootLayer U c h) i)))
        (if c < (rootLayer U c h).label i then pole else pt (rationalPoint i)) 0 =
        S10.Wall.mk (compactJordanReader (windowBoundary (cell U (rootLayer U c k) i)))
          (if c < (rootLayer U c k).label i then pole else pt (rationalPoint i)) 0
      simp only [cell_of_trace_eq U ht i, hs']
    · rfl
  have hnode (s : List ℕ) :
      (signedNode U c h s).map eraseWallLevel =
        (signedNode U c k s).map eraseWallLevel := by
    induction s using List.reverseRecOn with
    | nil => simp [signedNode]
    | append_singleton s i _ =>
      by_cases hs : s = []
      · subst s
        exact hone i
      · have hh := congrFun (congrFun hsub i) (Encodable.encode s)
        simpa [allDirectedSubtrees, eraseLevels, signedSubtreeSystem,
          Encodable.decode₂_encode, signedNode, hs] using hh
  funext n
  unfold directedDiskSystem eraseLevels signedDiskSystem
  cases Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s => exact hnode s

theorem disk_field_from_rootCoordinates (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : RootCoordinates → Fld U, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (rootCoordinates U c h) = h := by
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  letI : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  obtain ⟨R, hRm, hRe⟩ := disk_field_from_directed_walls hF hU c
  obtain ⟨_, F, hFm, hFe⟩ := Lib.N22_1.recovers_of_conull_fiber_unique
    (measurable_rootCoordinates hF hU.2 c)
    (measurable_id : Measurable (id : Fld U → Fld U)) hRe
    (fun h hh k hk he => hh.symm.trans
      ((congrArg R (directed_eq_of_rootCoordinates_eq he)).trans hk))
  exact ⟨F, hFm, hFe⟩

/-- Independent root signs can be sampled after the entire oriented future
without changing the joint law with the reconstructed original field. -/
theorem root_sign_resampling_joint (hF : S43.U6_1a) (hS : S43.U6_1a_signs)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : RootCoordinates → Fld U, Measurable R ∧
      (((gffLaw U (fun _ => c)).map (hierarchyFuture U c)).prod fairSequenceLaw).map
        (fun x => (R x, x)) =
      (gffLaw U (fun _ => c)).map (fun h => (h, rootCoordinates U c h)) := by
  obtain ⟨R, hm, he⟩ := disk_field_from_rootCoordinates hF hU c
  refine ⟨R, hm, ?_⟩
  rw [← enumeratedSigns_joint_law hF hU (hS U (Or.inl hU) c)]
  change ((gffLaw U (fun _ => c)).map (rootCoordinates U c)).map _ = _
  have hj : Measurable (fun x => (R x, x)) := hm.prodMk measurable_id
  rw [Measure.map_map hj
    (measurable_rootCoordinates hF hU.2 c)]
  exact Measure.map_congr (he.mono fun h hh => Prod.ext hh rfl)

end CriticalFK.P203
