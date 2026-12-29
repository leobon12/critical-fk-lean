import CriticalFK.P1637Defs
import CriticalFK.P908Rim
import CriticalFK.P492SmallCells
import CriticalFK.P660FanGood

/-! P1699: the places of the cells of the glued sphere are a Borel function of the pair of fans and of the weld. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1699
open S48 S07 S08 I01 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The charts of the cells, with the measurable version of the ranks. -/
def viewM (Φ : FanSpace T Z) (z : Z) : List ℕ → List ℕ → ℂ → ℂ
  | _, [] => id
  | b, i :: a => T.map (Φ.node z b) (P908.rankM (Φ.path z b) i) ∘ viewM Φ z (b ++ [i]) a

theorem viewM_eq {Φ : FanSpace T Z} {z : Z} (h : ∀ a, Φ.path z a ∈ P660.RankSet) : ∀ a b, viewM Φ z b a = Φ.viewFrom z b a
  | [], _ => rfl
  | i :: a, b => by
    change T.map (Φ.node z b) (P908.rankM (Φ.path z b) i) ∘ viewM Φ z (b ++ [i]) a =
      T.map (Φ.node z b) (bySize (Φ.path z b) i) ∘ Φ.viewFrom z (b ++ [i]) a
    rw [viewM_eq h a, P908.bySize_eq (h b)]

theorem viewM_measurable {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ a b, Measurable fun p : Z × ℂ => viewM Φ p.1 b a p.2
  | [], _ => measurable_snd
  | i :: a, b => by
    have hT := h.1
    have hs : Measurable fun q : ℕ × Ω => T.shut q.2 q.1 := measurable_from_prod_countable_right fun n =>
      ContinuousMap.measurable_iff_eval.2 fun w => hT.2.2.2.2.1 n w
    have hn : Measurable fun p : Z × ℂ => Φ.node p.1 b := (h.2.2.2.2.1 b).comp measurable_fst
    have hr : Measurable fun p : Z × ℂ => P908.rankM (Φ.path p.1 b) i :=
      (P908.measurable_rankM i).comp (hT.2.2.1.comp hn)
    have h1 : Measurable fun p : Z × ℂ => T.shut (Φ.node p.1 b) (P908.rankM (Φ.path p.1 b) i) :=
      Measurable.comp (g := fun q : ℕ × Ω => T.shut q.2 q.1) (f := fun p : Z × ℂ => (P908.rankM (Φ.path p.1 b) i, Φ.node p.1 b))
        hs (hr.prodMk hn)
    exact P492.measurable_ext_joint.comp (h1.prodMk (viewM_measurable h a (b ++ [i])))

theorem view_continuous {Φ : FanSpace T Z} {z : Z} (h : ∀ a, P660.GoodStep T (Φ.node z a)) :
    ∀ a b, ContinuousOn (Φ.viewFrom z b a) (closedBall 0 1)
  | [], _ => continuousOn_id
  | i :: a, b => (P492.continuousOn_ext _).comp (view_continuous h a (b ++ [i])) (P660.view_maps h a (b ++ [i]))

theorem closureExtension_joint : Measurable fun p : SphereClosureMap × ℂ => closureExtension p.1 p.2 := by
  let s : Set (SphereClosureMap × ℂ) := {p | p.2 ∈ closedBall 0 1}
  have hs : MeasurableSet s := measurable_snd isClosed_closedBall.measurableSet
  have hf : Measurable (fun p : s => p.val.1 (⟨p.val.2, p.property⟩ : S07.ClosedDisk)) := by
    apply Continuous.measurable
    exact continuous_eval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  exact hf.dite measurable_const hs

/-- A dense sequence of the closed disk. -/
def dot (n : ℕ) : S07.ClosedDisk :=
  have : Nonempty S07.ClosedDisk := ⟨⟨0, by simp⟩⟩
  TopologicalSpace.denseSeq S07.ClosedDisk n

theorem hit_iff {f : ℂ → ST1.Sphere} (hf : ContinuousOn f (closedBall 0 1)) {U : Set ST1.Sphere} (hU : IsOpen U) :
    (f '' closedBall 0 1 ∩ U).Nonempty ↔ ∃ n, f (dot n).1 ∈ U := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hu⟩
    have hc : Continuous fun v : S07.ClosedDisk => f v.1 := continuousOn_iff_continuous_domRestrict.1 hf
    have : Nonempty S07.ClosedDisk := ⟨⟨0, by simp⟩⟩
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq S07.ClosedDisk).exists_mem_open (hU.preimage hc) ⟨⟨w, hw⟩, hu⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨_, (dot n).2, rfl⟩, hn⟩

theorem ballUnion_open (i : ℕ) : IsOpen (ballUnion i) :=
  isOpen_biUnion fun _ _ => isOpen_ball

/-- The places of the cells of the sphere glued from q by e. -/
def placesOf (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → SphereClosureMap) : Placements := fun A i =>
  decide (gluedCell Φ q e A ∩ ballUnion i).Nonempty

/-- The Borel version. -/
def placesM (Φ : FanSpace T Z) (p : (Bool → Z) × (Bool → SphereClosureMap)) : Placements := fun A i =>
  decide (∃ n, closureExtension (p.2 (P661.sideOf A).1) (viewM Φ (p.1 (P661.sideOf A).1) [] (P661.sideOf A).2 (dot n).1) ∈ ballUnion i)

theorem placesM_measurable {Φ : FanSpace T Z} (h : IsFan Φ) : Measurable (placesM Φ) := by
  refine measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun p => placesM Φ p A i) ⁻¹' {true} = ⋃ n, {p : (Bool → Z) × (Bool → SphereClosureMap) |
      closureExtension (p.2 (P661.sideOf A).1) (viewM Φ (p.1 (P661.sideOf A).1) [] (P661.sideOf A).2 (dot n).1) ∈ ballUnion i} := by
    ext p; simp [placesM]
  rw [this]
  refine .iUnion fun n => ?_
  have h1 : Measurable fun p : (Bool → Z) × (Bool → SphereClosureMap) => viewM Φ (p.1 (P661.sideOf A).1) [] (P661.sideOf A).2 (dot n).1 :=
    Measurable.comp (g := fun x : Z × ℂ => viewM Φ x.1 [] (P661.sideOf A).2 x.2)
      (f := fun p : (Bool → Z) × (Bool → SphereClosureMap) => (p.1 (P661.sideOf A).1, (dot n).1)) (viewM_measurable h _ [])
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_const)
  exact (closureExtension_joint.comp (((measurable_pi_apply _).comp measurable_snd).prodMk h1)) (ballUnion_open i).measurableSet

theorem places_eq {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)} (h : ∀ s a, P660.GoodStep T (Φ.node (q.2 s) a))
    (h' : ∀ s a, Φ.path (q.2 s) a ∈ P660.RankSet) (e : Bool → SphereClosureMap) : placesM Φ (q.2, e) = placesOf Φ q e := by
  funext A i
  have hc : ContinuousOn (fun w => closureExtension (e (P661.sideOf A).1) (Φ.view (q.2 (P661.sideOf A).1) (P661.sideOf A).2 w))
      (closedBall 0 1) := by
    have h1 : ContinuousOn (closureExtension (e (P661.sideOf A).1)) (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (e (P661.sideOf A).1).continuous.congr fun z => ?_
      exact (show closureExtension (e (P661.sideOf A).1) z.1 = _ from dite_eq_left z.2).symm
    exact h1.comp (view_continuous (h _) _ []) (P660.view_maps (h _) _ [])
  have h2 := hit_iff hc (ballUnion_open i)
  simp only [placesM, placesOf, viewM_eq (h' _), decide_eq_decide]
  rw [← h2, gluedCell, image_image]

end CriticalFK.P1699
#print axioms CriticalFK.P1699.places_eq
#print axioms CriticalFK.P1699.placesM_measurable
