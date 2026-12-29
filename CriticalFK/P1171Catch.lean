import CriticalFK.P1171Gaps
import CriticalFK.P1089

/-! P1171: transfer between the counted law and the fixed outer walls, and the passage from one
cell of the canonical layer to a listed outer wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080 P202

/-- A Borel event which says that a window lies in a side of a second wall below the marked one. -/
def Caught (t : Side) (E : Marked → Window) : Set Marked :=
  {y | (∀ n, rationalPoint n ∉ points (E y)) ∨ ∃ (j : ℕ) (r : Side), (y.1.2.2 j).isSome ∧
    (selectedWall y.1.2.2 j).loop ≠ y.2.loop ∧
    sw r (selectedWall y.1.2.2 j) ≤ sw t y.2 ∧ E y ≤ sw r (selectedWall y.1.2.2 j)}

theorem measurableSet_le {X : Type} [MeasurableSpace X] {A B : X → Window} (hA : Measurable A)
    (hB : Measurable B) : MeasurableSet {x | A x ≤ B x} := by
  have he : {x | A x ≤ B x} = ⋂ F : Finset (ℕ × ℕ),
      ({x | kb F ⊆ points (A x)}ᶜ ∪ {x | kb F ⊆ points (B x)}) := by
    ext x
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    refine ⟨fun h F => or_iff_not_imp_left.2 fun h1 => (not_not.1 h1).trans h, fun h z hz => ?_⟩
    obtain ⟨F, h1, h2⟩ := exists_fb (isCompact_singleton (x := z)) (A x).isOpen
      (singleton_subset_iff.2 hz)
    exact ((h F).resolve_left (not_not.2 h2)) (fb_sub_kb F (h1 rfl))
  rw [he]
  exact MeasurableSet.iInter fun F =>
    (hA (MoT.S05M2.meas_sub (isCompact_kb F))).compl.union
      (hB (MoT.S05M2.meas_sub (isCompact_kb F)))

theorem measurableSet_caught (t : Side) {E : Marked → Window} (hE : Measurable E) :
    MeasurableSet (Caught t E) := by
  let := P12.loop_secondCountable
  have hX : ∀ j, Measurable fun y : Marked => selectedWall y.1.2.2 j := fun j =>
    (P203.measurable_selectedWall j).comp measurable_fst.snd.snd
  have h1 : MeasurableSet {y : Marked | ∀ n, rationalPoint n ∉ points (E y)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (hE (P201.meas_mem _)).compl
  have h2 : {y : Marked | ∃ (j : ℕ) (r : Side), (y.1.2.2 j).isSome ∧
      (selectedWall y.1.2.2 j).loop ≠ y.2.loop ∧
      sw r (selectedWall y.1.2.2 j) ≤ sw t y.2 ∧ E y ≤ sw r (selectedWall y.1.2.2 j)} =
      ⋃ (j : ℕ) (r : Side), {y : Marked | (y.1.2.2 j).isSome ∧
        (selectedWall y.1.2.2 j).loop ≠ y.2.loop ∧
        sw r (selectedWall y.1.2.2 j) ≤ sw t y.2 ∧ E y ≤ sw r (selectedWall y.1.2.2 j)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
  refine MeasurableSet.union h1 ?_
  refine (congrArg MeasurableSet h2).mpr ?_
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun r => ?_
  refine ((measurableSet_slot j).preimage measurable_fst).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact (measurableSet_eq_fun (P209.measurable_loop.comp (hX j))
      (P209.measurable_loop.comp measurable_snd)).compl
  · exact measurableSet_le ((measurable_sw r).comp (hX j)) ((measurable_sw t).comp measurable_snd)
  · exact measurableSet_le hE ((measurable_sw r).comp (hX j))

/-- Sample properties at almost every fixed marked wall. -/
theorem ae_marked {Λ : Measure Marked} [SFinite (Λ.map Prod.snd)] (M : Kernel S10.Wall Marked)
    [IsMarkovKernel M] (hM : Λ.map (fun y => (y.2, y)) = (Λ.map Prod.snd).compProd M)
    {A : Marked → Prop} (hA : ∀ᵐ y ∂Λ, A y) :
    ∀ᵐ V ∂Λ.map Prod.snd, ∀ᵐ y ∂M V, y.2 = V ∧ A y := by
  let := P204.wall_measurableEq
  have hm : Measurable (fun y : Marked => (y.2, y)) := measurable_snd.prodMk measurable_id
  have hq : Measure.QuasiMeasurePreserving Prod.snd (Λ.map fun y => (y.2, y)) Λ := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hm]
    exact (Measure.map_id (μ := Λ)).le.absolutelyContinuous
  have hd : ∀ᵐ z ∂Λ.map (fun y => (y.2, y)), z.2.2 = z.1 := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd.snd measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  have ha := hd.and (hq.ae hA)
  rw [hM] at ha
  exact Measure.ae_ae_of_ae_compProd ha

/-- Back from almost every fixed wall to the counted law, for a Borel event. -/
theorem ae_of_marked {Λ : Measure Marked} [SFinite (Λ.map Prod.snd)] (M : Kernel S10.Wall Marked)
    [IsMarkovKernel M] (hM : Λ.map (fun y => (y.2, y)) = (Λ.map Prod.snd).compProd M)
    {A : Set Marked} (hA : MeasurableSet A)
    (h : ∀ᵐ V ∂Λ.map Prod.snd, ∀ᵐ y ∂M V, y ∈ A) : ∀ᵐ y ∂Λ, y ∈ A := by
  have h1 : ∀ᵐ z ∂(Λ.map Prod.snd).compProd M, z.2 ∈ A :=
    (Measure.ae_compProd_iff (measurable_snd hA)).2 h
  rw [← hM] at h1
  exact ae_of_ae_map (measurable_snd.prodMk measurable_id).aemeasurable h1

/-- No wall of a Gibbs coupling passes through the coordinate pole. -/
theorem pole_free (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hG : FullSphereGibbs Q) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace := by
  obtain ⟨hH, N, hN, he, -, -⟩ := hG
  exact P1075.no_pole_of_neighbour hQ (P1089.has_neighbour hQ hH)
    (P1113.Gap2_of hF p Q hQ N hN he (P1112.Gap1_of p Q hQ N hN he))

/-- From one cell of the canonical layer to a listed outer wall. -/
theorem caught_of_cell {p : Bool} {T : WallSystem} (hT : ValidSystem p T) {V : S10.Wall}
    (hV : Occurs T V) {t : Side} {k : PlaneField} {D : JordanHierarchy}
    (hD : SideTree k T V t D)
    (hr : RealizesHierarchy (diskHierarchy (sideWindow V t) (V.datum t)
      (restrictField (sideWindow V t) k)) D) {A : Window} {i : ℕ}
    (hi : CellIndex (sideWindow V t) (P38.rootLayer (sideWindow V t) (V.datum t)
      (restrictField (sideWindow V t) k)) i)
    (hA : A ≤ S10.cell (sideWindow V t) (P38.rootLayer (sideWindow V t) (V.datum t)
      (restrictField (sideWindow V t) k)) i) :
    ∃ (j : ℕ) (r : Side), (T j).isSome ∧ (selectedWall T j).loop ≠ V.loop ∧
      sw r (selectedWall T j) ≤ sw t V ∧ A ≤ sw r (selectedWall T j) := by
  have hVv := valid_of hT hV
  have hact : P38.ActiveNode (sideWindow V t) (V.datum t)
      (restrictField (sideWindow V t) k) [i] := by
    refine ⟨trivial, ?_⟩
    simpa only [P38.nodeState, P38.nodeLayer, P202.restrict_self] using hi
  have ha := (P1089.active_iff hr [i]).2 hact
  have hw := P1089.window_eq hr ha
  obtain ⟨X, r, hX, hXe, -⟩ := hD.2.2.1 [i] (by simp) ha
  have hXv := valid_of hT hX
  have hcl : closure (X.side r) ⊆ V.side t := by
    rw [hXe, ← hD.1]; exact D.tree.child_closure i [] ha
  obtain ⟨j, hj⟩ := hX
  have hs : selectedWall T j = X := by simp [selectedWall, hj]
  refine ⟨j, r, by simp [hj], ?_, ?_, ?_⟩
  · rw [hs]
    intro he
    obtain ⟨z, hz⟩ := (trace_connected hXv).nonempty
    exact (side_disj hVv t).le_bot ⟨hcl ((P209.sides hXv r).clA hz), he ▸ hz⟩
  · rw [hs, sw_eq hXv, sw_eq hVv]
    show points _ ⊆ points _
    rw [P209.points_sideWindow hXv, P209.points_sideWindow hVv]
    exact preimage_mono (subset_closure.trans hcl)
  · rw [hs, sw_eq hXv]
    refine hA.trans ?_
    show points _ ⊆ points _
    rw [P209.points_sideWindow hXv, hXe, ← hw]
    simp only [P38.nodeState, P202.restrict_self]
    exact subset_rfl

end CriticalFK.P1171
