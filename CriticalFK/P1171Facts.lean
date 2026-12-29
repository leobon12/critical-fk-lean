import CriticalFK.P1171Catch
import CriticalFK.P1170

/-! P1171: the fixed-wall kernel of the counted pair sample, the exact law of the two side fields
under it, and the sample facts used at a fixed outer wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080 P202

variable {p : Bool} {Q R : Measure WallSample} {K L : Kernel AuxiliaryField WallSystem}

theorem map_pairMark (hP : Pair p Q R K L) : (pairMark K L).map outerPalm = wallCampbell R := by
  have := hP.markovK
  have := hP.markovL
  exact map_outerPalm K L hP.eqR

/-- Properties of the second coupling pass to the counted pair sample. -/
theorem ae_outer (hP : Pair p Q R K L) {A : PalmSample → Prop}
    (h : ∀ᵐ x ∂wallCampbell R, A x) : ∀ᵐ y ∂pairMark K L, A (outerPalm y) := by
  rw [← map_pairMark hP] at h
  exact ae_of_ae_map measurable_outerPalm.aemeasurable h

/-- Properties of the first coupling pass to the counted pair sample. -/
theorem ae_inner (hP : Pair p Q R K L) {A : WallSample → Prop} (h : ∀ᵐ x ∂Q, A x) :
    ∀ᵐ y ∂pairMark K L, A (y.1.1, y.1.2.1) := by
  have := hP.markovK
  have := hP.markovL
  rw [← hP.eqQ] at h
  exact ae_outerMark_iff.2 ((P206.ae_conditional_product_left (η := L) h).mono fun x hx V _ => hx)

theorem shape_marginal (hP : Pair p Q R K L) :
    (pairMark K L).map Prod.snd = (wallCampbell R).map Prod.snd := by
  rw [← map_pairMark hP, Measure.map_map measurable_snd measurable_outerPalm]; rfl

theorem sigmaFinite_shape (hP : Pair p Q R K L) : SigmaFinite ((pairMark K L).map Prod.snd) := by
  rw [shape_marginal hP]; exact hP.prelimR.2.2.2.2.2.2.2.2.2

theorem marked_standardBorel : StandardBorelSpace Marked := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty S10.Wall := ⟨defaultWall⟩
  infer_instance

theorem marked_nonempty : Nonempty Marked :=
  ⟨((reduceField commonPeriod 0, fun _ => none, fun _ => none), defaultWall)⟩

/-- One kernel over the outer wall, with the exact law of the two side fields. -/
theorem exists_wall_kernel (hF : S43.U6_1a) (hP : Pair p Q R K L)
    {N : PalmSample → PlaneField} (hN : Measurable N)
    (he : ∀ᵐ x ∂wallCampbell R, N x = liftAtWall x.1.1 x.2) :
    ∃ M : Kernel S10.Wall Marked, IsMarkovKernel M ∧
      (pairMark K L).map (fun y => (y.2, y)) = ((pairMark K L).map Prod.snd).compProd M ∧
      ∀ᵐ V ∂(pairMark K L).map Prod.snd,
        P1170.GoodWall V ((M V).map fun y => N (outerPalm y)) := by
  have hν := shape_marginal hP
  have hσR : SigmaFinite ((wallCampbell R).map Prod.snd) := hP.prelimR.2.2.2.2.2.2.2.2.2
  have hσ := sigmaFinite_shape hP
  let := marked_standardBorel
  have := marked_nonempty
  obtain ⟨M, hMk, hM⟩ := P206.exists_record_kernel (pairMark K L) Prod.snd id
    measurable_snd aemeasurable_id
  refine ⟨M, hMk, hM, ?_⟩
  have hMk' : IsMarkovKernel (M.map outerPalm) := Kernel.IsMarkovKernel.map M measurable_outerPalm
  have hM' : (wallCampbell R).map (fun x => (x.2, x)) =
      ((wallCampbell R).map Prod.snd).compProd (M.map outerPalm) := by
    rw [Measure.compProd_map measurable_outerPalm, ← hν]
    refine Eq.trans ?_ (congrArg (Measure.map (Prod.map id outerPalm)) hM)
    have hx : Measurable fun x : PalmSample => (x.2, x) := measurable_snd.prodMk measurable_id
    have hy : Measurable fun y : Marked => (y.2, id y) := measurable_snd.prodMk measurable_id
    rw [← map_pairMark hP, Measure.map_map hx measurable_outerPalm,
      Measure.map_map (measurable_id.prodMap measurable_outerPalm) hy]
    rfl
  have hgood := P1170.ae_goodWall hN
    (P1170.jointSideLaws hF hP.prelimR hP.gibbsR.1 hN he) (M.map outerPalm) hM'
  rw [← hν] at hgood
  filter_upwards [hgood] with V hV
  rw [Kernel.map_apply M measurable_outerPalm, Measure.map_map hN measurable_outerPalm] at hV
  exact hV

/-- The outer wall is listed, valid and off the pole. -/
theorem outer_facts (hF : S43.U6_1a) (hP : Pair p Q R K L) : ∀ᵐ y ∂pairMark K L,
    ValidSystem p y.1.2.2 ∧ Occurs y.1.2.2 y.2 ∧ pole ∉ y.2.loop.trace := by
  have h1 := ae_outer hP (A := fun x => ValidSystem p x.1.2 ∧ Occurs x.1.2 x.2)
    (P1013.ae_wallCampbell_iff.2 (hP.prelimR.2.2.1.mono fun x hx V hV => ⟨hx.1, hV⟩))
  have h2 := ae_outer hP (A := fun x => pole ∉ x.2.loop.trace)
    (pole_free hF hP.prelimR hP.gibbsR)
  filter_upwards [h1, h2] with y h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- A selected cell is empty or a side, off the pole, below the marked wall. -/
theorem shape_facts (hF : S43.U6_1a) (hP : Pair p Q R K L) (i : Idx) {E : Marked → Window}
    (hE : ∀ᵐ y ∂pairMark K L, E y = selCell i y) :
    ∀ᵐ y ∂pairMark K L, CellShape y.2 i.1 (E y) := by
  have h1 := ae_inner hP (A := fun x => ValidSystem p x.2)
    (hP.prelimQ.2.2.1.mono fun _ h => h.1)
  have h2 := ae_inner hP (A := fun x => ∀ W, Occurs x.2 W → pole ∉ W.loop.trace)
    (P1013.ae_wallCampbell_iff.1 (pole_free hF hP.prelimQ hP.gibbsQ))
  filter_upwards [h1, h2, hE] with y hv hp he
  rw [he]
  rcases selCell_cases i y with h | ⟨W, hW, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨W, i.2.1, valid_of hv hW.1, hp W hW.1, hW.2.2.1, h⟩

/-- The side tree of a listed wall is realized by the canonical tree of the field `k`. -/
def TreeAt (p : Bool) (t : Side) (k : PlaneField) (T : WallSystem) (V : S10.Wall) : Prop :=
  ValidSystem p T ∧ Occurs T V ∧ ∃ D : JordanHierarchy, SideTree k T V t D ∧
    RealizesHierarchy (diskHierarchy (sideWindow V t) (V.datum t)
      (restrictField (sideWindow V t) k)) D

theorem tree_facts (hF : S43.U6_1a) (hP : Pair p Q R K L) (t : Side)
    {N : PalmSample → PlaneField}
    (h : ∀ᵐ x ∂wallCampbell R, ∀ s, ∃ D : JordanHierarchy, SideTree (N x) x.1.2 x.2 s D ∧
      RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
        (restrictField (sideWindow x.2 s) (N x))) D) :
    ∀ᵐ y ∂pairMark K L, TreeAt p t (N (outerPalm y)) y.1.2.2 y.2 := by
  have h1 := ae_outer hP (A := fun x => ∃ D : JordanHierarchy, SideTree (N x) x.1.2 x.2 t D ∧
      RealizesHierarchy (diskHierarchy (sideWindow x.2 t) (x.2.datum t)
        (restrictField (sideWindow x.2 t) (N x))) D) (h.mono fun x hx => hx t)
  exact (outer_facts hF hP).mp (h1.mono fun y ht hv => ⟨hv.1, hv.2.1, ht⟩)

theorem shape_le {V : S10.Wall} (hV : V.Valid) {t : Side} {E : Window} (h : CellShape V t E) :
    E ≤ sideWindow V t := by
  rcases h with h | ⟨W, s, hW, -, hsub, h⟩
  · rw [h]; exact bot_le
  · rw [h]
    show points _ ⊆ points _
    rw [P209.points_sideWindow hW, P209.points_sideWindow hV]
    exact preimage_mono hsub

end CriticalFK.P1171
