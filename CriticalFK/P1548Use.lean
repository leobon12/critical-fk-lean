import CriticalFK.P1548Choice
import CriticalFK.H24Plan
import CriticalFK.H24Split
import CriticalFK.P1550Defs

/-! P1548: **the repaired text is enough for Proposition 7.23.** The pools which `K13.Knows` describes leave finitely many root points in W (`root_classes`), so finitely many classes
of `Twins`; `choiceFromKnows_of` and `P7_23_of` are the theorems of `H24Plan` with the repaired text, and without `P598.Gap2`. `Gap3_of_old`: the old texts would give the new one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01
open K13 (Data IsExploration jointInput IsJointPools averaged)
open P598 (ForSurfaces Inside Alike Marked BlockData Good fieldChartKernel chartKernel below FinitelyMany localOf onField SameClass Rings Passages Ends)
open P1552 (OnCopies Classes)

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data} {U : Window}

/-- Finitely many root points in W. -/
theorem root_classes {κ : Kernel Full Seeds} (hK : K13.Knows x q U κ) {W : Window} (hW : Inside W U) :
    OnCopies x q U κ (Classes fun w w' => SameRoot W w.2 w'.2) := by
  intro _ a
  obtain ⟨N,P,O,h1,h2,h3,h4,-⟩ := H24.split hW
  filter_upwards [@hK _] with l hl
  filter_upwards [hl] with ω hω
  obtain ⟨m,c,hc⟩ := H24.classes_all fun i => hω (P i) (O i) (h2 i) (h3 i) (h4 i)
  have mem : ∀ z : ST1.Sphere, z ∈ onSphere W → ∃ i, z ∈ onSphere (P i) := by
    rintro _ ⟨w,hw,rfl⟩
    have hw' : w ∈ ⋃ i, (P i : Set ℂ) := h1 ▸ hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw'
    exact ⟨i,w,hi,rfl⟩
  refine ⟨m,c,fun s t hst hr => ?_⟩
  rcases hr with hr | hr
  · obtain ⟨i,hi⟩ := mem _ hr
    exact (hc s t hst i).2 (.inr (.inl hi))
  · obtain ⟨i,hi⟩ := mem _ hr
    exact (hc s t hst i).2 (.inr (.inr hi))

/-- Classes of copies of the input are classes of copies of input and exploration. -/
theorem lift_classes [IsMarkovKernel q] [IsProbabilityMeasure (fieldInputLaw .marks x)] {κ : Kernel Full Seeds} [IsMarkovKernel κ]
    [IsFiniteMeasure (fieldInputLaw .marks x ⊗ₘ averaged q κ)] {R : Set (SurfaceInput × SurfaceInput)}
    (h : FinitelyMany (fieldInputLaw .marks x ⊗ₘ averaged q κ) (localOf .marks U) (onField (SameClass R))) :
    OnCopies x q U κ (Classes fun w w' => (w.1,w'.1) ∈ onField (SameClass R)) := by
  intro _ a
  let M := jointInput x q ⊗ₘ κ
  let π : Full × Seeds → FieldInput × Seeds := fun r => (r.1.1,r.2)
  have ma : Measurable a := P1552.localPool_measurable U
  have mπ : Measurable π := measurable_fst.fst.prodMk measurable_snd
  have mb := P598.localOf_measurable .marks U
  have hM : fieldInputLaw .marks x ⊗ₘ averaged q κ = M.map π := K13.averaged_law q (fieldInputLaw .marks x) κ
  have hl : (fieldInputLaw .marks x ⊗ₘ averaged q κ).map (localOf .marks U) = M.map a := by
    rw [hM, Measure.map_map mb mπ]; rfl
  have hc : ∀ᵐ l ∂M.map a, P598.exterior (fieldInputLaw .marks x ⊗ₘ averaged q κ) (localOf .marks U) l = (P598.exterior M a l).map Prod.fst := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a := (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 : (fieldInputLaw .marks x ⊗ₘ averaged q κ).map (fun r => (localOf .marks U r,r.1)) =
        (fieldInputLaw .marks x ⊗ₘ averaged q κ).map (localOf .marks U) ⊗ₘ (P598.exterior M a).map Prod.fst := by
      rw [hl, Measure.compProd_map measurable_fst, ← h1, hM, Measure.map_map (mb.prodMk measurable_fst) mπ,
        Measure.map_map (measurable_id.prodMap measurable_fst) (ma.prodMk measurable_fst)]
      rfl
    have h3 := condDistrib_ae_eq_of_measure_eq_compProd (μ := fieldInputLaw .marks x ⊗ₘ averaged q κ) (X := localOf .marks U)
      (Y := Prod.fst) mb.aemeasurable measurable_fst.aemeasurable h2
    rw [hl] at h3
    exact h3.mono fun l e => e.trans (Kernel.map_apply _ measurable_fst _)
  unfold FinitelyMany at h
  rw [hl] at h
  filter_upwards [hc,h] with l e hω
  rw [e, P1552.copies_map _ measurable_fst] at hω
  refine (ae_of_ae_map (measurable_pi_iff.2 fun n => measurable_fst.comp (measurable_pi_apply n)).aemeasurable hω).mono fun ω h1 => ?_
  obtain ⟨m,hm⟩ := h1
  choose f hf hf' using hm
  have e := P598.onField_class (R := R)
  refine ⟨m,fun n => ⟨f n,hf n⟩,fun s t hst => ?_⟩
  have h2 : f s = f t := congrArg Fin.val hst
  have h3 := hf' t
  rw [← h2] at h3
  exact e.2 _ _ _ (e.1 _ _ (hf' s)) h3

theorem below_kernel (G : Set Marked) (f : Marked → BlockData) (v v' : FieldInput) : (v,v') ∈ below (fieldChartKernel G f).fst ↔ (v.1,v'.1) ∈ below (chartKernel G f).fst := by
  have h : ∀ w : FieldInput, (fieldChartKernel G f).fst w = (chartKernel G f).fst w.1 := fun w => by
    rw [Kernel.fst_apply, Kernel.fst_apply]; rfl
  unfold below
  simp only [mem_ofPred_eq, h]

end Surface

/-- `H24.choiceFromKnows_of` with the repaired text. -/
theorem choiceFromKnows_of (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g3 : Gap3)
    (g6 : K13.Gap6) (g7 : K13.Gap7) (g8 : K13.Gap8) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (hb : IsSurfaceBlocks .free x T F L) (q : Kernel K13.Input Data) (hq : IsExploration q (inputLaw x)) (K : Set ℂ) (U : Window) (hKc : IsCompact K)
    (hKU : K ⊆ (U : Set ℂ)) (hroom : LeavesRoom U) (κ : Kernel (FieldInput × Data) Seeds) (hj : IsJointPools x q seedsLaw κ) (hK : K13.Knows x q U κ) :
    ∃ D : ChartChoice U, IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
      (∀ᵐ w ∂choiceLaw .marks x (averaged q κ) D, ChoiceSucceeds .marks x K w) ∧
      ChoiceNeutral .marks x (averaged q κ) D ∧ ChoiceFinite .marks x L (averaged q κ) D := by
  have hg : ReadChart.marks ≠ ReadChart.finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hj.1
  have i5 := (p5 U).1
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc U.isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : Inside W U := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr,h0,S,hS,hS'⟩ := g3 Ω _ x T F L hb q hq K U W hKc hKW hin
  refine chart_choice p2 p3 (averaged q κ) (g1 Ω _ x T F L hb) hr h0 ?_
  have l6 := lift_classes (g6 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
  have l7 := lift_classes (g7 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
  have l8 := lift_classes (g8 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
  have l9 := root_classes hK hin
  have ma : Measurable fun r : Full × Seeds => (P599.localData .marks U r.1.1,r.2) := P1552.localPool_measurable U
  have trans : ∀ u v w, (u,v) ∈ below (chartKernel G f).fst → (v,w) ∈ below (chartKernel G f).fst → (u,w) ∈ below (chartKernel G f).fst :=
    fun u v w h h' => Measure.AbsolutelyContinuous.trans h h'
  have main := P1552.finitelyMany_of (x := x) (U := U) κ (R := below (chartKernel G f).fst) trans (by
    intro fin a
    have fin' : IsFiniteMeasure (jointInput x q ⊗ₘ κ) := fin
    have k1 := P1552.copies_all_ae (jointInput x q) κ ma (p := fun r => r ∈ S) hS
    have k2 := P598.copies_typical (jointInput x q ⊗ₘ κ) ma (p := fun l (w : Full) => P599.localData .marks U w.1 = l.1) (ae_of_all _ fun _ => rfl)
      (measurableSet_eq_fun ((P599.localData_measurable .marks U).comp measurable_snd.fst) measurable_fst.fst)
    filter_upwards [l6,l7,l8,l9,k1,k2] with l a6 a7 a8 a9 b1 b2
    filter_upwards [a6,a7,a8,a9,b1,b2] with ω a6 a7 a8 a9 b1 b2
    obtain ⟨m,c,hc⟩ := ((a6.and a7).and a8).and a9
    refine ⟨m,c,fun s t hst => ?_⟩
    obtain ⟨⟨⟨c6,c7⟩,c8⟩,c9⟩ := hc s t hst
    exact (below_kernel G f _ _).1 (hS' _ (b1 s) _ (b1 t) ⟨⟨(b2 s).trans (b2 t).symm,c6,c7,c8⟩,c9⟩))
  -- back to the relation itself
  unfold FinitelyMany at main ⊢
  filter_upwards [main] with l hl
  filter_upwards [hl] with ω hω
  obtain ⟨m,hm⟩ := hω
  refine ⟨m,fun n => ?_⟩
  obtain ⟨k,hk,h⟩ := hm n
  exact ⟨k,hk,(below_kernel G f _ _).2 ((h _).1 Measure.AbsolutelyContinuous.rfl)⟩

/-- **Proposition 7.23 from the pieces, with the repaired text** (`H24.P7_23_of`; `P598.Gap2` and `ChartsFromInput` are not used any more). `P1550.PatchPools` has the premise `P1816.MixedPair`, as the step. -/
theorem P7_23_of (hX : P1868.Installed) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g3 : Gap3) (g5 : P1550.PatchPools)
    (g6 : K13.Gap6) (g7 : K13.Gap7) (g8 : K13.Gap8) : I01.P7_23_actual := by
  intro Ω _ x T F L hb hM n K U hP
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i0 : IsFiniteMeasure (I01.inputLaw x) := by unfold I01.inputLaw; infer_instance
  obtain ⟨q,hq,ht⟩ := P1868.exists_tidy (hX .free Ω x hb.1)
  have i3 := hq.markov
  obtain ⟨κ,hκ,hK⟩ := g5 Ω _ x T F L hb hM q hq ht n K U hP
  refine ⟨averaged q κ,K13.averaged_pools q κ hκ,fun i => ?_⟩
  obtain ⟨hKc,hKU,hroom⟩ := hP.1 i
  rw [K13.averaged_patch]
  exact choiceFromKnows_of h2 g1 g3 g6 g7 g8 Ω x T F L hb q hq (K i) (U i) hKc hKU hroom _ (K13.joint_patch q κ hκ i) (hK i)

/-- The old texts would give the new one: the repair makes the statement weaker. -/
theorem Gap3_of_old (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g2 : P598.Gap2) (g3 : P598.Gap3) : Gap3 := by
  intro Ω _ x T F L hb q hq K U W hK hKW hW
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  obtain ⟨G,f,hr⟩ := P598.reading_exists h1 hb (g := .marks) (by decide) hK (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb K U W hK hKW hW G f hr
  refine ⟨G,f,⟨hr.1,hr.2.1,fun q => (hr.2.2 q).mono fun z hz hG => ⟨hz.1.2 hG,hz.2 (hz.1.2 hG)⟩⟩,
    P598.kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb K W hK hKW hW.1),{r | r.1 ∈ S},P599.ae_fst_compProd _ _ hS,fun r hr r' hr' h => hS' _ hr _ hr' h.1⟩

end CriticalFK.P1548
#print axioms CriticalFK.P1548.P7_23_of
#print axioms CriticalFK.P1548.Gap3_of_old
