import CriticalFK.P1941Tree
import CriticalFK.P1941Gen

/-! P1941, part 5: one draw of a node. The question is a disk with the place of the target; the noise is a field, the spare variables and the noise of the tree
space. `exists_redraw`: the conditional law of the tree space given disk, loops and target, written with this noise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open S48 (StepData LoopDisk unitLaw TreeSpace IsDiskTree TargetFree ask)
open P650

abbrev Qu := S05.D × ℝ
def quLaw : Measure Qu := (S05.K 2 1).prod P475.un
instance : IsProbabilityMeasure quLaw := by unfold quLaw; infer_instance
/-- Field and spare variables. -/
abbrev Fe := Fld dWin × Ext
def feLaw : Measure Fe := (levelLaw 0).prod extLaw
instance : IsProbabilityMeasure feLaw := by unfold feLaw; infer_instance
abbrev Nd := Fe × Nz
def ndLaw : Measure Nd := feLaw.prod nzLaw
instance : IsProbabilityMeasure ndLaw := by unfold ndLaw; infer_instance

/-- The sample with this question. -/
def draw (z : Qu × Fe) : Smp := ((z.1.1, (z.1.2, z.2.1)), z.2.2)
theorem draw_pres : MeasurePreserving draw (quLaw.prod feLaw) law :=
  ((measurePreserving_prodAssoc (S05.K 2 1) P475.un (levelLaw 0)).prod (MeasurePreserving.id extLaw)).comp
    (measurePreserving_prodAssoc quLaw (levelLaw 0) extLaw).symm

/-- The node with this question. -/
def node (z : Qu × Nd) : Om := (code (draw (z.1, z.2.1)), z.2.2)
theorem node_meas : Measurable node :=
  (code_meas.comp (draw_pres.measurable.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd.snd

theorem node_pres : MeasurePreserving node (quLaw.prod ndLaw) (codeLaw.prod nzLaw) :=
  ((MeasurePreserving.comp (MeasurePreserving.mk code_meas rfl) draw_pres).prod (MeasurePreserving.id nzLaw)).comp
    (measurePreserving_prodAssoc quLaw feLaw nzLaw).symm

/-- The loops of the disk of a node. -/
def loopsOf (n : Nd) : ST3.LoopCollection := nst n.1.1
theorem loops_pres : MeasurePreserving loopsOf ndLaw (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) :=
  (MeasurePreserving.mk nst_spec.1 nst_spec.2.1).comp ((measurePreserving_fst (μ := levelLaw 0) (ν := extLaw)).comp (measurePreserving_fst (μ := feLaw) (ν := nzLaw)))

theorem std_nd : StandardBorelSpace Nd := by
  have := standard_D
  have := standard_fld
  have a1 : StandardBorelSpace (S05.D × (I × Fld dWin)) := inferInstance
  have a2 : StandardBorelSpace Ext := StandardBorelSpace.pi_countable
  have a3 : StandardBorelSpace Fe := StandardBorelSpace.prod
  have a4 : StandardBorelSpace Grow := StandardBorelSpace.pi_countable
  have a5 : StandardBorelSpace Nz := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

theorem exists_noise : ∃ g, Gen.Redraws ndLaw loopsOf g := by
  have := std_nd
  have mL := loops_pres.measurable
  have m : Measurable fun n : Nd => (n, loopsOf n) := measurable_id.prodMk mL
  have : IsProbabilityMeasure (ndLaw.map fun n => (n, loopsOf n)) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  obtain ⟨g, mg, hg⟩ := P191.noise (Q := ndLaw.map fun n => (n, loopsOf n))
  have mg' : Measurable fun z : ST3.LoopCollection × I => (g z.1 z.2, z.1) := Measurable.prodMk mg measurable_fst
  rw [Measure.map_map measurable_snd m] at hg
  have h := congrArg (Measure.map Prod.swap) hg
  rw [Measure.map_map measurable_swap mg', Measure.map_map measurable_swap m] at h
  exact ⟨g, mL, mg, h⟩

/-- The question of a disk with loops and a target. -/
def quOf (y : LoopDisk × ℝ) : Qu := (y.1.1, y.2)
def redraw (g : ST3.LoopCollection → I → Nd) (y : LoopDisk × ℝ) (u : I) : Om := node (quOf y, g y.1.2 u)

theorem redraw_meas {g : ST3.LoopCollection → I → Nd} (hg : Measurable (Function.uncurry g)) : Measurable (Function.uncurry (redraw g)) := by
  have h1 : Measurable fun z : (LoopDisk × ℝ) × I => quOf z.1 := measurable_fst.fst.fst.prodMk measurable_fst.snd
  have h2 : Measurable fun z : (LoopDisk × ℝ) × I => g z.1.1.2 z.2 := hg.comp (measurable_fst.fst.snd.prodMk measurable_snd)
  exact node_meas.comp (h1.prodMk h2)

def redrawK (g : ST3.LoopCollection → I → Nd) (hg : Measurable (Function.uncurry g)) : Kernel (LoopDisk × ℝ) Om :=
  ⟨fun y => (volume : Measure I).map (redraw g y), by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun y => ((volume : Measure I).map (redraw g y)) B) = fun y => (volume : Measure I) (Prod.mk y ⁻¹' (Function.uncurry (redraw g) ⁻¹' B)) :=
      funext fun y => Measure.map_apply ((redraw_meas hg).comp measurable_prodMk_left) hB
    rw [e]; exact measurable_measure_prodMk_left (redraw_meas hg hB)⟩

instance redrawK_markov (g : ST3.LoopCollection → I → Nd) (hg : Measurable (Function.uncurry g)) : IsMarkovKernel (redrawK g hg) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff ((redraw_meas hg).comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

variable {S : Code → StepData} {f : LoopDisk → I → Code}

/-- **The kernel is the conditional law of the tree space, given disk, loops and target.** -/
theorem redrawK_is (F : Facts) (h : Steps S) (hf : Draws S f) {g : ST3.LoopCollection → I → Nd} (hg : Gen.Redraws ndLaw loopsOf g) :
    S48.IsRedraw (treeOf S f) (redrawK g hg.meas) := by
  refine ⟨inferInstance, ?_⟩
  have mk := P652.measurable_ask (tree_isDisk F h hf)
  have pU : IsProbabilityMeasure (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) := inferInstanceAs (IsProbabilityMeasure (unitLaw.prod P475.un))
  have hT : (treeOf S f).law.map (ask (treeOf S f)) = unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1)) := tree_free F h hf
  rw [hT, Gen.comp_noise (redraw_meas hg.meas) fun y => rfl]
  -- both sides from question, loops and a uniform variable
  let Ψ : Qu × (ST3.LoopCollection × Nd) → (LoopDisk × ℝ) × Om := fun z => (((z.1.1, z.2.1), z.1.2), node (z.1, z.2.2))
  have mΨ : Measurable Ψ := ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_fst.snd).prodMk
    (node_meas.comp (measurable_fst.prodMk measurable_snd.snd))
  have mL := loops_pres.measurable
  have e1 : (treeOf S f).law.map (fun ω => (ask (treeOf S f) ω, ω)) = (quLaw.prod (ndLaw.map fun n => (loopsOf n, n))).map Ψ := by
    show (codeLaw.prod nzLaw).map _ = _
    have ml : Measurable fun n : Nd => (loopsOf n, n) := mL.prodMk measurable_id
    have h1 := Measure.map_prod_map quLaw ndLaw (measurable_id) ml
    rw [Measure.map_id] at h1
    have mk' : Measurable fun ω : Om => (ask (treeOf S f) ω, ω) := mk.prodMk measurable_id
    rw [h1, Measure.map_map mΨ (measurable_id.prodMap ml), ← node_pres.map_eq, Measure.map_map mk' node_pres.measurable]
    refine Measure.map_congr ?_
    have q : MeasurePreserving (fun z : Qu × Nd => draw (z.1, z.2.1)) (quLaw.prod ndLaw) law :=
      draw_pres.comp ((MeasurePreserving.id quLaw).prod (measurePreserving_fst (μ := feLaw) (ν := nzLaw)))
    filter_upwards [q.quasiMeasurePreserving.ae (ask_code (f := f) F h)] with z hz
    exact Prod.ext (hz z.2.2) rfl
  have pL : ndLaw.map loopsOf = (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) := loops_pres.map_eq
  have mg' : Measurable fun z : ST3.LoopCollection × I => (z.1, g z.1 z.2) := measurable_fst.prodMk hg.meas
  have e2 : MeasurePreserving (fun z : Qu × (ST3.LoopCollection × I) => (((((z.1.1, z.2.1) : LoopDisk), z.1.2) : LoopDisk × ℝ), z.2.2))
      (quLaw.prod ((ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection).prod (volume : Measure I)))
      ((unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))).prod (volume : Measure I)) :=
    ((P1854.swap_right (S05.K 2 1) P475.un (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)).prod (MeasurePreserving.id _)).comp
      (measurePreserving_prodAssoc quLaw (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) (volume : Measure I)).symm
  have h2 := Measure.map_prod_map quLaw ((ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection).prod (volume : Measure I)) measurable_id mg'
  rw [Measure.map_id, ← pL, hg.law, pL] at h2
  have mr : Measurable fun z : (LoopDisk × ℝ) × I => (z.1, redraw g z.1 z.2) := measurable_fst.prodMk (redraw_meas hg.meas)
  rw [e1, h2, Measure.map_map mΨ (measurable_id.prodMap mg'), ← e2.map_eq, Measure.map_map mr e2.measurable]
  rfl

end CriticalFK.P1941
#print axioms CriticalFK.P1941.redrawK_is
