import CriticalFK.P1941Step

/-! P1941, part 4: the tree space `treeOf S f`. A sample point is the code of one step and fresh noise; the shifts draw the steps of the pieces from the noise,
given the pieces with their loops, so they do not see the fields of the sample. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open S48 (StepData LoopDisk unitLaw TreeSpace IsDiskTree TargetFree)
open P650

abbrev Grow := List ℕ → I
def growLaw : Measure Grow := Measure.infinitePi fun _ : List ℕ => (volume : Measure I)
instance : IsProbabilityMeasure growLaw := by unfold growLaw; infer_instance
abbrev Nz := ℕ → Grow
def nzLaw : Measure Nz := Measure.infinitePi fun _ : ℕ => growLaw
instance : IsProbabilityMeasure nzLaw := by unfold nzLaw; infer_instance
abbrev Om := Code × Nz
instance code_space : MeasurableSpace Code := Prod.instMeasurableSpace
instance om_space : MeasurableSpace Om := Prod.instMeasurableSpace
instance oms_space : MeasurableSpace (ℕ → Om) := MeasurableSpace.pi

/-- The noise of a piece: one number for its step, the rest for its own pieces. -/
def sprout (f : LoopDisk → I → Code) (z : LoopDisk × Grow) : Om := (f z.1 (z.2 []), fun m a => z.2 (m :: a))

def treeOf (S : Code → StepData) (f : LoopDisk → I → Code) : TreeSpace Om where
  law := codeLaw.prod nzLaw
  disk p := (S p.1).disk
  branch p := (S p.1).branch
  shut p := (S p.1).shut
  shift n p := sprout f ((S p.1).kids n, p.2 n)

/-- f draws a code, given the disk with its loops. -/
structure Draws (S : Code → StepData) (f : LoopDisk → I → Code) : Prop where
  meas : Measurable (Function.uncurry f)
  law : (unitLaw.prod (volume : Measure I)).map (fun z => (f z.1 z.2, z.1)) = codeLaw.map fun e => (e, (S e).disk)

variable {S : Code → StepData} {f : LoopDisk → I → Code}

/-- What holds for the steps of the samples holds for the steps of the codes. -/
theorem Steps.map_eq (h : Steps S) {A : Type} [MeasurableSpace A] (H : StepData → A) (hH : Measurable fun e => H (S e)) :
    codeLaw.map (fun e => H (S e)) = law.map fun w => H (step w) := by
  unfold codeLaw
  rw [Measure.map_map hH code_meas]
  exact Measure.map_congr (h.same.mono fun w hw => congrArg H hw)

theorem Steps.disk_law (h : Steps S) : codeLaw.map (fun e => (S e).disk) = unitLaw := (h.map_eq StepData.disk h.disk).trans P650.disk_law

theorem exists_draws (h : Steps S) : ∃ f, Draws S f := by
  have := std_code
  have m : Measurable fun e => (e, (S e).disk) := measurable_id.prodMk h.disk
  have : IsProbabilityMeasure (codeLaw.map fun e => (e, (S e).disk)) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  obtain ⟨f, mf, hf⟩ := P191.noise (Q := codeLaw.map fun e => (e, (S e).disk))
  rw [Measure.map_map measurable_snd m, show Prod.snd ∘ (fun e => (e, (S e).disk)) = fun e => (S e).disk from rfl, h.disk_law] at hf
  exact ⟨f, mf, hf⟩

theorem Draws.pres (hf : Draws S f) (h : Steps S) : MeasurePreserving (fun z : LoopDisk × I => f z.1 z.2) (unitLaw.prod volume) codeLaw := by
  have m : Measurable fun z : LoopDisk × I => f z.1 z.2 := hf.meas
  refine ⟨m, ?_⟩
  have e := congrArg (Measure.map Prod.fst) hf.law
  rw [Measure.map_map measurable_fst (m.prodMk measurable_fst), Measure.map_map measurable_fst (Measurable.prodMk measurable_id h.disk : Measurable fun e => (e, (S e).disk))] at e
  exact e.trans Measure.map_id

theorem Draws.fibre (hf : Draws S f) (h : Steps S) : ∀ᵐ z ∂unitLaw.prod (volume : Measure I), (S (f z.1 z.2)).disk = z.1 := by
  have := P485.eq_loopDisk
  have m : Measurable fun e => (e, (S e).disk) := measurable_id.prodMk h.disk
  have hE : MeasurableSet {q : Code × LoopDisk | (S q.1).disk = q.2} := measurableSet_eq_fun (h.disk.comp measurable_fst) measurable_snd
  have c1 : ∀ᵐ q ∂codeLaw.map (fun e => (e, (S e).disk)), (S q.1).disk = q.2 :=
    (ae_map_iff m.aemeasurable hE).2 (Eventually.of_forall fun _ => rfl)
  rw [← hf.law] at c1
  exact ae_of_ae_map (Measurable.prodMk hf.meas measurable_fst).aemeasurable c1

/-- The number of the root and the rest. -/
theorem ungraft_law : MeasurePreserving (fun U : Grow => (U [], fun (m : ℕ) (a : List ℕ) => U (m :: a))) growLaw ((volume : Measure I).prod nzLaw) := by
  have m : Measurable fun U : Grow => (U [], fun (m : ℕ) (a : List ℕ) => U (m :: a)) := by fun_prop
  refine ⟨m, ?_⟩
  have h := P485.graft_law (volume : Measure I)
  have e : growLaw = Measure.map P485.graft ((volume : Measure I).prod nzLaw) := h.map_eq.symm
  rw [e, Measure.map_map m h.measurable]
  exact Measure.map_id

theorem Draws.sprout_law (hf : Draws S f) (h : Steps S) : MeasurePreserving (sprout f) (unitLaw.prod growLaw) (codeLaw.prod nzLaw) :=
  ((hf.pres h).prod (MeasurePreserving.id nzLaw)).comp ((measurePreserving_prodAssoc unitLaw (volume : Measure I) nzLaw).symm.comp
    ((MeasurePreserving.id unitLaw).prod ungraft_law))

theorem kids_all (h : Steps S) : Measurable fun e => (S e).kids := measurable_pi_iff.2 h.kids

theorem path_kids (F : Facts) (h : Steps S) : MeasurePreserving (fun e => ((S e).path, (S e).kids)) codeLaw
    ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw)) := by
  have m := h.path.prodMk (kids_all h)
  refine ⟨m, (h.map_eq (fun s => (s.path, s.kids)) m).trans ?_⟩
  exact kids_law F.roots.1 (dsk_meas F.roots) F.charts.1 (disks_of F.roots) (fresh_of F.roots F.charts (P1720.Gap4_of F.fresh P1719.critMap F.roots F.fits F.charts))

variable (F : Facts) (h : Steps S) (hf : Draws S f)
include F h hf

/-- The step at a sample point of the tree space is the step of its code. -/
theorem step_tree : ∀ᵐ p ∂(treeOf S f).law, (treeOf S f).step p = S p.1 := by
  have := split_prob F.roots
  have h1 : ∀ᵐ p ∂codeLaw.prod nzLaw, ∀ n, (S (f ((S p.1).kids n) (p.2 n []))).disk = (S p.1).kids n := by
    refine ae_all_iff.2 fun n => ?_
    have q1 : MeasurePreserving (fun e => (S e).kids n) codeLaw unitLaw :=
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => unitLaw) n).comp measurePreserving_snd).comp (path_kids F h)
    have q2 : MeasurePreserving (fun V : Nz => V n []) nzLaw (volume : Measure I) :=
      (measurePreserving_eval_infinitePi (fun _ : List ℕ => (volume : Measure I)) []).comp (measurePreserving_eval_infinitePi (fun _ : ℕ => growLaw) n)
    exact (q1.prod q2).quasiMeasurePreserving.ae (hf.fibre h)
  filter_upwards [h1] with p hp
  have e : (fun n => (S (f ((S p.1).kids n) (p.2 n []))).disk) = (S p.1).kids := funext hp
  show (⟨(S p.1).disk, (S p.1).branch, (S p.1).shut, fun n => (S (f ((S p.1).kids n) (p.2 n []))).disk⟩ : StepData) = S p.1
  rw [e]

theorem tree_isDisk : IsDiskTree (treeOf S f) := by
  have := split_prob F.roots
  have ms := hf.sprout_law h
  have m0 : ∀ n, Measurable fun p : Om => ((S p.1).kids n, p.2 n) := fun n => ((h.kids n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨inferInstanceAs (IsProbabilityMeasure (codeLaw.prod nzLaw)), h.disk.comp measurable_fst, h.path.comp measurable_fst,
    fun n => ms.measurable.comp (m0 n), fun n z => (h.shut n z).comp measurable_fst, ?_, ?_, ?_⟩
  · exact ((MeasurePreserving.mk h.disk h.disk_law).comp (measurePreserving_fst (μ := codeLaw) (ν := nzLaw))).map_eq
  · have a1 := (path_kids F h).prod (MeasurePreserving.id nzLaw)
    have a2 := measurePreserving_prodAssoc (S07.uniformSplitLaw 1) (Measure.infinitePi fun _ : ℕ => unitLaw) nzLaw
    have a3 := P485.zip_law unitLaw growLaw
    have a4 : MeasurePreserving (fun (z : ℕ → LoopDisk × Grow) n => sprout f (z n)) (Measure.infinitePi fun _ : ℕ => unitLaw.prod growLaw)
        (Measure.infinitePi fun _ : ℕ => codeLaw.prod nzLaw) := by
      refine ⟨measurable_pi_iff.2 fun n => ms.measurable.comp (measurable_pi_apply n), ?_⟩
      rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => unitLaw.prod growLaw) (f := fun _ => sprout f) fun _ => ms.measurable, ms.map_eq]
    exact (((MeasurePreserving.id (S07.uniformSplitLaw 1)).prod (a4.comp a3)).comp (a2.comp a1)).map_eq
  · have g1 : ∀ᵐ e ∂codeLaw, S48.StepGeometry (S e) := by
      have := standard_smp
      have := std_code
      have g2 : ∀ᵐ w ∂law, S48.StepGeometry (S (code w)) := by filter_upwards [F.good, h.same] with w a b; rw [b]; exact a.geo
      have n1 := IGBlueprint.Lib.N79_1Rul.Law.null_factor (T := {e | ¬ S48.StepGeometry (S e)}) code_meas.aemeasurable (NullMeasurableSet.of_null (ae_iff.1 g2))
      show codeLaw {e | ¬ S48.StepGeometry (S e)} = 0
      exact (IGBlueprint.Lib.N11_4Shl.map_set code_meas.aemeasurable (NullMeasurableSet.of_null (ae_iff.1 g2))).trans (ae_iff.1 g2)
    filter_upwards [step_tree F h hf, Measure.quasiMeasurePreserving_fst.ae g1] with p a b
    rw [a]; exact b

omit hf in
/-- Disk and target of the code of a sample. -/
theorem ask_code : ∀ᵐ w ∂law, ∀ V, S48.ask (treeOf S f) (code w, V) = (((w.1.1, nst w.1.2.2) : LoopDisk), w.1.2.1) := by
  filter_upwards [F.good, h.same] with w g e V
  show ((S (code w)).disk, ((S (code w)).path.2.val 0).1) = _
  rw [e]
  exact Prod.ext rfl (congrArg Prod.fst g.start)

theorem tree_free : TargetFree (treeOf S f) := by
  have m := P652.measurable_ask (tree_isDisk F h hf)
  have mc : MeasurePreserving (fun x : Smp × Nz => ((code x.1, x.2) : Om)) (law.prod nzLaw) (codeLaw.prod nzLaw) :=
    (MeasurePreserving.mk code_meas rfl).prod (MeasurePreserving.id nzLaw)
  show (codeLaw.prod nzLaw).map _ = _
  rw [← mc.map_eq, Measure.map_map m mc.measurable, ← ask_law]
  have e := (measurePreserving_fst (μ := law) (ν := nzLaw)).map_eq
  conv_rhs => rw [← e]
  have m2 : Measurable fun w : Smp => (((w.1.1, nst w.1.2.2) : LoopDisk), w.1.2.1) :=
    (measurable_fst.fst.prodMk (nst_spec.1.comp measurable_fst.snd.snd)).prodMk measurable_fst.snd.fst
  rw [Measure.map_map m2 measurable_fst]
  exact Measure.map_congr ((Measure.quasiMeasurePreserving_fst.ae (ask_code (f := f) F h)).mono fun x hx => hx x.2)

end CriticalFK.P1941
#print axioms CriticalFK.P1941.tree_isDisk
#print axioms CriticalFK.P1941.tree_free
