import CriticalFK.P623Plan
import CriticalFK.P622Move
import CriticalFK.P589Charts
import CriticalFK.P46ChartReads
import CriticalFK.P170Loops

/-! P782, part 1: the action of three fresh marks on a complete cut record is a Borel map,
and the kernel of the three marks is Markov. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P782
open ST3 S08

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish

abbrev Marks := Fin 3 → ST2.Sphere

/-! ## Loops -/

theorem loop_change_le (f g : P589.HomeoCode) (L : Loop) :
    dist (L.map f.homeo) (L.map g.homeo) ≤ dist f.val g.val := by
  have hh : f.homeo.trans (f.homeo.symm.trans g.homeo) = g.homeo := by
    ext z
    simp
  have he := P38.loop_map_trans f.homeo (f.homeo.symm.trans g.homeo) L
  rw [hh] at he
  rw [he]
  apply P38.loop_map_dist_le _ dist_nonneg
  intro z
  change dist z (g.homeo (f.homeo.symm z)) ≤ _
  simpa only [← P589.HomeoCode.homeo_apply, Homeomorph.apply_symm_apply] using
    (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) (f.homeo.symm z))

theorem loop_joint_continuous :
    Continuous (fun x : P589.HomeoCode × Loop => x.2.map x.1.homeo) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f, L⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hf : Continuous (fun L : Loop => L.map f.homeo) :=
    (P12.Curve.map_uniformContinuous f.homeo).continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨g, K⟩ hg
  have hg' : dist g.val f.val < ε / 2 :=
    (le_max_left _ _).trans_lt (hg.trans_le (min_le_right _ _))
  have hK : dist K L < δ :=
    (le_max_right _ _).trans_lt (hg.trans_le (min_le_left _ _))
  calc
    dist (K.map g.homeo) (L.map f.homeo) ≤
        dist (K.map g.homeo) (K.map f.homeo) + dist (K.map f.homeo) (L.map f.homeo) :=
      dist_triangle _ _ _
    _ ≤ dist g.val f.val + dist (K.map f.homeo) (L.map f.homeo) :=
      add_le_add (loop_change_le g f K) le_rfl
    _ < ε := by linarith [hd hK]

/-- The inverse normalizing map as a Borel function of the marks. -/
theorem measurable_inverseCode :
    Measurable (fun p : Marks => P589.homeoCode (ST2.normalizingMap p).symm) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk measurable_const)

theorem measurable_moveCollection :
    Measurable (fun x : LoopCollection × Marks =>
      mapCollection (ST2.normalizingMap x.2).symm x.1) := by
  have h := P589.mapCollection_joint_continuous.measurable.comp
    ((measurable_inverseCode.comp measurable_snd).prodMk
      (measurable_fst : Measurable (Prod.fst : LoopCollection × Marks → _)))
  simpa only [Function.comp_def, P589.homeoCode_homeo] using h

theorem measurable_moveLoop :
    Measurable (fun x : Loop × Marks => x.1.map (ST2.normalizingMap x.2).symm) := by
  have h := loop_joint_continuous.measurable.comp
    ((measurable_inverseCode.comp measurable_snd).prodMk
      (measurable_fst : Measurable (Prod.fst : Loop × Marks → _)))
  simpa only [Function.comp_def, P589.homeoCode_homeo] using h

theorem measurable_moveSide :
    Measurable (fun x : (Loop × Bool) × Marks =>
      decide (ST2.normalizingMap x.2 OnePoint.infty ∈ sideDomain x.1.1 x.1.2)) := by
  have hm : Measurable (fun x : (Loop × Bool) × Marks =>
      (x.1, ST2.normalizingMap x.2 OnePoint.infty)) :=
    measurable_fst.prodMk (P48.measurable_normalizingMap.comp
      (measurable_snd.prodMk measurable_const))
  apply measurable_to_bool
  convert hm P170.measurableSet_side using 1
  ext x
  simp

theorem measurable_moveClosure :
    Measurable (fun x : SphereClosureMap × Marks =>
      P622.moveClosure (ST2.normalizingMap x.2) x.1) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have he : Measurable (fun e : SphereClosureMap => e z) :=
    (continuous_eval_const z).measurable
  exact P49.measurable_normalizingMap_inverse.comp
    (measurable_snd.prodMk (he.comp measurable_fst))

/-! ## Records -/

theorem measurable_movedPalm :
    Measurable (fun x : DecoratedPalmPoint × Marks => P623.movedPalm x.1 x.2) := by
  refine (P46.measurable_resampledState.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_moveCollection.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk
      ((measurable_moveLoop.comp (measurable_fst.snd.snd.fst.prodMk measurable_snd)).prodMk
        (measurable_moveSide.comp (measurable_fst.snd.snd.prodMk measurable_snd))))

/-- A record seen from three new marks: the disks, the phase and their loops do not change. -/
def moveRecord (x : CutRecord × Marks) : CutRecord :=
  (P623.movedPalm x.1.1 x.2, x.1.2.1,
    fun s => P622.moveClosure (ST2.normalizingMap x.2) (x.1.2.2.1 s), x.1.2.2.2)

theorem measurable_moveRecord : Measurable moveRecord := by
  refine (measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (measurable_fst.snd.fst.prodMk (Measurable.prodMk ?_ measurable_fst.snd.snd.snd))
  refine Measurable.of_eval fun s => ?_
  have hs : Measurable (fun x : CutRecord × Marks => x.1.2.2.1 s) :=
    (measurable_pi_apply s).comp measurable_fst.snd.snd.fst
  exact measurable_moveClosure.comp (hs.prodMk measurable_snd)

/-! ## The kernel of the marks -/

theorem measurable_marks :
    Measurable (fun s : ST2.State => ST2.threeAreaMarks (s.2 : Measure ST2.Sphere)) := by
  have h := (Measure.measurable_map _ (measurable_snd (α := ST2.State) (β := Marks))).comp
    P49.threeMarkKernel_measurable
  convert h using 1
  funext s
  change _ = Measure.map Prod.snd (Measure.map (fun p => (s, p)) _)
  rw [Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id.symm

def marksKernel : Kernel ST2.State Marks := ⟨_, measurable_marks⟩

instance marksKernel_markov : IsMarkovKernel marksKernel :=
  ⟨fun s => P49.threeAreaMarks_probability (s.2 : Measure ST2.Sphere)⟩

def palmMarks : Kernel DecoratedPalmPoint Marks := marksKernel.comap Prod.fst measurable_fst

instance palmMarks_markov : IsMarkovKernel palmMarks := by unfold palmMarks; infer_instance

theorem palmRefresh_apply (x : DecoratedPalmPoint) {A : Set DecoratedPalmPoint}
    (hA : MeasurableSet A) :
    P623.palmRefresh x A = palmMarks x {p | P623.movedPalm x p ∈ A} :=
  Measure.map_apply (measurable_movedPalm.comp measurable_prodMk_left) hA

theorem measurable_palmRefresh : Measurable P623.palmRefresh := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [palmRefresh_apply _ hA]
  exact Kernel.measurable_kernel_prodMk_left (κ := palmMarks) (measurable_movedPalm hA)

end CriticalFK.P782
