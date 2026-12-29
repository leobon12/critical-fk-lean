import CriticalFK.P783Exchange
import CriticalFK.P623Plan
import CriticalFK.P589Charts
import CriticalFK.P170Count

/-! P783: integrals against the based count and against its refreshment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P783
open ST3 (LoopCollection Loop loopInterior mapCollection)
open S08

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance : PolishSpace Loop := ST3.loop_polish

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
  have hK : dist K L < δ := (le_max_right _ _).trans_lt (hg.trans_le (min_le_left _ _))
  calc
    dist (K.map g.homeo) (L.map f.homeo) ≤
        dist (K.map g.homeo) (K.map f.homeo) + dist (K.map f.homeo) (L.map f.homeo) :=
      dist_triangle _ _ _
    _ ≤ dist g.val f.val + dist (K.map f.homeo) (L.map f.homeo) :=
      add_le_add (loop_change_le g f K) le_rfl
    _ < ε := by linarith [hd hK]

theorem measurable_code :
    Measurable (fun p : Marks => P589.homeoCode (ST2.normalizingMap p).symm) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  exact fun z => measurable_oldAt z

theorem measurable_moveCollection : Measurable (fun x : LoopCollection × Marks =>
    mapCollection (ST2.normalizingMap x.2).symm x.1) := by
  have h := P589.mapCollection_joint_continuous.measurable.comp
    ((measurable_code.comp measurable_snd).prodMk
      (measurable_fst : Measurable (Prod.fst : LoopCollection × Marks → _)))
  simpa only [Function.comp_def, P589.homeoCode_homeo] using h

theorem measurable_moveLoop : Measurable (fun x : Loop × Marks =>
    x.1.map (ST2.normalizingMap x.2).symm) := by
  have h := loop_joint_continuous.measurable.comp
    ((measurable_code.comp measurable_snd).prodMk
      (measurable_fst : Measurable (Prod.fst : Loop × Marks → _)))
  simpa only [Function.comp_def, P589.homeoCode_homeo] using h

theorem measurable_movedPalm :
    Measurable (fun x : DecoratedPalmPoint × Marks => P623.movedPalm x.1 x.2) := by
  have hs : Measurable (fun x : (Loop × Bool) × Marks =>
      decide (ST2.normalizingMap x.2 OnePoint.infty ∈ sideDomain x.1.1 x.1.2)) := by
    have hm : Measurable (fun x : (Loop × Bool) × Marks =>
        (x.1, ST2.normalizingMap x.2 OnePoint.infty)) :=
      measurable_fst.prodMk (P48.measurable_normalizingMap.comp
        (measurable_snd.prodMk measurable_const))
    apply measurable_to_bool
    convert hm P170.measurableSet_side using 1
    ext x
    simp
  exact (P46.measurable_resampledState.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_moveCollection.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk
      ((measurable_moveLoop.comp (measurable_fst.snd.snd.fst.prodMk measurable_snd)).prodMk
        (hs.comp (measurable_fst.snd.snd.prodMk measurable_snd))))

def palmMarks : Kernel DecoratedPalmPoint Marks :=
  marksK.comap (Prod.fst : DecoratedPalmPoint → ST2.State) measurable_fst

instance palmMarks_markov : IsMarkovKernel palmMarks := by unfold palmMarks; infer_instance

theorem measurable_palmRefresh : Measurable P623.palmRefresh := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have he (x : DecoratedPalmPoint) : P623.palmRefresh x A =
      palmMarks x {p | P623.movedPalm x p ∈ A} :=
    Measure.map_apply (measurable_movedPalm.comp measurable_prodMk_left) hA
  simp only [he]
  exact Kernel.measurable_kernel_prodMk_left
    (κ := palmMarks) (measurable_movedPalm hA)

theorem measurableSet_zero : MeasurableSet {L : Loop | surroundsZero L} :=
  (measurable_id.prodMk measurable_const) P170.measurableSet_inner

/-- The kernel of loops around zero. -/
def basedKernel : Kernel (ST2.State × LoopCollection) DecoratedPalmPoint :=
  ((Kernel.deterministic (id : ST2.State × LoopCollection → _) measurable_id) ×ₖ
    ((P170.countingKernel.restrict measurableSet_zero).comap Prod.snd measurable_snd)).map
      (fun x => (x.1.1, x.1.2, x.2, false))

theorem based_measurable : Measurable (fun x : ST2.State × LoopCollection =>
    ((loopCounting x.2).restrict {L | surroundsZero L}).map
      (fun L => ((x.1, x.2, L, false) : DecoratedPalmPoint))) := by
  have hm : Measurable (fun x : (ST2.State × LoopCollection) × Loop =>
      ((x.1.1, x.1.2, x.2, false) : DecoratedPalmPoint)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const))
  have h := basedKernel.measurable
  convert h using 1
  funext x
  rw [basedKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Kernel.restrict_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

theorem based_lintegral {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P623.basedPalm = ∫⁻ s, ∫⁻ Γ, ∫⁻ L,
      (if OnePoint.some (0 : ℂ) ∈ loopInterior L then f (s, Γ, L, false) else 0)
        ∂loopCounting Γ ∂(ST3.cle4Law : Measure LoopCollection) ∂(ST2.Pcrit : Measure ST2.State) := by
  unfold P623.basedPalm
  rw [Measure.lintegral_bind based_measurable.aemeasurable hf.aemeasurable, lintegral_prod]
  · refine lintegral_congr fun s => lintegral_congr fun Γ => ?_
    have hm : Measurable (fun L : Loop => ((s, Γ, L, false) : DecoratedPalmPoint)) := by fun_prop
    rw [lintegral_map hf hm, ← lintegral_indicator measurableSet_zero]
    rfl
  · exact ((Measure.measurable_lintegral hf).comp based_measurable).aemeasurable

theorem refresh_lintegral {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P623.basedPalm.bind P623.palmRefresh = ∫⁻ s, ∫⁻ Γ, ∫⁻ L, ∫⁻ p,
      (if OnePoint.some (0 : ℂ) ∈ loopInterior L then f (P623.movedPalm (s, Γ, L, false) p) else 0)
        ∂marksK s ∂loopCounting Γ ∂(ST3.cle4Law : Measure LoopCollection)
          ∂(ST2.Pcrit : Measure ST2.State) := by
  have h1 : Measurable (fun x : DecoratedPalmPoint => ∫⁻ y, f y ∂P623.palmRefresh x) :=
    (Measure.measurable_lintegral hf).comp measurable_palmRefresh
  rw [Measure.lintegral_bind measurable_palmRefresh.aemeasurable hf.aemeasurable,
    based_lintegral h1]
  refine lintegral_congr fun s => lintegral_congr fun Γ => lintegral_congr fun L => ?_
  by_cases h : OnePoint.some (0 : ℂ) ∈ loopInterior L
  · simp only [h, ite_true]
    exact lintegral_map hf (measurable_movedPalm.comp measurable_prodMk_left)
  · simp only [h, ite_false, lintegral_zero]

#print axioms refresh_lintegral
end CriticalFK.P783
