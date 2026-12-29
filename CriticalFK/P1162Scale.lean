import CriticalFK.P1162Finite
import CriticalFK.P558PlanDefs
import CriticalFK.I01StatementsBlockExtraction

/-! P1162: S_b is read from the axes also for the maps with n edges, when a hole is left. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1162
open I01 P594 P558
attribute [local instance] pathMetric

theorem stepPath_const (t : ℝ≥0) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ≥0) :
    (GMCTilings.stepPath t fun _ => v) s = v := by
  unfold GMCTilings.stepPath
  split_ifs <;> rfl

/-- The sweep paths of the parameter are exactly those of the axes, at every finite size. -/
theorem path_exact (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (k : ℕ) :
    (blockParameter (actualBlockAtom c b x P m) P).2 k =
      (scaleParameter c b (finiteScales c x P m)).2 k := by
  change blockSweepPath _ P k = match (compiledLayout c b).sweeps[k]? with
    | some i => stepWordPath P ((actualSweep x P c.key.requests m i).map Prod.fst)
    | none => stepWordPath 0 []
  by_cases h : k < (compiledLayout c b).sweeps.length
  · rw [List.getElem?_eq_getElem h]
    have e : (List.ofFn fun i : Fin (actualSweep x P c.key.requests m
        (compiledLayout c b).sweeps[k]).length =>
          ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[k])[i]).1) =
        (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[k]).map Prod.fst := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    unfold blockSweepPath stepWordPath
    simp only [dite_eq_left h]
    rw [← e]
    rfl
  · rw [List.getElem?_eq_none (not_lt.1 h)]
    refine GMCTilings.CadlagPath.ext (funext fun t => ?_)
    unfold blockSweepPath stepWordPath
    simp only [dite_eq_right h, List.take_nil, List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
    exact (stepPath_const _ _ t).trans (stepPath_const _ _ t).symm

/-- The scalar number k of the raw parameter, written into the free reading of a block. -/
def encodeReading (c : FiniteChartCode) (P : ℝ) (k : ℕ) (b : Fin c.blocks) : LocalReading c b :=
  fun z i => if i = 0 then ENNReal.ofReal ((blockParameter z.1 P).1 k) else
    ENNReal.ofReal (-(blockParameter z.1 P).1 k)

theorem measurable_encode (hread : BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ) (k : ℕ)
    (b : Fin c.blocks) : Measurable (encodeReading c P k b) := by
  have h : Measurable fun z : BlockAtom c b × BlockSeeds => (blockParameter z.1 P).1 k :=
    (measurable_pi_apply k).comp
      ((hread.1 c b P (fun _ _ => 0) measurable_const).fst.fst)
  refine measurable_pi_iff.2 fun i => ?_
  unfold encodeReading
  split_ifs
  · exact h.ennreal_ofReal
  · exact h.neg.ennreal_ofReal

/-- The scalar error as a function of what the blocks read. -/
def errorOf (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (v : LocalPart c) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (dist (((v.2 b).1 0).2.2.2.toReal - ((v.2 b).1 1).2.2.2.toReal)
    ((scaleParameter c b v.1.1).1 k)))

theorem measurable_errorOf (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) :
    Measurable (errorOf c b k) := by
  have h := measurable_scaleParameter c b
  unfold errorOf
  fun_prop

theorem errorOf_raw (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (P : ℝ)
    (r : LocalReading c b) (w : PalmSample × MosaicMarks) :
    errorOf c b k (rawLocal c P (encodeReading c P k) w) = ENNReal.ofReal
      (min 1 (dist ((actualBlockPair c b w.1 P w.2 r).1.1 k)
        ((scaleParameter c b (finiteChartCut c w.1 P w.2).1).1 k))) := by
  have h : ∀ v : ℝ, (ENNReal.ofReal v).toReal - (ENNReal.ofReal (-v)).toReal = v := fun v => by
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hv, max_eq_left (by linarith), zero_sub, neg_neg]
  exact congrArg (fun t => ENNReal.ofReal (min 1 (dist t
    ((scaleParameter c b (finiteChartCut c w.1 P w.2).1).1 k))))
      (h ((blockParameter (actualBlockAtom c b w.1 P w.2) P).1 k))

section One
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {F : LocalReaders}
  {L : BlockLimits Ω} {c : FiniteChartCode}

theorem raw_eq (hb : HoleBorel) (fx : Facts x F L) (hP : ∀ j, 1 < x.primary.scale j)
    (b : Fin c.blocks) (k bound j : ℕ) :
    ∫⁻ w in rawChart c bound (x.primary.scale j),
        errorOf c b k (rawLocal c (x.primary.scale j) (encodeReading c (x.primary.scale j) k) w)
          ∂(x.primary.law.map (x.primary.finite j)).prod mosaicMarkLaw =
      ENNReal.ofReal (∫ v, scalarError c b k v ∂finiteChartJoint x.primary F c bound j) := by
  have := fx.prob
  have hpl : Measurable (place x.primary j) := (fx.finite j).prodMap measurable_id
  have hB := hb c bound (x.primary.scale j) (F j c) (hP j) (fx.borel j c) []
  have hS : Measurable (finiteJointAt x.primary F c j) := hB.2.2.2.2.comp hpl
  have hm : (x.primary.law.map (x.primary.finite j)).prod mosaicMarkLaw =
      (x.primary.law.prod mosaicMarkLaw).map (place x.primary j) := by
    have := Measure.map_prod_map x.primary.law mosaicMarkLaw (fx.finite j) measurable_id
    rwa [Measure.map_id] at this
  have := (fx.blocks.2.2 c bound).2.2.1 j
  have me := measurable_scalarError c b k
  have hi : Integrable (fun z => scalarError c b k (finiteJointAt x.primary F c j z))
      (finiteChartMeasure x.primary c bound j) :=
    (integrable_const ‖scalarError c b k‖).mono' (me.comp hS).aestronglyMeasurable
      (.of_forall fun z => (scalarError c b k).norm_coe_le_norm _)
  have e1 : ∫ v, scalarError c b k v ∂finiteChartJoint x.primary F c bound j =
      ∫ z, scalarError c b k (finiteJointAt x.primary F c j z)
        ∂finiteChartMeasure x.primary c bound j :=
    integral_map hS.aemeasurable me.aestronglyMeasurable
  have e2 := ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun z => clippedDistance_nonneg _ _ _ _ _)
  rw [e1, e2, hm]
  simp only [fun w => errorOf_raw c b k (x.primary.scale j) (F j c b) w]
  have mg : Measurable fun w : PalmSample × MosaicMarks => ENNReal.ofReal
      (min 1 (dist ((actualBlockPair c b w.1 (x.primary.scale j) w.2 (F j c b)).1.1 k)
        ((scaleParameter c b (finiteChartCut c w.1 (x.primary.scale j) w.2).1).1 k))) :=
    (me.comp hB.2.2.2.2).ennreal_ofReal
  exact setLIntegral_map hB.1 mg hpl

end One

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {n : ℕ → ℕ} {c : FiniteChartCode}

theorem scale_unit (hread : BlockReadoutBorel) (hb : HoleBorel) (hf : FreshHole)
    (hl : HoleLimits) (he : HoleExists) (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hp : I01.ScaleParameterActual)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hs : x.primary.scale = y.primary.scale) (hc : c.Separable) (hno : NoOverlap c)
    (hres : HasReservoir c) (b : Fin c.blocks) :
    ∀ᵐ z ∂allChartMeasure y.primary c,
      (N.actual c b z).1 = scaleParameter c b (N.cut c z).1 := by
  have fx := facts_of hx
  have fy := facts_of hy
  have := fx.prob
  have := fy.prob
  have hP : ∀ j, 1 < y.primary.scale j := fun j => by
    rw [hy.1.1.2.1]; exact one_lt_two.trans_le (le_max_left _ _)
  have hPx : ∀ j, 1 < x.primary.scale j := hs ▸ hP
  refine (ae_allCharts _ c _).2 fun bound => ?_
  have wx := (fx.blocks.2.2 c bound).2.2.2.1
  have wy := (fy.blocks.2.2 c bound).2.2.2.1
  have hpl : ∀ j, Measurable (place y.primary j) := fun j => (fy.finite j).prodMap measurable_id
  have hSy : ∀ j, Measurable (finiteJointAt y.primary F c j) := fun j =>
    (hb c bound (y.primary.scale j) (F j c) (hP j) (fy.borel j c) []).2.2.2.2.comp (hpl j)
  have tree : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {u : RawSurfaceData Ω₀} {M : BlockLimits Ω₀},
      Facts u F M → AEMeasurable (limitJointAt u.primary M c) (limitChartMeasure u.primary c bound) :=
    fun fu => (measurable_fst.fst.comp_aemeasurable fu.reading.restrict).prodMk
      ((measurable_pi_iff.2 fun b => fu.blocks.1 c b).prodMk (fu.blocks.2.1 c)).aemeasurable
  -- scalars
  have hscalar : ∀ k, ∀ᵐ v ∂limitChartJoint y.primary N c bound, scalarError c b k v = 0 := by
    intro k
    have e0 : ∫ v, scalarError c b k v ∂limitChartJoint x.primary L c bound = 0 := by
      refine (integral_map (tree fx) (measurable_scalarError c b k).aestronglyMeasurable).trans ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(ae_allCharts _ c _).1 (hp Ω x.primary F L (extraction_of hx) c hc).2 bound]
        with z hz
      exact (clippedDistance_eq_zero _ _ _ _ _).2 (congrFun (congrArg Prod.fst (hz b)) k)
    have t0 := wx.2.2 (scalarError c b k)
    rw [e0] at t0
    have t1 := ENNReal.tendsto_ofReal t0
    rw [ENNReal.ofReal_zero] at t1
    have t2 := contiguous hb hf hl he hz hR hx hy hs hc hno hres bound
      (fun j => encodeReading c (y.primary.scale j) k)
      (fun j b => measurable_encode hread c _ k b) (errorOf c b k) (measurable_errorOf c b k)
      (fun v => ENNReal.ofReal_le_one.2 (min_le_left _ _)) (by
        refine t1.congr fun j => ?_
        rw [← raw_eq hb fx hPx b k bound j, (hx.1.1.1.1.2.1 j).2.2, hs])
    have t3 : Tendsto (fun j => ENNReal.ofReal
        (∫ v, scalarError c b k v ∂finiteChartJoint y.primary F c bound j)) atTop (𝓝 0) := by
      refine t2.congr fun j => ?_
      rw [← raw_eq hb fy hP b k bound j, (hy.1.1.2.2.1 j).2]
    refine ae_zero_of_weakLimit wy _ (measurable_scalarError c b k)
      (fun v => clippedDistance_nonneg _ _ _ _ _) ?_
    have t4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t3
    refine t4.congr fun j => ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun v => clippedDistance_nonneg _ _ _ _ _)
  -- paths
  have hpath : ∀ k, ∀ᵐ v ∂limitChartJoint y.primary N c bound, pathError c b k v = 0 := by
    intro k
    refine ae_zero_of_weakLimit wy _ (measurable_pathError c b k)
      (fun v => clippedDistance_nonneg _ _ _ _ _) ?_
    refine tendsto_const_nhds.congr fun j => ?_
    symm
    refine (integral_map (hSy j).aemeasurable (measurable_pathError c b k).aestronglyMeasurable).trans ?_
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    exact (clippedDistance_eq_zero _ _ _ _ _).2 (path_exact c b _ _ _ k)
  have hall := ae_of_ae_map (tree fy)
    ((ae_all_iff.2 hscalar).and (ae_all_iff.2 hpath))
  filter_upwards [hall] with z hz
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have h := (clippedDistance_eq_zero _ _ _ _ _).1 (hz.1 k)
    exact h
  · have h := (clippedDistance_eq_zero _ _ _ _ _).1 (hz.2 k)
    exact h

end Two
end CriticalFK.P1162
