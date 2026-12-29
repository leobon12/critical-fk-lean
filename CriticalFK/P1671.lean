import CriticalFK.P1641Plan
import CriticalFK.P262Homotopy
import CriticalFK.P192Intrinsic
import CriticalFK.P189Borel

/-! P1671: `P1641.Gap5`. For a fixed class of maps the placement is a Borel function of the stage with values in the
continuous maps from the glued surface to the sphere. Positivity is an open condition there, the mesh a closed one, the
placed area a continuous function; so all clauses are Borel conditions on the record. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1671
open I01 P557 P1641

abbrev Src (c : Cls) := ST1.FlagSphere c.map.1.val
abbrev Maps (c : Cls) := C(Src c, ST1.Sphere)

instance src_second (c : Cls) : SecondCountableTopology (Src c) := by
  obtain ⟨f,-⟩ := P266.exists_normed c.map.1
  exact ((P266.flagIso c.map.1.val).trans f).secondCountableTopology

/-- The placement as a point of the space of continuous maps. -/
def mapAt (c : Cls) (s : Stage) : Maps c := ⟨move c s,move_continuous c s⟩

theorem mapAt_measurable (c : Cls) : Measurable (mapAt c) :=
  ContinuousMap.measurable_iff_eval.2 fun q => move_measurable c q

theorem mapAt_cls (s : Stage) : mapAt (cls s.1) s = ⟨place s,(place s).continuous⟩ := ContinuousMap.ext (move_cls s)

theorem cls_measurable (c : Cls) : MeasurableSet {s : Stage | cls s.1 = c} :=
  measurable_fst (measurableSet_setOfPred.2 (P1157.two_callers [] [] fun k M _ _ => ((⟨k,M⟩ : Cls) = c)))

/-- Functions which are Borel for every class are Borel. -/
theorem glue_measurable {B : Type*} [MeasurableSpace B] {φ : Cls → Stage → B} (h : ∀ c, Measurable (φ c)) :
    Measurable fun s : Stage => φ (cls s.1) s := by
  intro V hV
  have e : (fun s : Stage => φ (cls s.1) s) ⁻¹' V = ⋃ c, {s | cls s.1 = c} ∩ φ c ⁻¹' V := by
    ext s
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨c,h1,h2⟩ => by subst h1; exact h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun c => (cls_measurable c).inter (h c hV)

/-! Positive placements. -/

def Positive (c : Cls) (g : Maps c) : Prop := ∃ f : Src c ≃ₜ ST3.Sphere,
  ST1.IsConformalUniformization c.map.1.val f ∧ ContinuousMap.Homotopic ⟨f,f.continuous⟩ g

theorem positive_open (c : Cls) : IsOpen {g | Positive c g} := by
  obtain ⟨δ,hδ,h⟩ := P262.homotopic_of_near
  refine Metric.isOpen_iff.2 fun g ⟨f,h1,h2⟩ => ⟨δ,hδ,fun g' hg => ⟨f,h1,h2.trans (h _ g g' fun u => ?_)⟩⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist u).trans_lt hg

/-- The marked map of a stage. -/
def sampleOf (s : Stage) : S09.FiniteSample := ⟨ST4.size s.1.1,s.1.2.1.1⟩

theorem positive_iff (s : Stage) : S09.PositivePlacement (sampleOf s) (place s) ↔ Positive (cls s.1) (mapAt (cls s.1) s) := by
  rw [mapAt_cls]; rfl

theorem positive_measurable : Measurable fun s : Stage => S09.PositivePlacement (sampleOf s) (place s) := by
  simp only [positive_iff]
  exact glue_measurable (φ := fun c s => Positive c (mapAt c s)) fun c =>
    measurableSet_setOfPred.1 (mapAt_measurable c (positive_open c).measurableSet)

/-! Mesh. -/

def Fine (ε : ℝ) (c : Cls) (g : Maps c) : Prop := ∀ t : ST1.Flag (ST4.size c.1), ∀ p q : ST1.Triangle,
  dist (g (ST1.flagInclusion _ t p)) (g (ST1.flagInclusion _ t q)) ≤ ε

theorem fine_closed (ε : ℝ) (c : Cls) : IsClosed {g | Fine ε c g} := by
  simp only [Fine, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_le ((continuous_eval_const _).dist (continuous_eval_const _)) continuous_const

theorem fine_measurable (ε : ℝ) : Measurable fun s : Stage => Fine ε (cls s.1) (mapAt (cls s.1) s) :=
  glue_measurable (φ := fun c s => Fine ε c (mapAt c s)) fun c =>
    measurableSet_setOfPred.1 (mapAt_measurable c (fine_closed ε c).measurableSet)

theorem mesh_iff (s : ℕ → Stage) : S09.placedFlagMesh (fun j => sampleOf (s j)) (fun j => place (s j)) ↔
    ∀ n : ℕ, ∀ᶠ j in atTop, Fine (1 / ((n : ℝ) + 1)) (cls (s j).1) (mapAt (cls (s j).1) (s j)) := by
  simp only [mapAt_cls]
  constructor
  · intro h n
    filter_upwards [h _ (Nat.one_div_pos_of_nat (n := n))] with j hj t p q using (hj t p q).le
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [h n] with j hj t p q using (hj t p q).trans_lt hn

/-! Areas. -/

def areaOf (c : Cls) (g : Maps c) : ST2.SphereProbability :=
  ⟨(ST1.area c.map.1.val).map g,(Measure.isProbabilityMeasure_map_iff g.continuous.measurable.aemeasurable).2 inferInstance⟩

theorem areaOf_continuous (c : Cls) : Continuous (areaOf c) := by
  refine continuous_iff_continuousAt.2 fun g => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have e (k : Maps c) : ∫ z, f z ∂(areaOf c k : Measure ST1.Sphere) = ∫ q, f (k q) ∂ST1.area c.map.1.val :=
    integral_map k.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp only [e]
  have h : Continuous fun k : Maps c => ∫ q, f (k q) ∂ST1.area c.map.1.val :=
    continuous_of_dominated (bound := fun _ => ‖f‖) (fun k => (f.continuous.comp k.continuous).aestronglyMeasurable)
      (fun k => .of_forall fun q => f.norm_coe_le_norm _) (integrable_const _)
      (.of_forall fun q => f.continuous.comp (continuous_eval_const q))
  exact h.tendsto g

def areaAt (s : Stage) : ST2.SphereProbability := areaOf (cls s.1) (mapAt (cls s.1) s)

theorem areaAt_measurable : Measurable areaAt :=
  glue_measurable (φ := fun c s => areaOf c (mapAt c s)) fun c =>
    (areaOf_continuous c).measurable.comp (mapAt_measurable c)

theorem areaAt_eq (s : Stage) : (areaAt s : Measure ST1.Sphere) = S09.placedArea (sampleOf s) (place s) := by
  change (ST1.area _).map (mapAt (cls s.1) s) = _
  rw [mapAt_cls]; rfl

theorem weak_iff (s : ℕ → Stage) (μ : ST2.SphereProbability) :
    S09.FiniteWeakly (fun j => S09.placedArea (sampleOf (s j)) (place (s j))) (μ : Measure ST1.Sphere) ↔
      Tendsto (fun j => areaAt (s j)) atTop (𝓝 μ) := by
  simp only [← areaAt_eq]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h f => h.2.2 f f.continuous f.isBounded_range,fun h => ⟨fun _ => inferInstance,inferInstance,fun f hf hb => ?_⟩⟩
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun z => hC _ (mem_range_self z))

theorem tendsto_measurable {V : Type*} [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] {f : ℕ → Rec → V} {g : Rec → V} (hf : ∀ j, Measurable (f j)) (hg : Measurable g) :
    Measurable fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e)) := by
  let _ : MetricSpace V := TopologicalSpace.metrizableSpaceMetric _
  simp only [tendsto_iff_dist_tendsto_zero (α := V)]
  exact measurableSet_setOfPred.1 (measurableSet_tendsto (𝓝 (0 : ℝ)) fun j => (hf j).dist hg)

/-! Marks. -/

theorem mark_measurable (i : Fin 3) : Measurable fun s : Stage => place s (s.1.2.1.1.2.val i) := by
  have h : Measurable fun s : Stage => mapAt (cls s.1) s ((marksAt (cls s.1) s.1).val i) :=
    glue_measurable (φ := fun c s => mapAt c s ((marksAt c s.1).val i)) fun c =>
      (continuous_eval : Continuous fun q : Maps c × Src c => q.1 q.2).measurable.comp ((mapAt_measurable c).prodMk
        ((measurable_pi_apply i).comp (measurable_subtype_coe.comp ((marksAt_measurable c).comp measurable_fst))))
  convert h using 2 with s
  rw [mapAt_cls, marksAt_cls]; rfl

theorem size_measurable : Measurable fun z : PalmSample => z.1 :=
  P191.measurable_sigma_out _ fun _ => measurable_const

/-! The lemma. -/

/-- The clauses of `P1641.Gap5`, for a record. -/
def Good (P : ℕ → ℝ) (e : Rec) : Prop :=
  (∀ j, S09.PositivePlacement (sampleOf (e.1 j)) (place (e.1 j))) ∧
  S09.placedFlagMesh (fun j => sampleOf (e.1 j)) (fun j => place (e.1 j)) ∧
  S09.FiniteWeakly (fun j => S09.placedArea (sampleOf (e.1 j)) (place (e.1 j))) (e.2.1.2.1.1.1.1.1.2 : Measure ST1.Sphere) ∧
  (∀ i : Fin 3, Tendsto (fun j => place (e.1 j) ((e.1 j).1.2.1.1.2.val i)) atTop (𝓝 (e.2.1.2.1.1.1.2 i))) ∧
  Tendsto (fun j => pairAreaUnit (P j) * (2 * ((e.1 j).1.1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * e.2.1.2.1.2)))

theorem good_measurable (P : ℕ → ℝ) : Measurable (Good P) := by
  have hs : Measurable fun e : Rec => e.2.1.2.1.1 := measurable_snd.fst.snd.fst.fst
  refine (Measurable.forall fun j => positive_measurable.comp (stage_measurable j)).and (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ ?_)))
  · simp only [mesh_iff]
    exact Measurable.forall fun n => eventually_measurable fun j => (fine_measurable _).comp (stage_measurable j)
  · simp only [weak_iff]
    exact tendsto_measurable (fun j => areaAt_measurable.comp (stage_measurable j))
      ((continuous_snd : Continuous fun q : ST2.State => q.2).measurable.comp hs.fst.fst.fst)
  · exact Measurable.forall fun i => tendsto_measurable (fun j => (mark_measurable i).comp (stage_measurable j))
      ((measurable_pi_apply i).comp hs.fst.snd)
  · refine real_tendsto_measurable (fun j => ?_) ?_
    · exact (measurable_of_countable fun k : ℕ => pairAreaUnit (P j) * (2 * (k + 1) : ℝ)).comp
        (size_measurable.comp (finite_measurable j))
    · exact Real.measurable_exp.comp (measurable_const.mul measurable_snd.fst.snd.fst.snd)

theorem good_record {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω) :
    Good x.primary.scale (record x ω) := by
  obtain ⟨h1,h2,h3,-,h5,-,-,h8⟩ := h
  have hp (j : ℕ) : place ((record x ω).1 j) = x.primary.placement ω j := place_stageOf x j ω
  have hq : (fun j => place ((record x ω).1 j)) = x.primary.placement ω := funext hp
  refine ⟨fun j => ?_,?_,?_,fun i => ?_,h8⟩
  · rw [hp]; exact h1 j
  · rw [hq]; exact h2
  · simp only [hp]; exact h3
  · simp only [hp]; exact h5 i

theorem Gap5_of : CriticalFK.P1641.Gap5 := fun _ _ x hx =>
  ae_rebuilt' (P := Good x.primary.scale) hx (good_measurable _) (hx.1.2.2.2.2.2.mono fun _ h => good_record h)

#print axioms Gap5_of
end CriticalFK.P1671
