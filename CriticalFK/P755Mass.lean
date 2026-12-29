import CriticalFK.P471Plan

/-! No mass comes from the paths which outlive the limit path: such a path is
near the corner first and large afterwards, which `CornerTailControl` excludes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P755
open S07 F04

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The limit path is dead at `T`, the approximating one is alive and not small. -/
def outlive (X Y : Ω → CornerPath) (T : ℝ≥0) (δ : ℝ) : Set Ω :=
  {w | ¬ (T : ℝ≥0∞) < (X w).1 ∧ (T : ℝ≥0∞) < (Y w).1 ∧
    δ < ((Y w).2.val T).1 + ((Y w).2.val T).2}

/-- The path is near an axis at a time of a countable dense set before `T`. -/
def visits (Y : Ω → CornerPath) (T : ℝ≥0) (η : ℝ) : Set Ω :=
  {w | ∃ i, TopologicalSpace.denseSeq ℝ≥0 i ≤ T ∧
    min ((Y w).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).1
      ((Y w).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).2 ≤ η}

variable {μ : Measure Ω} {X Y : Ω → CornerPath} {T : ℝ≥0} {δ : ℝ}

theorem measurable_value (t : ℝ≥0) : Measurable fun v : CornerPath => v.2.val t :=
  (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)

theorem outlive_nullMeasurable (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    NullMeasurableSet (outlive X Y T δ) μ := by
  have hv := (measurable_value T).comp_aemeasurable hY
  exact (nullMeasurableSet_lt aemeasurable_const hX.fst).compl.inter
    ((nullMeasurableSet_lt aemeasurable_const hY.fst).inter
      (nullMeasurableSet_lt aemeasurable_const (hv.fst.add hv.snd)))

theorem visits_nullMeasurable (hY : AEMeasurable Y μ) (η : ℝ) :
    NullMeasurableSet (visits Y T η) μ := by
  have he : visits Y T η = ⋃ i, {w | TopologicalSpace.denseSeq ℝ≥0 i ≤ T ∧
      min ((Y w).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).1
        ((Y w).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).2 ≤ η} := by
    ext w; simp [visits]
  rw [he]
  refine NullMeasurableSet.iUnion fun i => ?_
  have hv := (measurable_value (TopologicalSpace.denseSeq ℝ≥0 i)).comp_aemeasurable hY
  exact (MeasurableSet.const _).nullMeasurableSet.inter
    (nullMeasurableSet_le (hv.fst.min hv.snd) aemeasurable_const)

/-- What the corner transform asks of single paths. -/
def Lively (v : CornerPath) : Prop :=
  0 < v.1 ∧ v.1 < ⊤ ∧ (∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → v.2.val t ∈ positiveQuadrant) ∧
    ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0

/-- It passes to the image law: its failure is a projection, null measurable. -/
theorem ae_map_lively [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (h : ∀ᵐ w ∂μ, CornerRegular (X w)) : ∀ᵐ v ∂μ.map X, Lively v := by
  let E : Set (CornerPath × ℝ≥0) := {p | ¬ (0 < p.1.1 ∧ p.1.1 < ⊤) ∨
    ((p.2 : ℝ≥0∞) < p.1.1 ∧ p.1.2.val p.2 ∉ positiveQuadrant) ∨
    (p.1.1 ≤ (p.2 : ℝ≥0∞) ∧ p.1.2.val p.2 ≠ 0)}
  have hv : Measurable fun p : CornerPath × ℝ≥0 => p.1.2.val p.2 :=
    measurable_cadlag_evaluation.comp (measurable_fst.snd.prodMk measurable_snd)
  have ht : Measurable fun p : CornerPath × ℝ≥0 => (p.2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd
  have hl : Measurable fun p : CornerPath × ℝ≥0 => p.1.1 := measurable_fst.fst
  have hE : MeasurableSet E :=
    ((measurableSet_lt measurable_const hl).inter
      (measurableSet_lt hl measurable_const)).compl.union
    (((measurableSet_lt ht hl).inter (hv measurableSet_positiveQuadrant).compl).union
      ((measurableSet_le hl ht).inter (measurableSet_eq_fun hv measurable_const).compl))
  have hn := MoT.Pf.S18_N7m.nullMeasurableSet_proj (μ.map X) hE
  have h0 : μ.map X {v | ∃ t, (v, t) ∈ E} = 0 := by
    rw [Measure.map_apply₀ hX hn]
    refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun w hw => ?_)
    rintro ⟨t, h | h | h⟩
    · exact h ⟨hw.1, hw.2.1⟩
    · exact h.2 (hw.2.2.2.1 t h.1)
    · exact h.2 (hw.2.2.2.2.2.1 t h.1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with v hv
  have hv : ∀ t, (v, t) ∉ E := fun t ht => hv ⟨t, ht⟩
  have h1 : 0 < v.1 ∧ v.1 < ⊤ := by
    by_contra hc
    exact hv 0 (Or.inl hc)
  refine ⟨h1.1, h1.2, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hc
    exact hv t (Or.inr (Or.inl ⟨ht, hc⟩))
  · by_contra hc
    exact hv t (Or.inr (Or.inr ⟨ht, hc⟩))

theorem outlive_visits_le (hY : AEMeasurable Y μ) (hδ : 0 < δ) (η : ℝ) :
    μ (outlive X Y T δ ∩ visits Y T η) ≤ μ.map Y (P471.cornerTailBad (δ / 3) η) := by
  refine (measure_mono ?_).trans (Measure.le_map_apply hY _)
  rintro w ⟨⟨-, -, hd⟩, i, hi, hm⟩
  refine ⟨_, hm, Or.inr ⟨T, hi, Or.inl ?_⟩⟩
  by_contra hn
  have h := not_lt.1 hn
  have h1 := (le_abs_self _).trans ((norm_fst_le ((Y w).2.val T)).trans h)
  have h2 := (le_abs_self _).trans ((norm_snd_le ((Y w).2.val T)).trans h)
  linarith

theorem eventually_visits {v : CornerPath} (hv : CornerRegular v)
    {q : ℕ → ℝ} {vn : ℕ → CornerPath}
    (hlocal : ∀ S : ℝ≥0, (S : ℝ≥0∞) < v.1 → ∀ᶠ n in atTop, ∀ t ≤ S,
      (vn n).2.val t = ((v.2.val t).1 + q n, (v.2.val t).2 - q n))
    (hT : ¬ (T : ℝ≥0∞) < v.1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ i, TopologicalSpace.denseSeq ℝ≥0 i ≤ T ∧
      min ((vn n).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).1
        ((vn n).2.val (TopologicalSpace.denseSeq ℝ≥0 i)).2 ≤ η := by
  have hcoe : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hv.2.1.ne
  have hpos : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hv.1.ne' hv.2.1.ne
  have hτT : v.1.toNNReal ≤ T := ENNReal.coe_le_coe.1 (hcoe.le.trans (not_lt.1 hT))
  have hsmall : {t : ℝ≥0 | (v.2.val t).1 + (v.2.val t).2 < η} ∈ 𝓝[<] v.1.toNNReal :=
    hv.2.2.1.eventually (gt_mem_nhds hη)
  obtain ⟨a, ha, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hpos).1 hsmall
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 ha)
  have hlt : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < v.1 :=
    hcoe ▸ ENNReal.coe_lt_coe.2 hi.2
  filter_upwards [hlocal _ hlt] with n hn
  refine ⟨i, hi.2.le.trans hτT, ?_⟩
  rw [hn _ le_rfl]
  have h : (v.2.val (TopologicalSpace.denseSeq ℝ≥0 i)).1 +
    (v.2.val (TopologicalSpace.denseSeq ℝ≥0 i)).2 < η := hs hi
  by_contra hc
  have := lt_min_iff.1 (not_le.1 hc)
  dsimp only at this
  linarith

/-- Along a subsequence the outliving paths have vanishing mass. -/
theorem exists_outlive_tendsto [IsFiniteMeasure μ] (htail : P471.CornerTailControl)
    {Xn : ℕ → Ω → CornerPath} (hX : AEMeasurable X μ) (hXn : ∀ n, AEMeasurable (Xn n) μ)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant) (hlim : Tendsto zn atTop (𝓝 z))
    (hlaw : ∀ n, μ.map (Xn n) = cornerLaw (zn n))
    (hreg : ∀ᵐ w ∂μ, CornerRegular (X w)) {q : ℕ → ℝ}
    (hlocal : ∀ᵐ w ∂μ, ∀ S : ℝ≥0, (S : ℝ≥0∞) < (X w).1 → ∀ᶠ n in atTop, ∀ t ≤ S,
      (Xn n w).2.val t = (((X w).2.val t).1 + q n, ((X w).2.val t).2 - q n))
    (T : ℝ≥0) (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => μ (outlive X (Xn (φ k)) T δ)) atTop (𝓝 0) := by
  let η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hη : ∀ k, 0 < η k := fun k => by positivity
  let D := fun k n => outlive X (Xn n) T δ \ visits (Xn n) T (η k)
  have hD : ∀ k, Tendsto (fun n => μ (D k n)) atTop (𝓝 0) := by
    intro k
    have hm : ∀ n, NullMeasurableSet (D k n) μ := fun n =>
      (outlive_nullMeasurable hX (hXn n)).diff (visits_nullMeasurable (hXn n) _)
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n => (D k n).indicator 1) (f := fun _ => 0) (fun _ => 1)
      (fun n => (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hm n))
      (fun n => .of_forall fun w => indicator_le_self' (fun _ _ => zero_le) w)
      (by simp) ?_
    · simpa only [lintegral_indicator_one₀ (hm _), lintegral_zero] using h
    · filter_upwards [hreg, hlocal] with w hr hl
      refine tendsto_const_nhds.congr' ?_
      by_cases hT : (T : ℝ≥0∞) < (X w).1
      · exact .of_forall fun n => (indicator_of_notMem (fun h => h.1.1 hT) _).symm
      · filter_upwards [eventually_visits hr hl hT (hη k)] with n hn
        exact (indicator_of_notMem (fun h => h.2 hn) _).symm
  obtain ⟨φ, hφ, hs⟩ := extraction_forall_of_eventually fun k =>
    (hD k).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (hη k)))
  refine ⟨φ, hφ, ?_⟩
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := htail z hz (zn ∘ φ) (fun n => hzn _) (hlim.comp hφ.tendsto_atTop) η hη hη0
    (δ / 3) (by positivity)
  have hsum := hb.add (ENNReal.tendsto_ofReal hη0)
  rw [ENNReal.ofReal_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_
  calc μ (outlive X (Xn (φ k)) T δ)
      ≤ μ (outlive X (Xn (φ k)) T δ ∩ visits (Xn (φ k)) T (η k)) + μ (D k (φ k)) :=
        measure_le_inter_add_sdiff _ _ _
    _ ≤ _ := by
        refine add_le_add ?_ (hs k).le
        rw [Function.comp_apply, ← hlaw]
        exact outlive_visits_le (hXn _) hδ _

#print axioms exists_outlive_tendsto
end CriticalFK.P755
