import CriticalFK.P1757Block
import CriticalFK.P1508
import CriticalFK.P1509
import CriticalFK.P1406Rows
import CriticalFK.P1402Plan

/-! P1757: limit law of the scales of the completed reference (`P1402.Gap7`), for every sequence of
scales tending to infinity. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical BigOperators
namespace CriticalFK.P1757
open I01 P1298

/-- A normalized law is within the mass of {g ≠ 1} of its version with density g. -/
theorem cut_law {A : Type} [MeasurableSpace A] (d μ : Measure A) [IsProbabilityMeasure d]
    [IsFiniteMeasure μ] (h0 : μ univ ≠ 0) (g : A → ℝ) (hg : Measurable g)
    (hg1 : ∀ x, g x ∈ Icc (0:ℝ) 1) (S : Set A) (hS : MeasurableSet S) :
    unit μ S ≤ unitOr d (μ.withDensity fun x => ENNReal.ofReal (g x)) S + unit μ {x | g x ≠ 1} := by
  have hu := unit_probability μ h0
  let μ' := μ.withDensity fun x => ENNReal.ofReal (g x)
  have hB : MeasurableSet {x | g x ≠ 1} := (hg (measurableSet_singleton 1)).compl
  have hle : μ' ≤ μ := by
    refine Measure.le_iff.2 fun T hT => ?_
    rw [withDensity_apply _ hT]
    calc _ ≤ ∫⁻ _x in T, 1 ∂μ := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg1 x).2
      _ = μ T := by simp
  have hfin : IsFiniteMeasure μ' := ⟨(hle univ).trans_lt (measure_lt_top _ _)⟩
  have hmass : μ univ ≤ μ' univ + μ {x | g x ≠ 1} := by
    rw [← measure_add_measure_compl hB, add_comm]
    refine add_le_add ?_ le_rfl
    refine le_trans (le_of_eq ?_) (measure_mono (subset_univ {x | g x ≠ 1}ᶜ))
    rw [withDensity_apply _ hB.compl, setLIntegral_congr_fun (g := fun _ => 1) hB.compl]
    · simp
    · intro x hx
      have : g x = 1 := not_not.1 hx
      simp [this]
  by_cases hz : μ' univ = 0
  · have h1 : unit μ univ ≤ unit μ {x | g x ≠ 1} := by
      rw [unit, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hz, zero_add] at hmass
      gcongr
    exact (measure_mono (subset_univ S)).trans (h1.trans le_add_self)
  · have e : unitOr d μ' = unit μ' := by unfold unitOr; rw [ite_eq_right hz]
    change _ ≤ unitOr d μ' S + _
    rw [e]
    refine cut_compare μ μ' hle hz _ ?_ S hS
    refine hmass.trans (le_of_eq ?_)
    rw [unit, Measure.smul_apply, smul_eq_mul, mul_right_comm,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

variable (c : FiniteChartCode)

/-- Default record, never used at large scales. -/
def spare : Measure (NuisanceRecord c) := Measure.dirac (nuisanceRecord c 1 (0, 0, fun _ => []))

instance : IsProbabilityMeasure (spare c) := by unfold spare; infer_instance

/-- The completion with cutoff m, normalized. -/
def cutStage (m : ℕ) (P : ℝ) (a : BlockAtoms c) : Measure (NuisanceRecord c) :=
  unitOr (spare c) (scaledNuisance c m P a)

theorem scaled_base (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    IsFiniteMeasure ((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
      (nuisanceRecord c P)) := by
  have h1 := P562.nuisanceMass_total_lt_top raw_law c P hP a
  refine ⟨?_⟩
  rw [Measure.map_apply (nuisanceRecord_measurable c P) .univ, preimage_univ, Measure.smul_apply,
    smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1

theorem scaled_finite (m : ℕ) (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    IsFiniteMeasure (scaledNuisance c m P a) := by
  have := scaled_base c P hP a
  refine ⟨?_⟩
  rw [scaledNuisance, withDensity_apply _ .univ, Measure.restrict_univ]
  calc _ ≤ ∫⁻ _x, 1 ∂((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
        (nuisanceRecord c P)) := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (recordCut_mem c m x).2
    _ < ∞ := by rw [lintegral_one]; exact measure_lt_top _ _

theorem cutStage_probability (m : ℕ) (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    IsProbabilityMeasure (cutStage c m P a) := by
  have := scaled_finite c m P hP a
  exact unitOr_probability _ _

/-- The cutoff changes the completion of a supported block family by the mass of {cut ≠ 1}. -/
theorem stage_compare (hc : c.Separable) (m : ℕ) (P : ℝ) (hP : 1 < P) (a : BlockAtoms c)
    (ha : a ∈ supported c) (S : Set (NuisanceRecord c)) (hS : MeasurableSet S) :
    nuisanceLaw c P a (nuisanceRecord c P ⁻¹' S) ≤ cutStage c m P a S +
      nuisanceLaw c P a {n | recordCut c m (nuisanceRecord c P n) ≠ 1} := by
  have hb := scaled_base c P hP a
  have hm := nuisanceRecord_measurable c P
  obtain ⟨h0, h1, h2⟩ := nuisance_total c hc P hP a ha
  have hs := completionScale_ne_zero c hP
  have hs' : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hz : ((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
      (nuisanceRecord c P)) univ ≠ 0 := by
    rw [Measure.map_apply hm .univ, preimage_univ, Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs h0
  have e : unit ((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
      (nuisanceRecord c P)) = (nuisanceLaw c P a).map (nuisanceRecord c P) := by
    rw [unit_map _ hm, unit_smul _ hs hs', h2]; rfl
  have hcut := (recordCut_continuous c m).measurable
  have h := cut_law (spare c) _ hz (recordCut c m) hcut (recordCut_mem c m) S hS
  have hB : MeasurableSet {x | recordCut c m x ≠ 1} := (hcut (measurableSet_singleton 1)).compl
  rw [e, Measure.map_apply hm hS, Measure.map_apply hm hB] at h
  exact h

/-- Extreme lengths carry the whole loss. -/
theorem cut_union (m : ℕ) (P : ℝ) (hP : 1 < P) :
    completedReferenceLaw c P {k | recordCut c m (nuisanceRecord c P k.2) ≠ 1} ≤
      ∑ i : P1431.FreeSweep c, completedReferenceLaw c P
        {k | P1509.cutLengths m P (k.2.2.2 i.1).length} := by
  have hT := peelingTime_pos hP
  have hsub : {k : RawChartKey c | recordCut c m (nuisanceRecord c P k.2) ≠ 1} ⊆
      ⋃ i : P1431.FreeSweep c, {k | P1509.cutLengths m P (k.2.2.2 i.1).length} := by
    intro z hz
    by_contra hn
    refine hz ?_
    unfold recordCut
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · rfl
    · have h2 : ¬ P1509.cutLengths m P (z.2.2.2 i).length := fun h =>
        hn (mem_iUnion.2 ⟨⟨i, hi⟩, h⟩)
      unfold P1509.cutLengths at h2
      rw [not_or, not_lt, not_lt] at h2
      exact P1509.timeCut_one m _ ((le_div_iff₀ hT).2 h2.1) ((div_le_iff₀ hT).2 h2.2)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  rw [tsum_fintype]

theorem row_tight (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ K : ℕ, ∀ᶠ j in atTop,
      (Measure.pi fun b => referenceBlockLaw c b (P j))
        {a | (K:ℝ) ≤ P1509.rowSum c (rowsOf c (P j) a)} ≤ ε := by
  have h1 : min ε 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have h2 : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' h1
  obtain ⟨B, P₀, h⟩ := P1406.rows_tight c hc _ h2
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ b : Fin c.blocks, ∑ _i : Fin (c.dim b), B)
  refine ⟨K, ?_⟩
  filter_upwards [hP.eventually_ge_atTop P₀] with j hj
  refine (measure_mono fun a ha => ?_).trans ((h (P j) hj (hP1 j)).trans ?_)
  · by_contra hn
    simp only [mem_ofPred_eq, not_exists, not_lt] at hn
    have : P1509.rowSum c (rowsOf c (P j) a) ≤ ∑ b : Fin c.blocks, ∑ _i : Fin (c.dim b), B :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hn b i
    exact absurd (le_trans (show (K:ℝ) ≤ _ from ha) this) (not_le.2 hK)
  · rw [ENNReal.ofReal_toReal h1]; exact min_le_left _ _

/-- The cutoff loss is small, uniformly at large scales. -/
theorem loss_small (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, ∀ᶠ j in atTop,
      completedReferenceLaw c (P j) {k | recordCut c m (nuisanceRecord c (P j) k.2) ≠ 1} ≤
        ENNReal.ofReal ε := by
  let N : ℝ := Fintype.card (P1431.FreeSweep c)
  let ε' := ε / (4 * (N + 1))
  have hN : 0 ≤ N := by positivity
  have hε' : 0 < ε' := by positivity
  choose η hη hs using fun i : P1431.FreeSweep c =>
    P1509.length_small c hc P hP (row_tight c hc P hP1 hP) i.1 i.2 ε' hε'
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i : P1431.FreeSweep c =>
    P1509.cut_rate.eventually (gt_mem_nhds (hη i))).exists
  refine ⟨m, ?_⟩
  filter_upwards [eventually_all.2 hs] with j h1
  have hT := peelingTime_pos (hP1 j)
  refine (cut_union c m _ (hP1 j)).trans ?_
  refine (Finset.sum_le_sum fun i _ => h1 i (P1509.cutLengths m (P j)) ?_).trans ?_
  · exact (P1509.few_outside _ (hP1 j) (2 / ((m:ℝ) + 1)) ((m:ℝ) + 1) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hm i).le hT.le))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : N * (4 * ε') = N / (N + 1) * ε := by simp only [ε']; field_simp
    have h6 : N / (N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    change N * (4 * ε') ≤ ε
    rw [h5]; nlinarith

/-- Scales as a function of the block parameters and the nuisance record. -/
def scalesOf (z : (Fin c.blocks → BlockParameter) × NuisanceRecord c) : ChartScales :=
  (joinMacro c z.1 z.2).1

theorem scalesOf_continuous : Continuous (scalesOf c) := (joinMacro_continuous c).fst

/-- The scales with the cutoff m. -/
def cutScales (m : ℕ) (P : ℝ) : Measure ChartScales :=
  ((Measure.pi fun b => referenceBlockLaw c b P) ⊗ₘ S13.kernelOrZero (cutStage c m P)).map
    fun z => scalesOf c (paramsOf c P z.1, id z.2)

theorem cut_scales_limit (hc : c.Separable) (m : ℕ) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) :
    ∃ R : Measure ChartScales, IsProbabilityMeasure R ∧
      S03.WeakLimit (fun j => cutScales c m (P j)) R := by
  obtain ⟨ν, hν, hνl⟩ := blocks_limit c hc P hP1 hP
  obtain ⟨K, hK0, hKc, hK⟩ := P1508.nuisance_limit c hc m
  have hfin : ∀ y, IsFiniteMeasure (K y) := fun y => (hKc (fun _ => y) y tendsto_const_nhds).2.1
  have hbl := fun j b => blockLaw_probability c b (P j)
  refine stage_weak (fun j => Measure.pi fun b => referenceBlockLaw c b (P j))
    (fun j => inferInstance) ν hν (fun _ => supported c) (fun j => discrepancySize c (P j))
    (fun j => paramsOf c (P j)) (fun j => cutStage c m (P j))
    (fun j t => cutStage_probability c m _ (hP1 j) t) (fun _ => id) (fun _ => measurable_id)
    (fun x => unit (K (rowsFrom c x))) (fun x => unit_probability _ (hK0 _))
    (fun u u₀ hu => unit_limit (hKc _ _ (((rowsFrom_continuous c).tendsto u₀).comp hu)) (hK0 _)
      fun j => hK0 _) ?_ (fun j t => discrepancySize_nonneg c _ _)
    (.of_forall fun j => blocks_supported c hc (P j) (hP1 j))
    (fun δ hδ => (discrepancy_vanishes c δ hδ).comp hP) hνl (scalesOf c) (scalesOf_continuous c)
    (scalesOf_continuous c).measurable
  intro φ t x hφ ht hd hx
  simp only [Measure.map_id]
  refine unitOr_limit (fun _ => spare c) (fun _ => inferInstance) ?_ (hK0 _)
  refine hK (fun k => P (φ k)) t (rowsFrom c x) (fun k => hP1 _) (hP.comp hφ) ht hd ?_
  have h := ((rowsFrom_continuous c).tendsto x).comp hx
  exact h.congr fun k => rowsFrom_params c _ _

theorem scales_compare (hc : c.Separable) (m : ℕ) (P : ℝ) (hP : 1 < P) (S : Set ChartScales)
    (hS : MeasurableSet S) :
    (completedReferenceLaw c P).map (keyScales c P) S ≤ cutScales c m P S +
      completedReferenceLaw c P {k | recordCut c m (nuisanceRecord c P k.2) ≠ 1} := by
  have hbl := fun b => blockLaw_probability c b P
  have hk1 := P562.nuisanceKernel_markov c P
  have hk2 := S13.kernelOrZero_markov (cutStage c m P) (measurable_of_countable _)
    (cutStage_probability c m P hP)
  have hsm := (scalesOf_continuous c).measurable
  have hm : Measurable fun z : BlockAtoms c × NuisanceRecord c =>
      scalesOf c (paramsOf c P z.1, id z.2) :=
    hsm.comp (((measurable_of_countable (paramsOf c P)).comp measurable_fst).prodMk measurable_snd)
  have hB : MeasurableSet {k : RawChartKey c | recordCut c m (nuisanceRecord c P k.2) ≠ 1} :=
    (Set.to_countable _).measurableSet
  have hks : Measurable (keyScales c P) := measurable_of_countable _
  rw [Measure.map_apply hks hS, cutScales, Measure.map_apply hm hS, completedReferenceLaw,
    Measure.compProd_apply (hks hS), Measure.compProd_apply (hm hS), Measure.compProd_apply hB,
    ← lintegral_add_left (measurable_of_countable _)]
  refine lintegral_mono_ae ?_
  have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
    blocks_supported c hc P hP
  filter_upwards [hsup] with a ha
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _),
    S13.kernelOrZero_apply _ (measurable_of_countable _)]
  have h := stage_compare c hc m P hP a ha {n | scalesOf c (paramsOf c P a, n) ∈ S}
    ((hsm.comp (measurable_const.prodMk measurable_id)) hS)
  refine le_trans (measure_mono fun n hn => ?_) h
  have e := congrArg Prod.fst (join_macro c hc P a n)
  change scalesOf c (paramsOf c P a, nuisanceRecord c P n) ∈ S
  have e' : scalesOf c (paramsOf c P a, nuisanceRecord c P n) = keyScales c P (a, n) := e.symm
  rw [e']; exact hn

/-- **Limit law of the scales under the corrected reference.** -/
theorem Gap7_of : CriticalFK.P1402.Gap7 := by
  intro c hc _ P hP1 hP
  have hp : ∀ j, IsProbabilityMeasure (completedReferenceLaw c (P j)) := fun j =>
    (P562.CompletedReferenceProbability_of c hc (P j) (hP1 j)).1
  obtain ⟨R, -, hR⟩ := soft_limit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j)))
    (fun j => map_prob _ (measurable_of_countable _)) fun ε hε => by
      obtain ⟨m, hm⟩ := loss_small c hc P hP1 hP ε hε
      obtain ⟨R, hR, hRl⟩ := cut_scales_limit c hc m P hP1 hP
      refine ⟨fun j => cutScales c m (P j), R, fun j => ?_, hR, hRl, ?_⟩
      · have hbl := fun b => blockLaw_probability c b (P j)
        have hk2 := S13.kernelOrZero_markov (cutStage c m (P j)) (measurable_of_countable _)
          (cutStage_probability c m (P j) (hP1 j))
        exact map_prob _ ((scalesOf_continuous c).measurable.comp
          (((measurable_of_countable (paramsOf c (P j))).comp measurable_fst).prodMk
            measurable_snd))
      · filter_upwards [hm] with j hj S hS
        exact (scales_compare c hc m (P j) (hP1 j) S hS).trans (add_le_add le_rfl hj)
  exact ⟨R, hR⟩

end CriticalFK.P1757
