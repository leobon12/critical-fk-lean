import CriticalFK.P534Plan
import CriticalFK.P1704Skorokhod
import InteractingSLE.Foundations.Measure.Tightness

/-! P1907: **the soft limit** (Gap2 of the plan P534). Prokhorov in one Polish topology of `Z` gives the subsequence and the limit. For a Borel
reading `f` take a finer Polish topology which makes `f` continuous: the laws are tight there too, its compact sets are closed in the first
topology, so the laws converge weakly in the finer topology as well; then Skorokhod. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1907
open P534
open P1637 (Core)

variable {Z : Type} [MeasurableSpace Z]

/-- One side with the length. -/
def side (s : Bool) (q : Core Z) : ℝ × Z := (q.2.1, q.2.2 s)

theorem measurable_side (s : Bool) : Measurable (side (Z := Z) s) :=
  (measurable_fst.comp measurable_snd).prodMk ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))

/-- Sets which are small for `m` are small for both sides, late in the sequence. -/
theorem small {m : Measure (ℝ × Z)} {ν : ℕ → Measure (Core Z)} (h : SoftBound m ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A, MeasurableSet A → m A ≤ δ → ∀ᶠ j in atTop, ∀ s, ν j (side s ⁻¹' A) ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, hj⟩ := h (ε / 2) (by positivity)
  have h2 : 0 < ENNReal.ofReal (ε / 2) := by simpa using hε
  refine ⟨ENNReal.ofReal (ε / 2) / K, ENNReal.div_pos h2.ne' hK, fun A hA hm => ?_⟩
  filter_upwards [hj] with j hj s
  calc ν j (side s ⁻¹' A) ≤ K * m A + ENNReal.ofReal (ε / 2) := hj s A hA
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact (mul_le_mul_right hm K).trans ENNReal.mul_div_le
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

section top
variable [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]

omit [MeasurableSpace Z] [PolishSpace Z] [BorelSpace Z] in
theorem continuous_side (s : Bool) : Continuous (side (Z := Z) s) := by unfold side; fun_prop

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem compact_core {C : Set (ℝ × Z)} (hC : IsCompact C) : IsCompact (⋂ s, side (Z := Z) s ⁻¹' C) := by
  have h : IsCompact ((univ : Set Bool) ×ˢ ((Prod.fst '' C) ×ˢ (Set.pi univ fun _ : Bool => Prod.snd '' C))) :=
    isCompact_univ.prod ((hC.image continuous_fst).prod (isCompact_univ_pi fun _ => hC.image continuous_snd))
  refine h.of_isClosed_subset (isClosed_iInter fun s => hC.isClosed.preimage (continuous_side s)) fun q hq => ?_
  have hq := mem_iInter.1 hq
  exact ⟨mem_univ _, ⟨_, hq true, rfl⟩, fun s _ => ⟨_, hq s, rfl⟩⟩

theorem tight {m : Measure (ℝ × Z)} [IsProbabilityMeasure m] {ν : ℕ → Measure (Core Z)} (hp : ∀ j, IsProbabilityMeasure (ν j))
    (h : SoftBound m ν) : IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e + ENNReal.ofReal e ≤ ε := by
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr : 0 < r := by simpa using hr
    refine ⟨r / 2, by positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
    exact hr'.le
  obtain ⟨δ, hδ, hs⟩ := small h he
  obtain ⟨C, hC, hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_singleton (μ := m)) δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs Cᶜ hC.measurableSet.compl (hm m rfl))
  have h1 : ∀ j, ∃ K : Set (Core Z), IsCompact K ∧ ν j Kᶜ ≤ ε := fun j => by
    obtain ⟨K, hK, hK'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_singleton (μ := ν j)) ε hε
    exact ⟨K, hK, hK' _ rfl⟩
  choose K hK hK' using h1
  refine ⟨(⋂ s, side s ⁻¹' C) ∪ ⋃ j ∈ Finset.range N, K j,
    (compact_core hC).union ((Finset.range N).isCompact_biUnion fun j _ => hK j), ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < N
  · refine (measure_mono (compl_subset_compl.2 ?_)).trans (hK' j)
    exact (subset_biUnion_of_mem (u := fun j => K j) (Finset.mem_coe.2 (Finset.mem_range.2 hj))).trans subset_union_right
  · have h2 := hN j (not_lt.1 hj)
    refine (measure_mono (t := side true ⁻¹' Cᶜ ∪ side false ⁻¹' Cᶜ) fun q hq => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (h2 true) (h2 false)).trans hee))
    by_contra hc
    refine hq (Or.inl (mem_iInter.2 fun s => ?_))
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hc
    cases s
    exacts [hc.2, hc.1]

/-- The limit has both sides absolutely continuous. -/
theorem limit_ac {m : Measure (ℝ × Z)} [IsProbabilityMeasure m] {ν : ℕ → ProbabilityMeasure (Core Z)} {ν' : ProbabilityMeasure (Core Z)}
    (h : SoftBound m fun j => (ν j : Measure (Core Z))) (hl : Tendsto ν atTop (𝓝 ν')) (s : Bool) :
    (ν' : Measure (Core Z)).map (side s) ≪ m := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (measurable_side s) hA]
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨δ, hδ, hs⟩ := small h (NNReal.coe_pos.2 hε)
  obtain ⟨G, hAG, hG, hGm⟩ := A.exists_isOpen_lt_of_lt (μ := m) δ (h0 ▸ hδ)
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl (hG.preimage (continuous_side s))
  rw [zero_add]
  refine (measure_mono (preimage_mono hAG)).trans (h1.trans ?_)
  refine (liminf_le_of_frequently_le' (((hs G hG.measurableSet hGm.le).mono fun j hj => hj s).frequently)).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]

/-- Weak convergence, seen on the compact sets, gives the couplings for every continuous reading. -/
theorem couple {ν : ℕ → Measure (Core Z)} {ν' : Measure (Core Z)} (hp : ∀ j, IsProbabilityMeasure (ν j)) (hp' : IsProbabilityMeasure ν')
    (ht : IsTightMeasureSet (range ν)) (hK : ∀ K, IsCompact K → limsup (fun j => ν j K) atTop ≤ ν' K)
    {X : Type} [TopologicalSpace X] {f : Z → X} (hf : Continuous f) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (μ : Measure Y) (q : ℕ → Y → Core Z) (q' : Y → Core Z),
      IsProbabilityMeasure μ ∧ (∀ j, Measurable (q j) ∧ μ.map (q j) = ν j) ∧ Measurable q' ∧ μ.map q' = ν' ∧
      ∀ᵐ y ∂μ, (∀ᶠ j in atTop, (q j y).1 = (q' y).1) ∧ Tendsto (fun j => (q j y).2.1) atTop (𝓝 (q' y).2.1) ∧
        ∀ s, Tendsto (fun j => f ((q j y).2.2 s)) atTop (𝓝 (f ((q' y).2.2 s))) := by
  let N : ℕ → ProbabilityMeasure (Core Z) := fun j => ⟨ν j, hp j⟩
  let N' : ProbabilityMeasure (Core Z) := ⟨ν', hp'⟩
  have hl : Tendsto N atTop (𝓝 N') := by
    refine tendsto_of_forall_isCompact_of_isTightMeasureSet ht fun K hc => ?_
    rw [← ENNReal.coe_le_coe, ENNReal.ofNNReal_limsup (isBoundedUnder_of_eventually_le (a := 1) (by simp))]
    simpa [N, N', ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hK K hc
  let _ : MetricSpace (Core Z) := TopologicalSpace.metrizableSpaceMetric (Core Z)
  have : Nonempty (Core Z) := nonempty_of_isProbabilityMeasure ν'
  have hw : S09.FiniteWeakly ν ν' := by
    refine ⟨fun j => inferInstance, inferInstance, fun g hg hb => ?_⟩
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hl
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg C fun x => hC _ ⟨x, rfl⟩)
  obtain ⟨T, h1, h2, h3⟩ := P1704.transport (X := Core Z) (Measure.dirac ()) (μ := fun _ : Unit => ν') measurable_const fun _ => hp'
  have hT : ∀ ρ : Measure (Core Z), IsProbabilityMeasure ρ → Measurable (T ρ) := fun ρ hρ =>
    (h1 Unit (fun _ => ρ) measurable_const fun _ => hρ).comp (measurable_const.prodMk measurable_id : Measurable fun u : ℝ => ((), u))
  have h4 := (ae_dirac_iff (MeasurableSet.of_discrete)).1 h3 ν hp hw
  refine ⟨ℝ, inferInstance, inferInstance, P1704.unif, fun j => T (ν j), T ν', inferInstance, fun j => ⟨hT _ (hp j), h2 _ (hp j)⟩,
    hT _ hp', h2 _ hp', h4.mono fun u hu => ?_⟩
  refine ⟨?_, (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu, fun s => ?_⟩
  · have := (continuous_fst.continuousAt.tendsto.comp hu)
    rw [nhds_discrete] at this
    exact tendsto_pure.1 this
  · exact (hf.comp ((continuous_apply s).comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hu

end top

/-- Compact sets of a finer topology are closed. -/
theorem closed_of_le {E : Type} {a b : TopologicalSpace E} (h : a ≤ b) (hb : @T2Space E b) {K : Set E} (hK : @IsCompact E a K) : @IsClosed E b K := by
  have h1 := @IsCompact.image E E a b K id hK (continuous_id_of_le h)
  rw [image_id] at h1
  exact @IsCompact.isClosed E b hb K h1

/-- **Gap 2 of the plan P534.** -/
theorem Gap2_of : CriticalFK.P534.Gap2 := by
  intro Z _ _ m _ ν hp hb
  let t : TopologicalSpace Z := (upgradeStandardBorel Z).toTopologicalSpace
  have hP : PolishSpace Z := (upgradeStandardBorel Z).toPolishSpace
  have hB : BorelSpace Z := (upgradeStandardBorel Z).toBorelSpace
  obtain ⟨N', r, hr, hl⟩ := InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet
    (fun j => (⟨ν j, hp j⟩ : ProbabilityMeasure (Core Z))) (tight hp hb)
  have hbr : SoftBound m (ν ∘ r) := fun ε hε => by
    obtain ⟨K, hK, h⟩ := hb ε hε
    exact ⟨K, hK, hr.tendsto_atTop.eventually h⟩
  have hcl : ∀ F : Set (Core Z), IsClosed F → limsup (fun j => (ν ∘ r) j F) atTop ≤ (N' : Measure (Core Z)) F := fun F hF =>
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hF
  have hT2 : T2Space (Core Z) := inferInstance
  refine ⟨r, N', hr, N'.2, fun s => limit_ac hbr hl s, fun X _ _ _ _ f hf => ?_⟩
  obtain ⟨t', hle, hc, hP'⟩ := hf.exists_continuous
  have hB' : @BorelSpace Z t' _ := @BorelSpace.mk Z t' _ (hB.measurable_eq.trans (borel_eq_borel_of_le hP' hP hle).symm)
  have hK : ∀ K : Set (Core Z), @IsCompact (Core Z) (@instTopologicalSpaceProd _ _ _ (@instTopologicalSpaceProd _ _ _ (@Pi.topologicalSpace _ _ fun _ => t'))) K →
      limsup (fun j => (ν ∘ r) j K) atTop ≤ (N' : Measure (Core Z)) K := fun K hK => by
    refine hcl K (closed_of_le ?_ hT2 hK)
    exact inf_le_inf le_rfl (induced_mono (inf_le_inf le_rfl (induced_mono (iInf_mono fun _ => induced_mono hle))))
  exact @couple Z _ t' hP' hB' (ν ∘ r) N' (fun j => hp _) N'.2 (@tight Z _ t' hP' hB' m _ (ν ∘ r) (fun j => hp _) hbr) hK X _ f hc

end CriticalFK.P1907
#print axioms CriticalFK.P1907.Gap2_of
