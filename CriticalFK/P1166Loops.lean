import CriticalFK.P1084Plan
import CriticalFK.P1087Geometry
import CriticalFK.P781Loops
import CriticalFK.P12Counting

/-! The unsigned observable of a counted loop `L`. Given the unsigned loops the
signs are fair, so a normalised field evaluation on one side of `L` has the
conditional character `∏ cos(2λ · mass cut off by V)` over the other loops `V`.
This product forgets signs, heights, roots and the order of the list. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10

/-- The part of the sphere which `V` separates from `L`. -/
def awayRegion (V L : ST3.Loop) : Region :=
  {z | z ∉ V.trace ∧ Disjoint (connectedComponentIn V.traceᶜ z) L.trace}

theorem isOpen_awayRegion (V L : ST3.Loop) : IsOpen (awayRegion V L) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have ho : IsOpen (connectedComponentIn V.traceᶜ z) :=
    (P170.trace_isClosed V).isOpen_compl.connectedComponentIn
  filter_upwards [ho.mem_nhds (mem_connectedComponentIn hz.1)] with y hy
  exact ⟨connectedComponentIn_subset _ _ hy, by rw [← connectedComponentIn_eq hy]; exact hz.2⟩

/-- Mass of a test in the part cut off by `V`; the loop itself is not counted. -/
def awayMass (χ : ℂ → ℝ) (V L : ST3.Loop) : ℝ :=
  if V = L then 0 else ∫ z in pt ⁻¹' awayRegion V L, χ z

def loopCos (χ : ℂ → ℝ) (L V : ST3.Loop) : ℝ :=
  Real.cos (2 * heightGap * awayMass χ V L)

/-- The unsigned conditional character. It is set to zero at constant loops. -/
def loopChar (χ : ℂ → ℝ) (Γ : ST3.LoopCollection) (L : ST3.Loop) : ℝ :=
  if 0 < L.diameter then ∏' i : ST3.Occurrence Γ, loopCos χ L (ST3.occurrenceLoop i) else 0

theorem measurableSet_away :
    MeasurableSet {x : (ST3.Loop × ST3.Loop) × ℂ | pt x.2 ∈ awayRegion x.1.1 x.1.2} := by
  let := P12.loop_secondCountable
  have h1 : MeasurableSet {x : (ST3.Loop × ST3.Loop) × ℂ | pt x.2 ∈ x.1.1.trace} := by
    have h := P170.measurableSet_trace
    exact (measurable_fst.fst.prodMk
      ((OnePoint.continuous_coe (X := ℂ)).measurable.comp measurable_snd)) h
  have h2 : IsOpen {x : (ST3.Loop × ST3.Loop) × ℂ |
      (connectedComponentIn x.1.1.traceᶜ (pt x.2) ∩ x.1.2.trace).Nonempty} := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro ⟨⟨V, L⟩, z⟩ ⟨q, hq, hqL⟩
    have h := P205.isOpen_component.mem_nhds
      (show (V, pt z, q) ∈ {x : ST3.Loop × ST3.Sphere × ST3.Sphere |
        x.2.2 ∈ connectedComponentIn x.1.traceᶜ x.2.1} from hq)
    rw [nhds_prod_eq, nhds_prod_eq] at h
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h
    obtain ⟨C, hC, D, hD, hCD⟩ := Filter.mem_prod_iff.1 hB
    obtain ⟨O, hOD, hO, hqO⟩ := mem_nhds_iff.1 hD
    have h3 := (P781.isOpen_hit hO).mem_nhds (show (L.trace ∩ O).Nonempty from ⟨q, hqL, hqO⟩)
    have h4 : (fun z : ℂ => pt z) ⁻¹' C ∈ 𝓝 z :=
      (OnePoint.continuous_coe (X := ℂ)).continuousAt hC
    filter_upwards [prod_mem_nhds (prod_mem_nhds hA h3) h4] with y hy
    obtain ⟨r, hr, hrO⟩ := hy.1.2
    exact ⟨r, hAB (show (y.1.1, pt y.2, r) ∈ A ×ˢ B from
      ⟨hy.1.1, hCD ⟨hy.2, hOD hrO⟩⟩), hr⟩
  convert h1.compl.inter h2.measurableSet.compl using 1
  ext x
  simp only [awayRegion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, disjoint_iff_inter_eq_empty,
    not_nonempty_iff_eq_empty]

theorem measurable_awayMass (χ : PlaneTest) :
    Measurable fun x : ST3.Loop × ST3.Loop => awayMass χ x.1 x.2 := by
  let := P12.loop_secondCountable
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const ?_
  have h : StronglyMeasurable (Function.uncurry fun (x : ST3.Loop × ST3.Loop) (z : ℂ) =>
      (pt ⁻¹' awayRegion x.1 x.2).indicator χ z) := by
    apply Measurable.stronglyMeasurable
    have he : (Function.uncurry fun (x : ST3.Loop × ST3.Loop) (z : ℂ) =>
        (pt ⁻¹' awayRegion x.1 x.2).indicator χ z) =
        {x : (ST3.Loop × ST3.Loop) × ℂ | pt x.2 ∈ awayRegion x.1.1 x.1.2}.indicator
          (fun x => χ x.2) := by
      ext ⟨x, z⟩
      rfl
    rw [he]
    exact (χ.continuous.measurable.comp measurable_snd).indicator measurableSet_away
  have hm := (h.integral_prod_right (ν := volume)).measurable
  convert hm using 1
  funext x
  exact (integral_indicator (((isOpen_awayRegion x.1 x.2).preimage
    OnePoint.continuous_coe).measurableSet)).symm

theorem measurable_loopCos (χ : PlaneTest) :
    Measurable fun x : ST3.Loop × ST3.Loop => loopCos χ x.2 x.1 :=
  Real.measurable_cos.comp ((measurable_awayMass χ).const_mul _)

theorem abs_loopCos (χ : ℂ → ℝ) (L V : ST3.Loop) : |loopCos χ L V| ≤ 1 := Real.abs_cos_le_one _

/-- Small loops cut off little mass from a nonconstant loop. -/
theorem awayMass_small (χ : PlaneTest) {L : ST3.Loop} (hL : 0 < L.diameter)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ V : ST3.Loop, V.diameter < δ → |awayMass χ V L| ≤ η := by
  let m : Measure ℂ := volume.withDensity fun z => ‖χ z‖ₑ
  have hi : Integrable (χ : ℂ → ℝ) := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hfin : IsFiniteMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi.2⟩
  let M : Measure ST3.Sphere := m.map pt
  have hptm : Measurable (pt : ℂ → ST3.Sphere) := (OnePoint.continuous_coe (X := ℂ)).measurable
  have hM : IsFiniteMeasure M := by dsimp only [M]; infer_instance
  have hatom (x : ST3.Sphere) : M {x} = 0 := by
    dsimp only [M]
    rw [Measure.map_apply hptm (measurableSet_singleton x)]
    refine (withDensity_absolutelyContinuous _ _) ?_
    refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
    exact OnePoint.coe_injective ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm)
  have hnt : L.trace.Nontrivial := by
    by_contra h
    rw [Set.not_nontrivial_iff] at h
    exact hL.ne' (Metric.diam_subsingleton h)
  have hball (x : ST3.Sphere) : ∃ ρ > 0, M (Metric.ball x ρ) < ENNReal.ofReal η := by
    have ht : Tendsto (fun n : ℕ => M (Metric.ball x (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (M (⋂ n : ℕ, Metric.ball x (1 / ((n : ℝ) + 1))))) := by
      apply tendsto_measure_iInter_atTop
      · exact fun n => Metric.isOpen_ball.measurableSet.nullMeasurableSet
      · intro a b hab
        exact Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by gcongr))
      · exact ⟨0, measure_ne_top _ _⟩
    have he : (⋂ n : ℕ, Metric.ball x (1 / ((n : ℝ) + 1))) = {x} := by
      ext y
      simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
      constructor
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact (h n).not_ge hn.le
      · rintro rfl n
        rw [dist_self]
        positivity
    rw [he, hatom] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
    exact ⟨_, by positivity, hn⟩
  have h1 (x : ST3.Sphere) : ∃ U : Set ST3.Sphere, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧
      (L.trace ∩ Uᶜ).Nonempty ∧ M U < ENNReal.ofReal η := by
    obtain ⟨ρ, hρ, hs⟩ := hball x
    obtain ⟨a, ha, hax⟩ := hnt.exists_ne x
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := P1087.exists_small_cap hax hρ
    exact ⟨U, h1, h2, h3, ⟨a, ha, h4⟩, (measure_mono h5).trans_lt hs⟩
  choose U hUo hxU hUc hUL hUM using h1
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ST3.Sphere))
    (c := U) isCompact_univ hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨δ, hδ, fun V hV => ?_⟩
  unfold awayMass
  split_ifs with hVL
  · simpa using hη.le
  obtain ⟨x, hx⟩ := P170.trace_nonempty V
  obtain ⟨i, hi'⟩ := hcov x (mem_univ _)
  have hVU : V.trace ⊆ U i := fun y hy => hi' <| by
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem (P170.trace_isCompact V).isBounded hy hx).trans_lt hV
  have hsub : awayRegion V L ⊆ U i := by
    intro y hy
    by_contra hyU
    obtain ⟨a, haL, haU⟩ := hUL i
    have hc : (U i)ᶜ ⊆ connectedComponentIn V.traceᶜ y :=
      (hUc i).subset_connectedComponentIn hyU (compl_subset_compl.2 hVU)
    exact hy.2.le_bot ⟨hc haU, haL⟩
  have hms : MeasurableSet (pt ⁻¹' awayRegion V L : Set ℂ) :=
    ((isOpen_awayRegion V L).preimage OnePoint.continuous_coe).measurableSet
  have hb : ENNReal.ofReal |∫ z in pt ⁻¹' awayRegion V L, χ z| ≤ ENNReal.ofReal η := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    calc _ ≤ ∫⁻ z in pt ⁻¹' awayRegion V L, ‖χ z‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = m (pt ⁻¹' awayRegion V L) := (withDensity_apply _ hms).symm
      _ ≤ m (pt ⁻¹' U i) := measure_mono (preimage_mono hsub)
      _ = M (U i) := (Measure.map_apply hptm (hUo i).measurableSet).symm
      _ ≤ _ := (hUM i).le
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 hb

/-- A product of numbers in `[-1,1]`, almost all of them nonnegative, converges
in every order. -/
theorem multipliable_of_unit {ι : Type*} {f : ι → ℝ} (h1 : ∀ i, |f i| ≤ 1)
    (h0 : {i | f i < 0}.Finite) : Multipliable f := by
  let g : ι → ℝ := fun i => if f i < 0 then f i else 1
  let k : ι → ℝ := fun i => if f i < 0 then 1 else f i
  have hg : Multipliable g := multipliable_of_ne_finset_one (s := h0.toFinset) fun i hi => by
    have hi' : ¬ f i < 0 := fun h => hi (h0.mem_toFinset.2 h)
    simp only [g, ite_eq_right hi']
  have hk0 (i : ι) : 0 ≤ k i := by
    dsimp only [k]
    split_ifs with h
    · exact zero_le_one
    · exact not_lt.1 h
  have hk1 (i : ι) : k i ≤ 1 := by
    dsimp only [k]
    split_ifs with h
    · exact le_rfl
    · exact (abs_le.1 (h1 i)).2
  have hk : Multipliable k := by
    have hanti : Antitone fun s : Finset ι => ∏ i ∈ s, k i := fun s t hst =>
      Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun i _ => hk0 i) (fun i _ _ => hk1 i)
    refine ⟨⨅ s : Finset ι, ∏ i ∈ s, k i, ?_⟩
    exact tendsto_atTop_ciInf hanti ⟨0, by
      rintro _ ⟨s, rfl⟩
      exact Finset.prod_nonneg fun i _ => hk0 i⟩
  refine (hg.mul hk).congr fun i => ?_
  dsimp only [g, k]
  split_ifs <;> simp

theorem abs_tprod_le {ι : Type*} {f : ι → ℝ} (h1 : ∀ i, |f i| ≤ 1) : |∏' i, f i| ≤ 1 := by
  by_cases h : Multipliable f
  · refine le_of_tendsto' ((continuous_abs.tendsto _).comp h.hasProd) fun s => ?_
    rw [Function.comp_apply, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => h1 i
  · rw [tprod_eq_one_of_not_multipliable h, abs_one]

theorem abs_loopChar (χ : ℂ → ℝ) (Γ : ST3.LoopCollection) (L : ST3.Loop) :
    |loopChar χ Γ L| ≤ 1 := by
  unfold loopChar
  split_ifs
  · exact abs_tprod_le fun i => abs_loopCos _ _ _
  · simp

/-- The factors which can be negative come from finitely many large loops. -/
theorem loopCos_nonneg (χ : PlaneTest) {L : ST3.Loop} (hL : 0 < L.diameter) :
    ∃ δ > 0, ∀ V : ST3.Loop, V.diameter < δ → 0 ≤ loopCos χ L V := by
  have hg : 0 < heightGap := heightGap_pos
  obtain ⟨δ, hδ, h⟩ := awayMass_small χ hL (η := 1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun V hV => ?_⟩
  have h2 : |2 * heightGap * awayMass χ V L| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * heightGap * |awayMass χ V L| ≤ 2 * heightGap * (1 / 2) := by gcongr; exact h V hV
      _ = Real.pi / 2 := by unfold heightGap; ring
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 h2).1 (abs_le.1 h2).2

theorem multipliable_loopCos (χ : PlaneTest) {L : ST3.Loop} (hL : 0 < L.diameter)
    (Γ : ST3.LoopCollection) :
    Multipliable fun i : ST3.Occurrence Γ => loopCos χ L (ST3.occurrenceLoop i) := by
  obtain ⟨δ, hδ, h⟩ := loopCos_nonneg χ hL
  refine multipliable_of_unit (fun i => abs_loopCos _ _ _) ?_
  refine (ST3.finite_large_occurrences Γ (δ / 2) (half_pos hδ)).subset fun i hi => ?_
  change δ / 2 < _
  by_contra hc
  exact (h _ ((not_lt.1 hc).trans_lt (half_lt_self hδ))).not_gt hi

end CriticalFK.P1166
