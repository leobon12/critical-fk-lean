import CriticalFK.P1890Exact
import CriticalFK.P1836Facts
import CriticalFK.P1437

/-! P1890, the limit. Along a subsequence the readings, the chances and the central loop converge (`good_along`). So the law of (label, loop drawn with the
chances q) is the law of (label, central loop): `same_law`, an equality of means for all Borel functions with values in [0,1]. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1890
open ST3 P1830 I01 P704 P1836 P1869

/-! Sums over the loops of the label. -/

section Total
variable {q : Label × Loop → ℝ} {v : Label}

/-- The sum over the loops, as a sum over their numbers. -/
theorem total_slots (q : Label × Loop → ℝ) (v : Label) (J : Loop → ℝ) : total q v J = ∑' n, if S07.loopEnumerator v.1.1.2 n ≠ none then
    q (v,P493.enumLoop v.1.1.2 n) * J (P493.enumLoop v.1.1.2 n) else 0 := by
  unfold total
  rw [← (P493.occurrenceIndex_injective v.1.1.2).tsum_eq]
  · refine tsum_congr fun o => ?_
    rw [ite_eq_left (by rw [P493.occurrenceIndex_spec]; exact Option.some_ne_none _), P493.enumLoop_occurrenceIndex]
  · intro n hn
    by_cases h : S07.loopEnumerator v.1.1.2 n ≠ none
    · exact ⟨P493.slotOccurrence _ n h, P493.index_slotOccurrence _ n h⟩
    · exact absurd (ite_eq_right h) hn

theorem slot_measurable (n : ℕ) : Measurable fun v : Label => (v,P493.enumLoop v.1.1.2 n) :=
  measurable_id.prodMk ((P493.measurable_enumLoop n).comp measurable_fst.fst.snd)

theorem slot_set (n : ℕ) : MeasurableSet {v : Label | S07.loopEnumerator v.1.1.2 n ≠ none} :=
  measurable_fst.fst.snd (P493.measurableSet_enum_present n)

theorem total_measurable (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p) {J : Label × Loop → ℝ} (hJ : Measurable J) (hJ0 : ∀ p, 0 ≤ J p) :
    Measurable fun v => total q v fun l => J (v,l) := by
  simp only [total_slots]
  refine P1841.tsum_measurable (fun n => ?_) fun n v => ?_
  · exact Measurable.ite (slot_set n) ((hq.comp (slot_measurable n)).mul (hJ.comp (slot_measurable n))) measurable_const
  · split_ifs
    · exact mul_nonneg (hq0 _) (hJ0 _)
    · exact le_rfl

theorem total_summable (hq0 : ∀ p, 0 ≤ q p) (h : IsChance v q) {J : Loop → ℝ} (hJ : ∀ l, 0 ≤ J l ∧ J l ≤ 1) :
    Summable fun o : Occurrence v.1.1.2 => q (v,occurrenceLoop o) * J (occurrenceLoop o) :=
  Summable.of_nonneg_of_le (fun o => mul_nonneg (hq0 _) (hJ _).1) (fun o => mul_le_of_le_one_right (hq0 _) (hJ _).2) h.summable

theorem total_bounds (hq0 : ∀ p, 0 ≤ q p) (h : IsChance v q) {J : Loop → ℝ} (hJ : ∀ l, 0 ≤ J l ∧ J l ≤ 1) :
    0 ≤ total q v J ∧ total q v J ≤ 1 := by
  refine ⟨tsum_nonneg fun o => mul_nonneg (hq0 _) (hJ _).1, ?_⟩
  rw [← h.tsum_eq]
  exact (total_summable hq0 h hJ).tsum_le_tsum (fun o => mul_le_of_le_one_right (hq0 _) (hJ _).2) h.summable

theorem total_near (hq0 : ∀ p, 0 ≤ q p) (h : IsChance v q) {J K : Loop → ℝ} (hJ : ∀ l, 0 ≤ J l ∧ J l ≤ 1) (hK : ∀ l, 0 ≤ K l ∧ K l ≤ 1) :
    |total q v J - total q v K| ≤ total q v fun l => |J l - K l| := by
  have hd (l) : 0 ≤ |J l - K l| ∧ |J l - K l| ≤ 1 :=
    ⟨abs_nonneg _, abs_le.2 ⟨by linarith [(hJ l).1, (hK l).2], by linarith [(hJ l).2, (hK l).1]⟩⟩
  have s1 := total_summable hq0 h hJ
  have s2 := total_summable hq0 h hK
  have s3 := total_summable hq0 h hd
  unfold total
  rw [← s1.tsum_sub s2, abs_le, ← tsum_neg]
  have e (o : Occurrence v.1.1.2) : q (v,occurrenceLoop o) * J (occurrenceLoop o) - q (v,occurrenceLoop o) * K (occurrenceLoop o) =
    q (v,occurrenceLoop o) * (J (occurrenceLoop o) - K (occurrenceLoop o)) := by ring
  refine ⟨s3.neg.tsum_le_tsum (fun o => ?_) (s1.sub s2), (s1.sub s2).tsum_le_tsum (fun o => ?_) s3⟩
  · rw [e, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hq0 _)
  · rw [e]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (hq0 _)

end Total

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Label × Loop → ℝ}

theorem central_along (hx : IsSurface κ x) (hn : MarksNear x) : Along x fun r ω =>
    Tendsto (fun j => ringAt (bare x (r j) ω) (centralAt x (r j) ω)) atTop (𝓝 (centralLimit x ω)) := by
  intro r hr
  obtain ⟨s, hs, h⟩ := fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, comparison_ae hx] with ω h1 h2
  refine P539.central_limit (normalizes_of h2 (hr.comp hs) fun ε hε => (h1 ε hε).mono fun j hj z => ?_).2
  by_contra hc
  exact hj ⟨z, not_le.1 hc⟩

theorem central_aemeasurable (hx : IsSurface κ x) (hn : MarksNear x) : AEMeasurable (centralLimit x) x.primary.law := by
  obtain ⟨s, -, h⟩ := central_along hx hn id strictMono_id
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun j ω => P539.centralRead (x.primary.finite (s j) ω))
    (fun j => (P539.centralRead_measurable.comp (finite_measurable hx _)).aemeasurable) ?_
  exact h

/-- One sample along one sequence of stages. -/
structure Nice (q : Label × Loop → ℝ) (x : RawSurfaceData Ω) (r : ℕ → ℕ) (ω : Ω) : Prop where
  loops : Tendsto (fun j => loopsAt (bare x (r j) ω)) atTop (𝓝 (label .marks x ω).1.1.2)
  read : Tendsto (fun j => readAt (x.primary.scale (r j)) (bare x (r j) ω)) atTop (𝓝 (placeOf (label .marks x ω)))
  chances : ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q
  central : Tendsto (fun j => ringAt (bare x (r j) ω) (centralAt x (r j) ω)) atTop (𝓝 (centralLimit x ω))

/-- What holds for almost every sample. -/
structure Fair (q : Label × Loop → ℝ) (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  mass : ∀ j, massAt (x.primary.scale j) (bare x j ω) ≠ 0
  chance : IsChance (label .marks x ω) q
  inj : Function.Injective (occurrenceLoop (Γ := (label .marks x ω).1.1.2))

theorem fair_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q) :
    ∀ᵐ ω ∂x.primary.law, Fair q x ω := by
  filter_upwards [mass_ae hx, hq1, good_ae hC h9 hx] with ω a b c
  refine ⟨a, b, fun i j hij => ?_⟩
  by_contra hne
  have h4 := c.disjoint.2 i j hne
  rw [hij, disjoint_self] at h4
  exact (range_nonempty _).ne_empty h4

theorem Nice.sub {r s : ℕ → ℕ} {ω : Ω} (h : Nice q x r ω) (hs : StrictMono s) : Nice q x (r ∘ s) ω :=
  ⟨h.loops.comp hs.tendsto_atTop, h.read.comp hs.tendsto_atTop, h.chances.sub hs, h.central.comp hs.tendsto_atTop⟩

theorem nice_along (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x)
    (hqa : Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q) :
    Along x (Nice q x) := by
  intro r hr
  obtain ⟨s, hs, h⟩ := (((approach_along hx hn).and hqa fun r s ω hs h => h.sub hs).and (central_along hx hn)
    fun r s ω hs h => ⟨h.1.sub hs, h.2.sub hs⟩) r hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, P1828.main_limit hC h9 hx] with ω ⟨⟨a, b⟩, c⟩ d
  exact ⟨a.loops, (a.area.prodMk_nhds a.loops).prodMk_nhds (a.size.prodMk_nhds (d.comp (hr.comp hs).tendsto_atTop)), b, c⟩

/-- Continuous tests of readings and loops. -/
theorem Nice.sums {r : ℕ → ℕ} {ω : Ω} (h : Nice q x r ω) (hf : Fair q x ω) (hq0 : ∀ p, 0 ≤ q p) {G : Place × Loop → ℝ} (hG : Continuous G)
    (hG1 : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    Tendsto (fun j => spread (x.primary.scale (r j)) (bare x (r j) ω) fun i =>
      G (readAt (x.primary.scale (r j)) (bare x (r j) ω),ringAt (bare x (r j) ω) i)) atTop
      (𝓝 (total q (label .marks x ω) fun l => G (placeOf (label .marks x ω),l))) :=
  sums_tendsto h.loops (fun j => hf.mass _) hq0 hf.chance h.chances (fun j i => hG1 _) (fun l => hG1 _)
    fun o e he => (hG.tendsto _).comp (h.read.prodMk_nhds he)

theorem unit_norm {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

/-- For continuous tests: the central loop is drawn with the chances q. -/
theorem same_mean (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) (hq0 : ∀ p, 0 ≤ q p)
    (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q)
    (hqa : Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q)
    {G : Place × Loop → ℝ} (hG : Continuous G) (hG1 : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    ∫ ω, total q (label .marks x ω) (fun l => G (placeOf (label .marks x ω),l)) ∂x.primary.law =
      ∫ ω, G (placeOf (label .marks x ω),centralLimit x ω) ∂x.primary.law := by
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  obtain ⟨s, hs, h⟩ := nice_along hC h9 hx hn hqa id strictMono_id
  have hf := fair_ae hC h9 hx hq1
  let g (j : ℕ) : ∀ b : Bare, Loops b → ℝ := fun b i => G (readAt (x.primary.scale j) b,ringAt b i)
  have hg (j) : LoopFun (g j) := place_fun _ hG.measurable
  have h0 (j b i) : 0 ≤ g j b i := (hG1 _).1
  have l1 : Tendsto (fun j => ∫ ω, spread (x.primary.scale (s j)) (bare x (s j) ω) (g (s j) (bare x (s j) ω)) ∂x.primary.law) atTop
      (𝓝 (∫ ω, total q (label .marks x ω) (fun l => G (placeOf (label .marks x ω),l)) ∂x.primary.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((spread_measurable (hg _) _ (h0 _)).comp (bare_measurable hx _)).aestronglyMeasurable) (integrable_const 1) (fun j => ?_) ?_
    · filter_upwards [hf] with ω a using unit_norm (spread_bounds (a.mass _) fun i => hG1 _)
    · filter_upwards [hf, h] with ω a b using b.sums a hq0 hG hG1
  have l2 : Tendsto (fun j => ∫ ω, g (s j) (bare x (s j) ω) (centralAt x (s j) ω) ∂x.primary.law) atTop
      (𝓝 (∫ ω, G (placeOf (label .marks x ω),centralLimit x ω) ∂x.primary.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (central_measurable hx (hg _) (h0 _) _).aestronglyMeasurable) (integrable_const 1) (fun j => .of_forall fun ω => unit_norm (hG1 _)) ?_
    filter_upwards [h] with ω b using (hG.tendsto _).comp (b.read.prodMk_nhds b.central)
  refine tendsto_nhds_unique l1 (l2.congr fun j => (mean_exact hx (hg _) (h0 _) _).symm)

theorem mix_lintegral {Y : Type} [MeasurableSpace Y] {μ : Measure Ω} {D : ℕ → Ω → ℝ≥0∞} {E : ℕ → Ω → Y} (hD : ∀ n, Measurable (D n))
    (hE : ∀ n, Measurable (E n)) {H : Y → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂Measure.sum (fun n => (μ.withDensity (D n)).map (E n)) = ∫⁻ ω, ∑' n, D n ω * H (E n ω) ∂μ := by
  have hm (n) : AEMeasurable (fun ω => D n ω * H (E n ω)) μ := ((hD n).mul (hH.comp (hE n))).aemeasurable
  rw [lintegral_sum_measure, lintegral_tsum hm]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hH (hE n)]
  exact lintegral_withDensity_eq_lintegral_mul _ (hD n) (hH.comp (hE n))

/-- The law of the label and a loop drawn with the chances. -/
def drawnLaw (q : Label × Loop → ℝ) (x : RawSurfaceData Ω) : Measure (Place × Loop) :=
  Measure.sum fun n => (x.primary.law.withDensity fun ω => if S07.loopEnumerator (label .marks x ω).1.1.2 n ≠ none then
    ENNReal.ofReal (q (label .marks x ω,P493.enumLoop (label .marks x ω).1.1.2 n)) else 0).map
      fun ω => (placeOf (label .marks x ω),P493.enumLoop (label .marks x ω).1.1.2 n)

theorem drawn_lintegral (hx : IsSurface κ x) (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q) {H : Place × Loop → ℝ} (hH : Measurable H) (hH1 : ∀ y, 0 ≤ H y ∧ H y ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (H y) ∂drawnLaw q x =
      ∫⁻ ω, ENNReal.ofReal (total q (label .marks x ω) fun l => H (placeOf (label .marks x ω),l)) ∂x.primary.law := by
  have hv := label_measurable hx .marks
  have d (n) : Measurable fun ω => if S07.loopEnumerator (label .marks x ω).1.1.2 n ≠ none then
      ENNReal.ofReal (q (label .marks x ω,P493.enumLoop (label .marks x ω).1.1.2 n)) else 0 :=
    Measurable.ite (hv (slot_set n)) ((hq.comp (slot_measurable n)).comp hv).ennreal_ofReal measurable_const
  have e (n) : Measurable fun ω => (placeOf (label .marks x ω),P493.enumLoop (label .marks x ω).1.1.2 n) :=
    (placeOf_measurable.comp hv).prodMk ((slot_measurable n).comp hv).snd
  have hH' : Measurable fun y => ENNReal.ofReal (H y) := hH.ennreal_ofReal
  rw [drawnLaw, mix_lintegral d e hH']
  refine lintegral_congr_ae ?_
  filter_upwards [hq1] with ω h
  have hs := total_summable hq0 h (J := fun l => H (placeOf (label .marks x ω),l)) fun l => hH1 _
  rw [total, ENNReal.ofReal_tsum_of_nonneg (fun o => mul_nonneg (hq0 _) (hH1 _).1) hs,
    ← (P493.occurrenceIndex_injective (label .marks x ω).1.1.2).tsum_eq]
  · refine tsum_congr fun o => ?_
    rw [ite_eq_left (by rw [P493.occurrenceIndex_spec]; exact Option.some_ne_none _), P493.enumLoop_occurrenceIndex, ENNReal.ofReal_mul (hq0 _)]
  · intro n hn
    by_cases h : S07.loopEnumerator (label .marks x ω).1.1.2 n ≠ none
    · exact ⟨P493.slotOccurrence _ n h, P493.index_slotOccurrence _ n h⟩
    · refine absurd ?_ hn
      dsimp only
      rw [ite_eq_right h, zero_mul]

/-- **The central loop is drawn with the chances q**, for all Borel tests. -/
theorem same_law (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q)
    (hqa : Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q) :
    drawnLaw q x = x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω) := by
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hv := label_measurable hx .marks
  have hm : AEMeasurable (fun ω => (placeOf (label .marks x ω),centralLimit x ω)) x.primary.law :=
    (placeOf_measurable.comp hv).aemeasurable.prodMk (central_aemeasurable hx hn)
  have key {G : Place × Loop → ℝ} (hG : Continuous G) (hG1 : ∀ y, 0 ≤ G y ∧ G y ≤ 1) : ∫⁻ y, ENNReal.ofReal (G y) ∂drawnLaw q x =
      ∫⁻ y, ENNReal.ofReal (G y) ∂x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω) := by
    rw [drawn_lintegral hx hq hq0 hq1 hG.measurable hG1, lintegral_map' hG.measurable.ennreal_ofReal.aemeasurable hm]
    have h := same_mean hC h9 hx hn hq0 hq1 hqa hG hG1
    have m1 : Measurable fun ω => total q (label .marks x ω) fun l => G (placeOf (label .marks x ω),l) :=
      (total_measurable hq hq0 (J := fun p => G (placeOf p.1,p.2)) (hG.measurable.comp ((placeOf_measurable.comp measurable_fst).prodMk measurable_snd))
        fun p => (hG1 _).1).comp hv
    have m2 : AEStronglyMeasurable (fun ω => G (placeOf (label .marks x ω),centralLimit x ω)) x.primary.law :=
      (hG.measurable.comp_aemeasurable hm).aestronglyMeasurable
    rw [← ofReal_integral_eq_lintegral_ofReal, ← ofReal_integral_eq_lintegral_ofReal, h]
    · exact Integrable.of_bound m2 1 (.of_forall fun ω => unit_norm (hG1 _))
    · exact .of_forall fun ω => (hG1 _).1
    · exact Integrable.of_bound m1.aestronglyMeasurable 1 (hq1.mono fun ω a => unit_norm (total_bounds hq0 a fun l => hG1 _))
    · exact hq1.mono fun ω a => (total_bounds hq0 a fun l => hG1 _).1
  have : IsProbabilityMeasure (x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω)) := (Measure.isProbabilityMeasure_map_iff hm).2 hprob
  refine (ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_).symm
  set C : ℝ := nndist f 0 + 1 with hC'
  have hC0 : 0 < C := by positivity
  have hb (y) : (f y : ℝ) ≤ C := by
    have h := NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f y)
    linarith
  have hG : Continuous fun y => (f y : ℝ) / C := (NNReal.continuous_coe.comp f.continuous).div_const _
  have e (y) : (f y : ℝ≥0∞) = ENNReal.ofReal C * ENNReal.ofReal ((f y : ℝ) / C) := by
    rw [← ENNReal.ofReal_mul hC0.le, mul_div_cancel₀ _ hC0.ne', ENNReal.ofReal_coe_nnreal]
  simp only [e]
  rw [lintegral_const_mul _ hG.measurable.ennreal_ofReal, lintegral_const_mul _ hG.measurable.ennreal_ofReal,
    key hG fun y => ⟨by positivity, (div_le_one hC0).2 (hb y)⟩]

/-- The same for all Borel tests with values in [0,1]. -/
theorem same_mean' (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q)
    (hqa : Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q)
    {H : Place × Loop → ℝ} (hH : Measurable H) (hH1 : ∀ y, 0 ≤ H y ∧ H y ≤ 1) :
    ∫ ω, total q (label .marks x ω) (fun l => H (placeOf (label .marks x ω),l)) ∂x.primary.law =
      ∫ y, H y ∂x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω) := by
  have m1 : Measurable fun ω => total q (label .marks x ω) fun l => H (placeOf (label .marks x ω),l) :=
    (total_measurable hq hq0 (J := fun p => H (placeOf p.1,p.2)) (hH.comp ((placeOf_measurable.comp measurable_fst).prodMk measurable_snd))
      fun p => (hH1 _).1).comp (label_measurable hx .marks)
  rw [integral_eq_lintegral_of_nonneg_ae (hq1.mono fun ω a => (total_bounds hq0 a fun l => hH1 _).1) m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (hH1 y).1) hH.aestronglyMeasurable, ← same_law hC h9 hx hn hq hq0 hq1 hqa,
    drawn_lintegral hx hq hq0 hq1 hH hH1]

end Surface
end CriticalFK.P1890
#print axioms CriticalFK.P1890.same_mean'
