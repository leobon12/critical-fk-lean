import CriticalFK.P1911Settle
import CriticalFK.P1835Count

/-! P1911: **the mass of the finite weights** as a mean over the maps (`mass_eq`), the rare loops off the window (`off_small`), and the lower limit for one converging
sequence of maps (`sum_lower`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 I01
open S09 (SphereSample SphereMarked SourceLoop Source FullLoopComparison intrinsicLength finiteSphereLaw)

/-- The scale of the maps with n edges. -/
def scaleAt (n : ℕ+) : ℝ := max 2 (S03.B n)

/-- The sum of the weights of the loops, in units. -/
def mapSum (x : S09.FiniteSample) : ℝ≥0∞ := ∑ L : SourceLoop x, ENNReal.ofReal (P1836.heft (scaleAt x.1)
  (S03.bluePerimeter (ST1.representative x.2.1) L) (S03.redPerimeter (ST1.representative x.2.1) L))

/-- A loop with length in [a,b] off the window. -/
def Off (a b : ℝ) (x : S09.FiniteSample) : Prop := ∃ L : SourceLoop x, S03.scaleWindow a b x.1 (S03.bluePerimeter (ST1.representative x.2.1) L) ∧
  ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative x.2.1) L) (S03.redPerimeter (ST1.representative x.2.1) L)

theorem mapSum_measurable : Measurable mapSum := by
  refine P191.measurable_sigma_out _ fun n => ?_
  exact P191.measurable_class (n := n) fun M => ∑ L : ST1.Interface (ST1.representative M).1.val (ST1.representative M).2,
    ENNReal.ofReal (P1836.heft (scaleAt n) (S03.bluePerimeter (ST1.representative M) L) (S03.redPerimeter (ST1.representative M) L))

theorem off_measurable (a b : ℝ) : MeasurableSet {x | Off a b x} := by
  have hm : Measurable (Off a b) := by
    refine P191.measurable_sigma_out _ fun n => ?_
    exact P191.measurable_class (n := n) fun M => ∃ L : ST1.Interface (ST1.representative M).1.val (ST1.representative M).2,
      S03.scaleWindow a b n (S03.bluePerimeter (ST1.representative M) L) ∧
        ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative M) L) (S03.redPerimeter (ST1.representative M) L)
  exact hm (t := {p | p}) trivial

/-- **The mass in units is a mean over the maps.** -/
theorem mass_eq (k : ℕ) : normal k (unitScale k) / unitWeight k = ∫⁻ x, mapSum x ∂finiteSphereLaw k := by
  have hw := P505.palmWeight_measurable (unitScale k)
  have hm := P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  let G : ST1.Sample (ST4.size k) → ℝ≥0∞ := fun t => ∑ d, flagWeight (unitScale k) k t.1 d
  have mG : Measurable G := P191.measurable_class (n := ST4.size k) fun M => ∑ d, flagWeight (unitScale k) k M d
  have hs : IsProbabilityMeasure seedsLaw := inferInstance
  have hp : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P191.sampleMeasure_probability _
  have hf : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  have e1 : normal k (unitScale k) = ∫⁻ t, G t ∂ST1.sampleMeasure (ST4.size k) := by
    unfold normal
    rw [lintegral_map hw hm]
    refine (lintegral_prod _ (hw.comp hm).aemeasurable).trans ?_
    have e2 : ∀ s : FiniteSample k, ∫⁻ d, palmWeight (unitScale k) ⟨k, (s, d)⟩ ∂(Measure.count : Measure (ST1.Flag (ST4.size k))) = G s.1 := fun s => by
      rw [lintegral_count, tsum_fintype]; rfl
    refine (lintegral_congr e2).trans ?_
    unfold finiteLaw
    refine (lintegral_prod _ (mG.comp measurable_fst).aemeasurable).trans (lintegral_congr fun t => ?_)
    refine (lintegral_const (G t)).trans ?_
    rw [measure_univ, mul_one]
  have e3 : ∀ t, G t * (unitWeight k)⁻¹ = mapSum ⟨ST4.size k, t⟩ := fun t => by
    have e4 : G t = ∑ L : ST1.Interface (ST1.representative t.1).1.val (ST1.representative t.1).2, loopSum k (unitScale k) t.1 L := by
      change ∑ d, _ = _
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun d => loopAt (ST1.representative t.1) d)]
      exact Finset.sum_congr rfl fun L _ => Finset.sum_filter _ _
    rw [e4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← div_eq_mul_inv, loop_units]; rfl
  rw [e1, div_eq_mul_inv, ← lintegral_mul_const _ mG]
  refine (lintegral_congr e3).trans ?_
  exact (lintegral_map mapSum_measurable (P191.measurable_sigma_in (E := fun n => ST1.Sample n) (ST4.size k))).symm

/-- **Loops off the window are rare.** -/
theorem off_small {a b : ℝ} (ha : 0 < a) (hab : a < b) : Tendsto (fun k => finiteSphereLaw k {x | Off a b x}) atTop (𝓝 0) := by
  have h0 := (P660.ring_conc.2.2.2.1 a b ha hab).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => bot_le) ?_
  have hB := (P70.B_tendsto.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0
  filter_upwards [hB] with k hk
  have hk : 0 < S03.B (k + 1) := hk
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  refine (Measure.map_apply (P191.measurable_sigma_in (E := fun n => ST1.Sample n) n) (off_measurable a b)).trans_le ?_
  have e0 : ST1.sampleMeasure n (Sigma.mk (β := fun n => ST1.Sample n) n ⁻¹' {x | Off a b x}) = ST1.FiniteModel.finiteModelMeasure n {M | ∃ L :
      ST1.Interface (ST1.representative M).1.val (ST1.representative M).2, S03.scaleWindow a b n (S03.bluePerimeter (ST1.representative M) L) ∧
        ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative M) L) (S03.redPerimeter (ST1.representative M) L)} := by
    rw [← P266.sampleMeasure_fst n, Measure.map_apply (P191.measurable_class (n := n) fun M => M) MeasurableSpace.measurableSet_top]
    rfl
  rw [e0]
  have h1 : {M : ST1.F n | ∃ L : ST1.Interface (ST1.representative M).1.val (ST1.representative M).2, S03.scaleWindow a b n (S03.bluePerimeter (ST1.representative M) L) ∧
        ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative M) L) (S03.redPerimeter (ST1.representative M) L)} ⊆
      ⋃ q : ℕ, ⋃ l : ℕ, {M | (S03.scaleWindow a b n q ∧ ¬ S03.centralWindow q l) ∧ 0 < S03.loopTypeCount q l M} := by
    rintro M ⟨L, h2⟩
    simp only [mem_iUnion]
    exact ⟨_, _, h2, Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun q => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun l => ?_)))
  by_cases h : S03.scaleWindow a b n q ∧ ¬ S03.centralWindow q l
  · have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h2 | h2
      · exfalso
        have h3 := h.1.1
        rw [h2] at h3
        simp at h3
        linarith
      · exact h2
    rw [ite_eq_left (show S03.scaleWindow a b (k + 1) q ∧ ¬ S03.centralWindow q l from h)]
    exact (measure_mono fun M hM => hM.2).trans (P1835.type_measure n (by omega))
  · have : {M : ST1.F n | (S03.scaleWindow a b n q ∧ ¬ S03.centralWindow q l) ∧ 0 < S03.loopTypeCount q l M} = ∅ := by
      ext M; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h2 => h h2.1
    rw [this, measure_empty]; exact bot_le

/-- **Partners in the maps of a converging sequence**, with their perimeters. -/
theorem partners_gen {x : ℕ → S09.FiniteSample} {y : SphereSample} {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere} (hF : FullLoopComparison x y H)
    (hD : y.1.2.IsSimpleDisjoint) : ∃ c : ∀ j, Occurrence y.1.2 → SourceLoop (x j), (∀ k l, k ≠ l → ∀ᶠ j in atTop, c j k ≠ c j l) ∧
      ∀ k, Tendsto (fun j => (S03.bluePerimeter (ST1.representative (x j).2.1) (c j k) : ℝ) / S03.B (x j).1) atTop (𝓝 (intrinsicLength y.1.1 (occurrenceLoop k))) ∧
        Tendsto (fun j => (S03.redPerimeter (ST1.representative (x j).2.1) (c j k) : ℝ) / S03.B (x j).1) atTop (𝓝 (intrinsicLength y.1.1 (occurrenceLoop k))) := by
  obtain ⟨η, hη, hm⟩ := hF
  have : ∀ n, Nonempty (SourceLoop (x n)) := fun n => ⟨loopAt (ST1.representative (x n).2.1) (⟨⟨0, by have := (x n).1.pos; omega⟩, false⟩, false)⟩
  have hM : P1828.Matched (I := fun j => SourceLoop (x j)) (fun j L => loopOf (η j L)) (occurrenceLoop : Occurrence y.1.2 → Loop) :=
    fun ε hε => (hm ε hε).mono fun j ⟨A, B, e, h1, h2, h3⟩ => ⟨A, B, e, fun i => (h1 i).1, h2, h3⟩
  obtain ⟨c, hc, -⟩ := P1828.picks hM (fun k => k.val.1.property) (fun k l e => (loop_inj hD).1 e) (ST3.finite_large_occurrences y.1.2)
  refine ⟨c, fun k l hkl => ?_, fun k => ?_⟩
  · exact ((hc k).prodMk_nhds (hc l)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (occurrenceLoop k, occurrenceLoop l) ∈ (diagonal Loop)ᶜ from fun e => hkl ((loop_inj hD).1 e))) |>.mono
        fun j h1 e => h1 (by change loopOf _ = loopOf _; rw [e])
  have key : ∀ ε > 0, ∀ᶠ j in atTop,
      |(S03.bluePerimeter (ST1.representative (x j).2.1) (c j k) : ℝ) / S03.B (x j).1 - intrinsicLength y.1.1 (occurrenceLoop k)| < ε ∧
      |(S03.redPerimeter (ST1.representative (x j).2.1) (c j k) : ℝ) / S03.B (x j).1 - intrinsicLength y.1.1 (occurrenceLoop k)| < ε := by
    intro ε hε
    obtain ⟨ρ, hρ, hiso⟩ := isolated hD k
    have d0 : 0 < (occurrenceLoop k).diameter := k.val.1.property
    set τ := min ε (min (ρ / 2) ((occurrenceLoop k).diameter / 4)) with hτ
    have τ0 : 0 < τ := lt_min hε (lt_min (half_pos hρ) (by positivity))
    have τ1 : τ ≤ ε := min_le_left _ _
    have τ2 : τ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have τ3 : τ ≤ (occurrenceLoop k).diameter / 4 := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hm τ τ0, (hc k).eventually (Metric.ball_mem_nhds _ τ0)] with j ⟨A, B, e, h1, h2, _⟩ h4
    have h4 : dist (loopOf (η j (c j k))) (occurrenceLoop k) < τ := h4
    have hA : c j k ∈ A := by
      by_contra hn
      have h5 := h2 _ hn
      have h6 := (abs_lt.1 (P1828.diam_near _ _ h4)).1
      linarith
    obtain ⟨h5, h6, h7⟩ := h1 ⟨c j k, hA⟩
    have h5 : dist (loopOf (η j (c j k))) (occurrenceLoop (e ⟨c j k, hA⟩).val) < τ := h5
    have h8 : (e ⟨c j k, hA⟩).val = k := hiso _ (by
      have := dist_triangle_left (occurrenceLoop (e ⟨c j k, hA⟩).val) (occurrenceLoop k) (loopOf (η j (c j k)))
      linarith)
    rw [h8] at h6 h7
    exact ⟨h6.trans_le τ1, h7.trans_le τ1⟩
  constructor
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun j hj => by rw [Real.dist_eq]; exact hj.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun j hj => by rw [Real.dist_eq]; exact hj.2

/-- **The lower limit of the sums along a converging sequence of maps.** -/
theorem sum_lower {ℓ : ST2.State × Loop → ℝ} {x : ℕ → S09.FiniteSample} {y : SphereSample} {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere} (hF : FullLoopComparison x y H)
    (hD : y.1.2.IsSimpleDisjoint) (hn : Tendsto (fun j => ((x j).1 : ℕ)) atTop atTop)
    (hl : ∀ k : Occurrence y.1.2, 0 < ℓ (y.1.1, occurrenceLoop k) ∧ ℓ (y.1.1, occurrenceLoop k) = intrinsicLength y.1.1 (occurrenceLoop k))
    (hoff : ∀ m : ℕ, ∀ᶠ j in atTop, ¬ Off (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) (x j)) :
    ∫⁻ l, lengthWeight (ℓ (y.1.1, l)) ∂loopCounting y.1.2 ≤ liminf (fun j => mapSum (x j)) atTop := by
  obtain ⟨c, hc, hper⟩ := partners_gen hF hD
  have hB := P70.B_tendsto.comp hn
  have hsc : ∀ᶠ j in atTop, scaleAt (x j).1 = S03.B (x j).1 := (hB.eventually_ge_atTop 2).mono fun j hj => max_eq_right hj
  have hS : Tendsto (fun j => scaleAt (x j).1) atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hB
  have key : ∀ k : Occurrence y.1.2, Tendsto (fun j => ENNReal.ofReal (P1836.heft (scaleAt (x j).1) (S03.bluePerimeter (ST1.representative (x j).2.1) (c j k))
      (S03.redPerimeter (ST1.representative (x j).2.1) (c j k)))) atTop (𝓝 (lengthWeight (ℓ (y.1.1, occurrenceLoop k)))) := fun k => by
    obtain ⟨l0, l1⟩ := hl k
    obtain ⟨h1, h2⟩ := hper k
    rw [← l1] at h1 h2
    set s := ℓ (y.1.1, occurrenceLoop k)
    obtain ⟨m, hm⟩ := exists_nat_gt (max s (1 / s))
    have m1 : s < (m : ℝ) + 2 := by linarith [(le_max_left s (1 / s)).trans_lt hm]
    have m2 : 1 / ((m : ℝ) + 2) < s := by
      have h3 : 1 / s < (m : ℝ) + 2 := by linarith [(le_max_right s (1 / s)).trans_lt hm]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ l0] at h3
      linarith
    have hw : ∀ᶠ j in atTop, S03.centralWindow (S03.bluePerimeter (ST1.representative (x j).2.1) (c j k)) (S03.redPerimeter (ST1.representative (x j).2.1) (c j k)) := by
      filter_upwards [hoff m, h1.eventually (Ioo_mem_nhds m2 m1)] with j h3 h4
      by_contra hc
      exact h3 ⟨c j k, ⟨h4.1.le, h4.2.le⟩, hc⟩
    have h1' := h1.congr' (hsc.mono fun j hj => by rw [← hj])
    have h2' := h2.congr' (hsc.mono fun j hj => by rw [← hj])
    exact ENNReal.tendsto_ofReal (P1836.heft_limit hS l0 h1' h2' hw)
  have hs : ∀ F : Finset (Occurrence y.1.2), ∑ k ∈ F, lengthWeight (ℓ (y.1.1, occurrenceLoop k)) ≤ liminf (fun j => mapSum (x j)) atTop := fun F => by
    rw [← (tendsto_finsetSum F fun k _ => key k).liminf_eq]
    refine liminf_le_liminf ?_
    have inj : ∀ᶠ j in atTop, ∀ k ∈ F, ∀ l ∈ F, k ≠ l → c j k ≠ c j l :=
      (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
        by_cases hkl : k = l
        · exact Eventually.of_forall fun _ h => (h hkl).elim
        · exact (hc k l hkl).mono fun _ h _ => h
    filter_upwards [inj] with j hj
    rw [← Finset.sum_image (s := F) (g := c j) (f := fun L : SourceLoop (x j) => ENNReal.ofReal (P1836.heft (scaleAt (x j).1)
      (S03.bluePerimeter (ST1.representative (x j).2.1) L) (S03.redPerimeter (ST1.representative (x j).2.1) L)))
      fun k hk l hl e => by_contra fun hn => hj k hk l hl hn e]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold loopCounting
  rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  simp only [lintegral_dirac]
  exact hs F

end CriticalFK.P1911
