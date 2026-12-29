import CriticalFK.P1506Walk
import CriticalFK.P1506Sum
import CriticalFK.P1505

/-! `P1331.Gap2`: compact containment of one nuisance sweep path at bounded durations. The row
density of the independent blocks removes the completion equations, hence the prescribed
endpoints; what remains is the unconditioned raw walk stopped at a bounded time. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1506
open I01 P1298 P1431

/-- Most blocks give little scaled mass to an event of words with small free count mass. -/
theorem event_blocks (c : FiniteChartCode) (hc : c.Separable) (i : FreeSweep c)
    (e θ : ℝ) (he : 0 < e) (hθ : 0 < θ) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ ∀ P ≥ P₀, 1 < P → ∀ E : Set (List S08.RawMove),
      (∑' w : List S08.RawMove, (if w ∈ E then
        S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0) ≤
          ENNReal.ofReal (δ * F05.peelingTime P)) →
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | ENNReal.ofReal θ ≤ eventTotal c P a i.1 E} ≤ ENNReal.ofReal (2 * e) := by
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := e / (A₀ + 1)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := P1505.row_density_of c hc δ' hδ'
  set A := meanConst c |C|
  have hA : 0 ≤ A := by simp only [A, meanConst]; positivity
  let δ := e * θ / (A + 1)
  have hδ : 0 < δ := by positivity
  have hAδ : A * δ ≤ e * θ := by
    have h2 : A * δ = A / (A + 1) * (e * θ) := by simp only [δ]; field_simp
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨δ, P₀, hδ, fun P hP₀ hP E hE => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have hmean := event_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) i δ hδ E hE
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal θ ≤ eventTotal c P a i.1 E}
  have hW : MeasurableSet W := (Set.to_countable _).measurableSet
  have h1 : μ (W ∩ longBlocks c δ' P) ≤ ENNReal.ofReal e := by
    rw [← Measure.restrict_apply hW]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 hθ).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hmean _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hθ]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hθ).2 hAδ)
  have h2 : μ (longBlocks c δ' P)ᶜ ≤ ENNReal.ofReal e := by
    refine (short_blocks c P hP δ' hδ').trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : sweepTotal c * (2 * Real.exp 1 * δ') = A₀ / (A₀ + 1) * e := by
      simp only [δ', A₀]; field_simp
    have h3 : A₀ / (A₀ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [h2]
    nlinarith
  change μ W ≤ _
  calc μ W ≤ μ (W ∩ longBlocks c δ' P ∪ (longBlocks c δ' P)ᶜ) := measure_mono fun a ha => by
        by_cases h : a ∈ longBlocks c δ' P
        · exact .inl ⟨ha, h⟩
        · exact .inr h
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = _ := by rw [← ENNReal.ofReal_add he.le he.le]; congr 1; ring

/-- An event of words in one nuisance sweep which is unlikely for the free raw walk at every
length is unlikely under the completed reference law. -/
theorem event_reference (hB : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω)
    (hex : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ E : ℕ → Set (List S08.RawMove),
      (∀ᶠ j in atTop, ∀ n, S08.rawWordLaw S03.cStar S03.f S03.gTilde n
        {w | List.ofFn w ∈ E j} ≤ ENNReal.ofReal η) →
      ∀ᶠ j in atTop, completedReferenceLaw c (p.scale j) {k | k.2.2.2 i ∈ E j} ≤ ε := by
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (5 * e) ≤ ε := by
    refine ⟨(min ε 1).toReal / 5, ?_, ?_⟩
    · have := ENNReal.toReal_pos (lt_min hε one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
      positivity
    · rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
        ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]
      exact min_le_left _ _
  obtain ⟨B, hrow⟩ := P1505.rows_tail hB p F L hex c (ENNReal.ofReal e) (ENNReal.ofReal_pos.2 he)
  obtain ⟨κ, P₀, hκ, hlow⟩ := P1505.lower_mass_of c hc B
  obtain ⟨δ, P₁, hδ, hev⟩ := event_blocks c hc ⟨i, hi⟩ e (e * κ) he (by positivity)
  have hdisc := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
    (ENNReal.ofReal e) (ENNReal.ofReal_pos.2 he)
  refine ⟨δ / (2 * Real.exp 2), by positivity, fun E hE => ?_⟩
  filter_upwards [hE, hrow, hdisc, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
    hP.eventually_ge_atTop P₁] with j h0 h1 h2 h3 h4 h5
  have hcount := event_count (one_lt_peeling h3).le (E j) h0
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.exp 2 ≠ 0)] at hcount
  let X : Set (BlockAtoms c) := {a | ¬ ∀ b i, |rowsOf c (p.scale j) a b i| ≤ B}
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (p.scale j) a}
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (e * κ) ≤ eventTotal c (p.scale j) a i (E j)}
  have h6 := P1505.reference_le c hc (p.scale j) h3 (fun n => n.2.2 i ∈ E j)
    (X ∪ D ∪ W) (ENNReal.ofReal e) (by
      intro a ha hq
      simp only [mem_union, not_or, X, D, W, mem_ofPred_eq, not_not, not_le] at hq
      exact P1505.conditional_le c hc _ h3 a ha _ κ e he
        (hlow _ h4 h3 a ha hq.1.1 hq.1.2.le) hq.2.le)
  calc _ ≤ _ := h6
    _ ≤ (ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal (2 * e)) + ENNReal.ofReal e :=
      add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add h1 h2)) (hev _ h5 h3 _ hcount))) le_rfl
    _ = ENNReal.ofReal (5 * e) := by
      rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) he.le]
      congr 1; ring
    _ ≤ ε := heε

/-- **Compact containment of a nuisance sweep path.** The lower bound a on the duration is not
used, and of the size bound only the duration part. -/
theorem Gap2_of (hB : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P1331.Gap2 := by
  intro Ω _ p F L hex c hc i hi a A _ _ ε hε
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨η, hη, h⟩ := event_reference hB p F L hex c hc i hi ε hε
  obtain ⟨K, hK, hKm⟩ := words_tight hP A (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  refine ⟨K, hK, ?_⟩
  have h1 := h (fun j => {w | (w.length : ℝ) / F05.peelingTime (p.scale j) ≤ A ∧
    stepWordPath (p.scale j) w ∉ K}) (by
      filter_upwards [hKm] with j hj n
      by_cases hn : (n : ℝ) / F05.peelingTime (p.scale j) ≤ A
      · exact (measure_mono fun w hw => hw.2).trans (hj n hn)
      · refine le_of_eq_of_le ?_ zero_le
        rw [← measure_empty (μ := S08.rawWordLaw S03.cStar S03.f S03.gTilde n)]
        congr 1
        ext w
        simp [hn])
  filter_upwards [h1] with j hj
  refine (measure_mono fun k hk => ?_).trans hj
  have e : keyWord c k i = k.2.2.2 i := by
    rw [P1331.keyWord_free c k i hi, dite_eq_left i.isLt]
  obtain ⟨-, h2, h3⟩ := hk
  have h2 := (le_max_left _ _).trans h2
  unfold P1331.sweepTime at h2
  unfold P1331.sweepPath at h3
  rw [e] at h2 h3
  exact ⟨h2, h3⟩

end CriticalFK.P1506
