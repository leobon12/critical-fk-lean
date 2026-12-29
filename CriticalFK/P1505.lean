import CriticalFK.P1505Tail
import CriticalFK.P1331Plan
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1430Density

/-! `P1331.Gap1`: tails of the duration and of the endpoints of one nuisance sweep. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1505
open I01 P1298 P1431

theorem lower_mass_of (c : FiniteChartCode) (hc : c.Separable) : LowerMass c :=
  lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc)

theorem row_density_of (c : FiniteChartCode) (hc : c.Separable) : RowDensity c :=
  P1430.Gap5_of P1427.Gap2_of c hc

/-- Most blocks give little scaled mass to large sweeps. -/
theorem tail_blocks (c : FiniteChartCode) (hc : c.Separable) (i : FreeSweep c)
    (e θ : ℝ) (he : 0 < e) (hθ : 0 < θ) :
    ∃ A P₀ : ℝ, 0 < A ∧ ∀ P ≥ P₀, 1 < P → (Measure.pi fun b => referenceBlockLaw c b P)
      {a | ENNReal.ofReal θ ≤ tailTotal c P a i.1 A} ≤ ENNReal.ofReal (2 * e) := by
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := e / (A₀ + 1)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := row_density_of c hc δ' hδ'
  have hlim : Tendsto (fun A : ℝ => tailConst c |C| * Real.exp (-A / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun A : ℝ => -A / 2) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (tailConst c |C|)
  obtain ⟨A, hA1, hA2⟩ := ((hlim.eventually_lt_const (show 0 < e * θ by positivity)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  refine ⟨A, P₀, by linarith, fun P hP₀ hP => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have hmean := tail_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) i A hA2
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal θ ≤ tailTotal c P a i.1 A}
  have hW : MeasurableSet W := (Set.to_countable _).measurableSet
  have h1 : μ (W ∩ longBlocks c δ' P) ≤ ENNReal.ofReal e := by
    rw [← Measure.restrict_apply hW]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 hθ).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hmean _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hθ]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hθ).2 hA1.le)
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

theorem sweepSize_eq (c : FiniteChartCode) (P : ℝ) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) (k : RawChartKey c) :
    P1331.sweepSize c P i k = wordSize P (k.2.2.2 i) := by
  unfold P1331.sweepSize P1331.sweepTime wordSize
  rw [P1331.keyWord_free c k i hi, dite_eq_left i.isLt]

/-- **Duration and endpoint tails of one nuisance sweep.** -/
theorem Gap1_of (hB : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P1331.Gap1 := by
  intro Ω _ p F L hex c hc i hi ε hε
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (5 * e) ≤ ε := by
    refine ⟨(min ε 1).toReal / 5, ?_, ?_⟩
    · have := ENNReal.toReal_pos (lt_min hε one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
      positivity
    · rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
        ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]
      exact min_le_left _ _
  obtain ⟨B, hrow⟩ := rows_tail hB p F L hex c (ENNReal.ofReal e) (ENNReal.ofReal_pos.2 he)
  obtain ⟨κ, P₀, hκ, hlow⟩ := lower_mass_of c hc B
  obtain ⟨A, P₁, hA, htail⟩ := tail_blocks c hc ⟨i, hi⟩ e (e * κ) he (by positivity)
  have hdisc := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
    (ENNReal.ofReal e) (ENNReal.ofReal_pos.2 he)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hrow, hdisc, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
    hP.eventually_ge_atTop P₁] with j h1 h2 h3 h4 h5
  let X : Set (BlockAtoms c) := {a | ¬ ∀ b i, |rowsOf c (p.scale j) a b i| ≤ B}
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (p.scale j) a}
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (e * κ) ≤ tailTotal c (p.scale j) a i A}
  have h6 := reference_le c hc (p.scale j) h3 (fun n => A < wordSize (p.scale j) (n.2.2 i))
    (X ∪ D ∪ W) (ENNReal.ofReal e) (by
      intro a ha hq
      simp only [mem_union, not_or, X, D, W, mem_ofPred_eq, not_not, not_le] at hq
      exact conditional_le c hc _ h3 a ha _ κ e he
        (hlow _ h4 h3 a ha hq.1.1 hq.1.2.le) hq.2.le)
  simp only [sweepSize_eq c _ i hi]
  calc _ ≤ _ := h6
    _ ≤ (ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal (2 * e)) + ENNReal.ofReal e :=
      add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add h1 h2)) (htail _ h5 h3))) le_rfl
    _ = ENNReal.ofReal (5 * e) := by
      rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) he.le]
      congr 1; ring
    _ ≤ ε := heε

end CriticalFK.P1505
