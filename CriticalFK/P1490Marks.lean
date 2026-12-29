import CriticalFK.P514Marks
import CriticalFK.P659Factor
import CriticalFK.P505

/-! P1490, sixth part: given the map and the start, the two end marks are on opposite sides of the
marked loop with probability at least `low`, a function of the two volumes. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1490
open I01 S03

/-- The sample with given map, start and marks. -/
def sam (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))
    (m : ST1.MarkTriple (ST1.representative M).1.val) : PalmSample := ⟨k, (⟨M, m⟩, fun _ => 0), t⟩

/-- A function of the map and the start only. -/
def free (j : ∀ k, ST1.F (ST4.size k) → ST1.Flag (ST4.size k) → ℝ≥0∞) (x : PalmSample) : ℝ≥0∞ :=
  j x.1 x.2.1.1.1 x.2.2

theorem free_measurable (j) : Measurable (free j) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  exact (measurable_of_countable fun M : ST1.F (ST4.size k) => j k M t).comp
    ((P659.sample_class_measurable _).comp measurable_fst)

theorem sample_integral {k : ℕ} {g : ST1.Sample (ST4.size k) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂ST1.sampleMeasure (ST4.size k) = ∑ M : ST1.F (ST4.size k),
      ((ST1.FiniteModel.classWeight M : ℝ≥0∞) / ST1.FiniteModel.partitionFunction (ST4.size k)) *
        ∫⁻ m, g ⟨M, m⟩ ∂ST1.markMeasure (ST1.representative M).1.val := by
  unfold ST1.sampleMeasure
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [lintegral_smul_measure, lintegral_map hg (P266.measurable_sigmaMk M), smul_eq_mul]

theorem palm_integral {f : PalmSample → ℝ≥0∞} (hf : Measurable f) (hc : P659.SeedConstant f) :
    ∫⁻ x, f x ∂palmSource = ∑' k, ∑ t : ST1.Flag (ST4.size k), ∑ M : ST1.F (ST4.size k),
      ((ST1.FiniteModel.classWeight M : ℝ≥0∞) / ST1.FiniteModel.partitionFunction (ST4.size k)) *
        ∫⁻ m, f (sam k M t m) ∂ST1.markMeasure (ST1.representative M).1.val := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  rw [palmSource, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => f ⟨k, z⟩ :=
    hf.comp (P191.measurable_sigma_in k)
  rw [lintegral_map hf (P191.measurable_sigma_in k), lintegral_prod_symm _ hk.aemeasurable,
    lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : Measurable fun y : FiniteSample k => f ⟨k, y, t⟩ := hk.comp (measurable_id.prodMk measurable_const)
  have h0 : Measurable fun y : ST1.Sample (ST4.size k) => f ⟨k, (y, fun _ => 0), t⟩ :=
    ht.comp (measurable_id.prodMk measurable_const)
  change ∫⁻ y, f ⟨k, y, t⟩ ∂finiteLaw k = _
  rw [finiteLaw, lintegral_prod _ ht.aemeasurable]
  simp_rw [hc k _ t]
  simp only [lintegral_const, measure_univ, mul_one]
  exact sample_integral h0

theorem opposite_ge {j l : ∀ k, ST1.F (ST4.size k) → ST1.Flag (ST4.size k) → ℝ≥0∞}
    (h : ∀ k M t, j k M t ≠ 0 →
      l k M t ≤ ST1.markMeasure (ST1.representative M).1.val {m | OppositeEnds (sam k M t m)}) :
    ∫⁻ x, free l x * free j x ∂palmSource ≤ ∫⁻ x, if OppositeEnds x then free j x else 0 ∂palmSource := by
  have h1 : Measurable fun x => free l x * free j x := (free_measurable l).mul (free_measurable j)
  have h2 : Measurable fun x => if OppositeEnds x then free j x else 0 :=
    Measurable.ite P514.oppositeEnds_measurableSet (free_measurable j) measurable_const
  rw [palm_integral h1 (fun k y t u => rfl), palm_integral h2 (fun k y t u => rfl)]
  refine ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun M _ => ?_
  refine mul_le_mul_right ?_ _
  have hS : MeasurableSet {m | OppositeEnds (sam k M t m)} := by
    have a : Measurable (sam k M t) := (P191.measurable_sigma_in k).comp
      (((P266.measurable_sigmaMk M).prodMk measurable_const).prodMk measurable_const)
    exact a P514.oppositeEnds_measurableSet
  have e : ∀ m, (if OppositeEnds (sam k M t m) then free j (sam k M t m) else 0) =
      {m | OppositeEnds (sam k M t m)}.indicator (fun _ => j k M t) m := fun m => rfl
  have e' : ∀ m, free l (sam k M t m) * free j (sam k M t m) = l k M t * j k M t := fun m => rfl
  simp only [e, e']
  rw [lintegral_indicator_const hS, lintegral_const, measure_univ, mul_one, mul_comm]
  by_cases h0 : j k M t = 0
  · rw [h0, zero_mul]; exact bot_le
  · exact mul_le_mul_right (h k M t h0) _

/-- Two marks separate a set of area `a` with probability at least `a (1-a)`. -/
theorem marks_prob {n : ℕ+} (M : ST1.Decorated n) {B : Set (ST1.FlagSphere M.1.val)}
    (hB : MeasurableSet B) {x y : ℝ} (hx : x ≤ (ST1.area M.1.val B).toReal) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 - (ST1.area M.1.val B).toReal) :
    ENNReal.ofReal (x * y) ≤ ST1.markMeasure M.1.val {m | m.val 0 ∈ B ∧ m.val 2 ∉ B} := by
  have hP : IsProbabilityMeasure (ST1.area M.1.val) := inferInstance
  have hS : MeasurableSet {p : Fin 3 → ST1.FlagSphere M.1.val | p 0 ∈ B ∧ p 2 ∉ B} :=
    (hB.preimage (measurable_pi_apply 0)).inter (hB.preimage (measurable_pi_apply 2)).compl
  have e : ST1.markMeasure M.1.val {m | m.val 0 ∈ B ∧ m.val 2 ∉ B} =
      ST1.markProduct M.1.val {p | p 0 ∈ B ∧ p 2 ∉ B} := by
    rw [← P266.markMeasure_map, Measure.map_apply measurable_subtype_coe hS]
    rfl
  have hb : {p : Fin 3 → ST1.FlagSphere M.1.val | p 0 ∈ B ∧ p 2 ∉ B} =
      Set.pi univ ![B, univ, Bᶜ] := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ]
  have hc : (ST1.area M.1.val Bᶜ).toReal = 1 - (ST1.area M.1.val B).toReal := by
    have := probReal_compl_eq_one_sub (μ := ST1.area M.1.val) hB
    exact this
  have e2 : ST1.markProduct M.1.val (Set.pi univ ![B, univ, Bᶜ]) =
      ST1.area M.1.val B * ST1.area M.1.val Bᶜ := by
    rw [ST1.markProduct, Measure.pi_pi]
    simp [Fin.prod_univ_succ]
  rw [e, hb, e2, ← ENNReal.ofReal_toReal (measure_ne_top (ST1.area M.1.val) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (ST1.area M.1.val) Bᶜ),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul hx hy hy0 ENNReal.toReal_nonneg)

/-- Lower bound for the probability of the separation, as a function of the code. -/
def low (c : P191.CutCode) : ℝ≥0∞ :=
  ENNReal.ofReal ((diskVolume c.2.2.1 : ℝ) * diskVolume c.2.2.2 /
    (diskVolume c.2.2.1 + diskVolume c.2.2.2 + (c.1.1 + c.1.2 : ℕ)) ^ 2)

theorem low_le {P : ℝ} {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (m)
    (h : palmWeight P (sam k M t m) ≠ 0) : low (P659.readCode (sam k M t m)) ≤
      ST1.markMeasure (ST1.representative M).1.val {m | OppositeEnds (sam k M t m)} := by
  have ht : U3_tutte := P70.U3_tutte_of
  have hb : t.2 = false := (P659.weight_support h).1
  obtain ⟨q, hq⟩ := P85.selected_exists P505.ring_law (m := markedLoop (sam k M t m)) hb rfl rfl
  have hc := P85.selected_spec hq
  rw [P659.readCode_of_selected hq]
  have hcut := (P84.ringCut_iff' ht M t hb _ _ _).mp hc
  have hn := (P84.cut_counts ht hcut).1
  obtain ⟨h1, h2⟩ := P84.cut_area ht _ _ _ _ hb hc
  set B := blueSide (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val
    (ST1.representative M).2).connectedComponentMk t) with hBdef
  have hB : MeasurableSet B := (P84.area_clause _ _).1
  have hN : (0:ℝ) < 2 * (ST4.size k : ℕ) := by
    have : 0 < (ST4.size k : ℕ) := (ST4.size k).pos
    positivity
  set V : ℕ := diskVolume q.2.1
  set W : ℕ := diskVolume q.2.2
  set R : ℕ := palmBlue (sam k M t m) + palmRed (sam k M t m)
  have hn' : (V : ℝ) + W + R = 2 * (ST4.size k : ℕ) := by exact_mod_cast hn
  change 0 ≤ (ST1.area (ST1.representative M).1.val B).toReal - (V:ℝ) / (2 * (ST4.size k : ℕ)) at h1
  change (ST1.area (ST1.representative M).1.val B).toReal - (V:ℝ) / (2 * (ST4.size k : ℕ)) ≤
    (R:ℝ) / (2 * (ST4.size k : ℕ)) at h2
  have h3 := marks_prob (ST1.representative M) hB (x := (V:ℝ) / (2 * (ST4.size k : ℕ)))
    (y := (W:ℝ) / (2 * (ST4.size k : ℕ))) (by linarith) (by positivity) (by
      have : (V:ℝ) / (2 * (ST4.size k : ℕ)) + (W:ℝ) / (2 * (ST4.size k : ℕ)) +
          (R:ℝ) / (2 * (ST4.size k : ℕ)) = 1 := by
        rw [← add_div, ← add_div, hn', div_self hN.ne']
      linarith)
  refine le_trans (le_of_eq ?_) (h3.trans (measure_mono fun m' hm' => Or.inl hm'))
  unfold low
  congr 1
  change (V:ℝ) * W / (V + W + (R:ℕ)) ^ 2 = _
  rw [hn', div_mul_div_comm, sq]

/-- **The ordinary weight dominates the code intensity times `low`.** -/
theorem ordinary_ge (Q : ℝ) (F : P191.CutCode → ℝ≥0∞) :
    ∫⁻ c, low c * F c ∂P659.codeIntensity Q ≤
      ∫⁻ x, ordinaryWeight Q x * F (P659.readCode x) ∂palmSource := by
  have h1 : ∫⁻ c, low c * F c ∂P659.codeIntensity Q =
      ∫⁻ x, low (P659.readCode x) * (palmWeight Q x * F (P659.readCode x)) ∂palmSource := by
    rw [← P659.weighted_readCode P505.ring_law, lintegral_map .of_discrete P659.readCode_measurable,
      lintegral_withDensity_eq_lintegral_mul _ (P659.palmWeight_measurable Q)
        (show Measurable fun x => low (P659.readCode x) * F (P659.readCode x) from
          (Measurable.of_discrete (f := fun c => low c * F c)).comp P659.readCode_measurable)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    ring
  rw [h1]
  let j : ∀ k, ST1.F (ST4.size k) → ST1.Flag (ST4.size k) → ℝ≥0∞ := fun k M t =>
    palmWeight Q (sam k M t (ST1.cornerMarks _)) * F (P659.readCode (sam k M t (ST1.cornerMarks _)))
  let l : ∀ k, ST1.F (ST4.size k) → ST1.Flag (ST4.size k) → ℝ≥0∞ := fun k M t =>
    low (P659.readCode (sam k M t (ST1.cornerMarks _)))
  have h2 := opposite_ge (j := j) (l := l) fun k M t h0 => low_le _ (left_ne_zero_of_mul h0)
  refine le_trans (le_of_eq (lintegral_congr fun x => rfl)) (h2.trans (le_of_eq (lintegral_congr fun x => ?_)))
  unfold ordinaryWeight
  split_ifs
  · rfl
  · rw [zero_mul]

end CriticalFK.P1490

#print axioms CriticalFK.P1490.ordinary_ge
