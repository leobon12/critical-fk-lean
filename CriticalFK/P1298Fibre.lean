import CriticalFK.P1298Weak
import CriticalFK.P1117Final
import CriticalFK.P1297Endpoints
import CriticalFK.P442Factors
import CriticalFK.P161
import CriticalFK.P73Proofs

/-! On supported blocks the nuisance stage has positive finite mass, so the cemetery is not used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

theorem raw_law : S08.E5_1 := P161.E5_1_of P73.E3_3_of

theorem localDiscrepancy_off (c : FiniteChartCode) (b : Fin c.blocks) (a : BlockAtom c b)
    (j : Fin c.key.schema.chunks) (hj : j ∉ c.localChunks b) :
    localDiscrepancy (compiledLayout c b) a.1.1 j = 0 := by
  unfold localDiscrepancy
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ?_
  rw [← h, ← P1117.mem_chunks]
  exact List.getElem_mem _

/-- Splitting the lattice and absorbing remote columns solves the completion equations. -/
theorem completion_nonempty (c : FiniteChartCode) (hc : c.Separable) (a : BlockAtoms c)
    (ha : a ∈ supported c) (e : F07.IntVec c.key.schema.chunks)
    (he : ∀ j, c.chunkRetained j → e j = 0) : (completionFiber c a e).Nonempty := by
  let p := (compiledProgram c).compile
  let d : F07.IntVec c.key.schema.chunks :=
    fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j
  have hv : (fun b => (a b).1.2 - (p.C d b + p.c b)) ∈ LinearMap.range p.M := by
    rw [hc.2.1]
    intro b _
    change (a b).1.2 - (p.C d b + p.c b) ∈ p.lattice b
    have h1 := (ha b).1
    have h2 := P1117.columns_absorbed hc b
      (d - localDiscrepancy (compiledLayout c b) (a b).1.1) (by
        intro j hj
        have hr : c.chunkRetained j := ⟨b, (P1117.mem_chunks b j).2 hj⟩
        simp only [Pi.sub_apply, d, he j hr, zero_add]
        rw [Finset.sum_eq_single b, sub_self]
        · intro b' _ hb
          exact localDiscrepancy_off c b' (a b') j fun hj' => hb (P1117.chunk_owner hc hj' hj)
        · simp)
    have h3 : (a b).1.2 - (p.C d b + p.c b) =
        ((a b).1.2 - (p.C (localDiscrepancy (compiledLayout c b) (a b).1.1) b + p.c b)) -
          p.C (d - localDiscrepancy (compiledLayout c b) (a b).1.1) b := by
      rw [map_sub, Pi.sub_apply]; abel
    rw [h3]
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨Y, hY⟩ := hv
  refine ⟨Y, fun b => ?_⟩
  change (compiledProgram c).eval Y d b = _
  rw [P1117.eval_eq, add_assoc]
  have := congrFun hY b
  change p.M Y b = _ at this
  change p.M Y b + (p.C d b + p.c b) = _
  rw [this, sub_add_cancel]

theorem exists_of_tsum_ne {A : Type*} (f : A → ℝ≥0∞) (h : ∑' a, f a ≠ 0) : ∃ a, f a ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (ENNReal.tsum_eq_zero.2 hn)

/-- Every integer endpoint is reached by a nonempty word of positive raw weight. -/
theorem word_exists (z : S12.IntegerEndpoint) : ∃ w : List S08.RawMove,
    w.length ≠ 0 ∧ wordEndpoint w = z ∧ P1297.rawWordWeight w ≠ 0 := by
  obtain ⟨P₀, h⟩ := (P442.L7_8_endpoints_of P73.E3_3_of).2 1 2 one_pos (by norm_num)
    (Metric.closedBall 0 1) (isCompact_closedBall _ _)
  let P : ℝ := max (max P₀ 2) (max |(z.1:ℝ)| |(z.2:ℝ)| + 1)
  have hP2 : 2 ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have hP0 : 0 < P := by linarith
  have h1 := h P ((le_max_left _ _).trans (le_max_left _ _)) (by linarith) 1
    (by norm_num) z (by
      have hz1 : |(z.1:ℝ)| ≤ P := ((le_max_left _ _).trans (by linarith)).trans (le_max_right _ _)
      have hz2 : |(z.2:ℝ)| ≤ P := ((le_max_right _ _).trans (by linarith)).trans (le_max_right _ _)
      rw [mem_closedBall_zero_iff, S12.scaledEndpoint, Prod.norm_def]
      refine max_le ?_ ?_ <;>
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos hP0, div_le_one hP0]
        assumption)
  rw [← P1297.rawWords_endpoint_sum raw_law] at h1
  obtain ⟨w, hw⟩ := exists_of_tsum_ne _ h1.ne'
  have hw' : w.length = S12.stepCount P 1 ∧ wordEndpoint w = z := by
    by_contra hn; exact hw (ite_eq_right hn)
  rw [ite_eq_left hw'] at hw
  refine ⟨w, ?_, hw'.2, hw⟩
  rw [hw'.1, S12.stepCount, mul_one]
  have ht : (1:ℝ) ≤ F05.peelingTime P := by
    have h2 : 0 < Real.log P := Real.log_pos (by linarith)
    have h3 := Real.log_le_self hP0.le
    unfold F05.peelingTime
    rw [le_div_iff₀ h2, one_mul]
    have h4 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  exact (Nat.floor_pos.2 ht).ne'

/-- The nuisance stage has positive mass on supported blocks. -/
theorem nuisance_pos (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (a : BlockAtoms c)
    (ha : a ∈ supported c) : ∃ n, nuisanceMass c P a n ≠ 0 := by
  obtain ⟨Y, hY⟩ := completion_nonempty c hc a ha 0 fun _ _ => rfl
  choose w hw1 hw2 hw3 using fun i : Fin c.key.schema.sweeps =>
    word_exists (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))
  refine ⟨(0, Y, fun i => if c.sweepRetained i.val then [] else w i), ?_⟩
  unfold nuisanceMass
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact (h2 rfl).elim
    · simp
  · simp only [S13.fiberMass, hY, ite_true, S13.gaussianWeight]
    simp [Real.exp_pos]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases hi : c.sweepRetained i.val
    · simp [hi]
    · simp only [hi, ite_false, hw2 i, ite_true]
      refine mul_ne_zero ?_ (hw3 i)
      simp [S13.positiveCountMass, hw1 i, Real.exp_pos]

/-- Almost every nuisance draw has positive mass. -/
theorem nuisance_ae (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) :
    ∀ᵐ n ∂nuisanceLaw c P a, nuisanceMass c P a n ≠ 0 := by
  obtain ⟨n, hn⟩ := nuisance_pos c hc P a ha
  have h1 := P562.nuisanceMass_total_lt_top raw_law c P hP a
  have h0 : S13.atomicLaw (nuisanceMass c P a) univ ≠ 0 := by
    rw [P309.atomicLaw_univ]
    exact fun h => hn (ENNReal.tsum_eq_zero.1 h n)
  have h : nuisanceLaw c P a = (S13.atomicLaw (nuisanceMass c P a) univ)⁻¹ •
      S13.atomicLaw (nuisanceMass c P a) := by
    unfold nuisanceLaw S13.normalizeOr
    exact ite_eq_right (not_or.2 ⟨h0, h1.ne⟩)
  have hz : S13.atomicLaw (nuisanceMass c P a) {n | nuisanceMass c P a n = 0} = 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine ENNReal.tsum_eq_zero.2 fun k => ?_
    by_cases hk : nuisanceMass c P a k = 0
    · simp [hk]
    · rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      simp [hk]
  rw [h, ae_iff, Measure.smul_apply]
  simp only [not_not, hz, smul_zero]

/-- Almost every raw key: supported blocks and first-scale integers on the exact fibre. -/
theorem key_ae (c : FiniteChartCode) (hc : c.Separable) (hs : BlocksSupported c) (P : ℝ)
    (hP : 1 < P) : ∀ᵐ k ∂completedReferenceLaw c P,
      k.1 ∈ supported c ∧ k.2.2.1 ∈ completionFiber c k.1 k.2.1 := by
  have := fun b => blockLaw_probability c b P
  have := P562.nuisanceKernel_markov c P
  rw [completedReferenceLaw]
  refine Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet ?_
  have h1 : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c := hs P hP
  filter_upwards [h1] with a ha
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  filter_upwards [nuisance_ae c hc P hP a ha] with n hn
  refine ⟨ha, ?_⟩
  by_contra h
  exact hn (by simp [nuisanceMass, S13.fiberMass, h])

end CriticalFK.P1298
