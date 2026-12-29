import CriticalFK.P488Paths
import CriticalFK.P149CornerLaw
import CriticalFK.P165Corner
import CriticalFK.P142Enumeration
import CriticalFK.P156Jumps

/-! P488: the end of the limit path: almost surely it approaches the corner; measurable events "the side sum stays
small from a given time on". -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open S07 (CornerPath)

lemma exists_right {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {U : Set ℝ} (hU : U ∈ 𝓝 (S07.perimeter v t)) :
    ∃ n, t < P142.D n ∧ (P142.D n : ℝ≥0∞) < v.1 ∧ S07.perimeter v (P142.D n) ∈ U := by
  have h1 : Tendsto (S07.perimeter v) (𝓝[≥] t) (𝓝 (S07.perimeter v t)) :=
    ((continuous_fst.add continuous_snd).tendsto _).comp (P156.right_tendsto v.2 t)
  have h2 : ∀ᶠ s in 𝓝[>] t, S07.perimeter v s ∈ U := (h1.eventually hU).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h3 : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ≥0∞) < v.1 :=
    mem_nhdsWithin_of_mem_nhds ((ENNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds ht))
  obtain ⟨u, hu, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h2.and h3)
  obtain ⟨n, h5, h6⟩ := P142.exists_D hu
  exact ⟨n, h5, (h4 ⟨h5, h6⟩).2, (h4 ⟨h5, h6⟩).1⟩

/-- The side sum is at most `c` from the time `h` on. -/
def Rest (c : ℝ) (h : ℝ≥0) (v : CornerPath) : Prop :=
  ∀ n, h ≤ P142.D n → (P142.D n : ℝ≥0∞) < v.1 → |S07.perimeter v (P142.D n)| ≤ c

lemma Rest.all {c : ℝ} {h : ℝ≥0} {v : CornerPath} (H : Rest c h v) {t : ℝ≥0} (ht : h ≤ t) (ht' : (t : ℝ≥0∞) < v.1) :
    |S07.perimeter v t| ≤ c := by
  by_contra hc
  obtain ⟨n, h1, h2, h3⟩ := exists_right ht' (U := {x | c < |x|})
    ((isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hc))
  exact absurd (H n (ht.trans h1.le) h2) (not_le.2 h3)

lemma measurable_perimeter (t : ℝ≥0) : Measurable fun v : CornerPath => S07.perimeter v t :=
  (P142.measurable_side .left t).add (P142.measurable_side .right t)

lemma measurableSet_alive (t : ℝ≥0) : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1} :=
  measurableSet_lt measurable_const measurable_fst

lemma measurableSet_rest (c : ℝ) (h : ℝ≥0) : MeasurableSet {v | Rest c h v} := by
  have e : {v | Rest c h v} = ⋂ n, ({v | ¬ h ≤ P142.D n} ∪ ({v : CornerPath | (P142.D n : ℝ≥0∞) < v.1}ᶜ ∪
      {v | |S07.perimeter v (P142.D n)| ≤ c})) := by
    ext v
    simp only [Rest, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact forall_congr' fun n => by tauto
  rw [e]
  exact .iInter fun n => (MeasurableSet.const _).union ((measurableSet_alive _).compl.union
    (measurableSet_le (measurable_perimeter _).abs measurable_const))

lemma exists_rest {v : CornerPath} (hv : Ends v) {c : ℝ} (hc : 0 < c) :
    ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ Rest c h v := by
  have h0 : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hv.1.ne' hv.2.1.ne
  have h1 : ∀ᶠ t : ℝ≥0 in 𝓝[<] v.1.toNNReal, |S07.perimeter v t| < c := by
    have := (hv.2.2.abs).eventually (gt_mem_nhds (by simpa using hc))
    exact this
  obtain ⟨u, hu, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 h1
  obtain ⟨w, h3, h4⟩ := exists_between (mem_Iio.1 hu)
  refine ⟨w, by rwa [← ENNReal.coe_toNNReal hv.2.1.ne, ENNReal.coe_lt_coe], fun n h5 h6 => ?_⟩
  rw [← ENNReal.coe_toNNReal hv.2.1.ne, ENNReal.coe_lt_coe] at h6
  exact (h2 ⟨h3.trans_le h5, h6⟩).le

/-- A measurable form of `Ends`. -/
def EndSet : Set CornerPath := {v | 0 < v.1} ∩ ({v | v.1 < ⊤} ∩
  ⋂ m : ℕ, ⋃ n, {v | (P142.D n : ℝ≥0∞) < v.1} ∩ {v | Rest (1 / ((m : ℝ) + 1)) (P142.D n) v})

lemma measurableSet_endSet : MeasurableSet EndSet :=
  (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_const).inter
    (.iInter fun _ => .iUnion fun _ => (measurableSet_alive _).inter (measurableSet_rest _ _)))

lemma ends_mem {v : CornerPath} (hv : Ends v) : v ∈ EndSet := by
  refine ⟨hv.1, hv.2.1, mem_iInter.2 fun m => ?_⟩
  obtain ⟨h, h1, h2⟩ := exists_rest hv (c := 1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨n, h3, h4, -⟩ := exists_right h1 univ_mem
  exact mem_iUnion.2 ⟨n, h4, fun i h5 h6 => h2 i (h3.le.trans h5) h6⟩

lemma ends_of_mem {v : CornerPath} (hv : v ∈ EndSet) : Ends v := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨h1, h2, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, h4, h5⟩ := mem_iUnion.1 (mem_iInter.1 h3 m)
  have h6 : P142.D n < v.1.toNNReal := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ne_of_lt h2)]; exact h4
  filter_upwards [Ioo_mem_nhdsLT h6] with t ht
  have h7 : (t : ℝ≥0∞) < v.1 := by
    rw [← ENNReal.coe_toNNReal (ne_of_lt h2)]; exact ENNReal.coe_lt_coe.2 ht.2
  rw [Real.dist_eq, sub_zero]
  exact (Rest.all h5 ht.1.le h7).trans_lt hm

theorem ends_ae : ∀ᵐ v ∂S07.uniformSplitLaw 1, Ends v := by
  have h : S07.uniformSplitLaw 1 EndSetᶜ = 0 := by
    have hk : Measurable fun u : ℝ => S07.cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [S07.uniformSplitLaw, Measure.bind_apply measurableSet_endSet.compl hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans (lintegral_zero)
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    have h1 : EndSet ∈ ae (S07.cornerLaw (1 * u, 1 * (1 - u))) := by
      filter_upwards [(P149.L5_1_of.2 _ hz).2.1] with v hc using ends_mem ⟨hc.1, hc.2.1, hc.2.2.1⟩
    exact mem_ae_iff.1 h1
  filter_upwards [mem_ae_iff.2 h] with v hv using ends_of_mem hv

end CriticalFK.P488
#print axioms CriticalFK.P488.ends_ae
