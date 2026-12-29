import CriticalFK.P1456Law
import CriticalFK.P1160Small
import CriticalFK.P558Plan

/-! P942: `P558.Gap1`. In the limit tree no area is lost (`P1456.trees_ae`); finite children are disjoint parts of
their parent. So the sum over all finite children lies between its Fatou lower bound and the parent, which have the same limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P942
open I01 P594 P558

theorem child_get {x : PalmSample} {a : S12.Address} {n : ℕ} {d} (h : finiteCaller x (childAddress a n) = some d) :
    ∃ c, finiteCaller x a = some c ∧ (callerChildren x.2.1 c)[n]? = some d := by
  by_cases ha : a = []
  · subst ha
    rw [childAddress_root] at h
    unfold finiteCaller at h ⊢
    simp only [Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨pair, hp, h⟩ := h
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    cases h
    exact ⟨_, ⟨pair, hp, rfl⟩, he⟩
  · rw [childAddress, ite_eq_right ha] at h
    exact P1160.child_get ha h

/-- The children of a disk are disjoint parts of it, also at the blue root. -/
theorem sum_children (x : PalmSample) (a : S12.Address) (s : Finset ℕ) :
    ∑ n ∈ s, diskSize (childAddress a n) x ≤ diskSize a x := by
  have h1 : (s : Set ℕ).PairwiseDisjoint fun n => P1160.flags x (childAddress a n) := by
    intro i _ k _ hik
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨d, hd, hd'⟩ := h1
    obtain ⟨e, he, he'⟩ := h2
    obtain ⟨c, hc, h3⟩ := child_get hd
    obtain ⟨c', hc', h4⟩ := child_get he
    rw [hc] at hc'; cases hc'
    exact Set.disjoint_left.1 (P913.children_apart hik h3 h4) hd' he'
  have h2 : s.biUnion (fun n => P1160.flags x (childAddress a n)) ⊆ P1160.flags x a := by
    intro t ht
    simp only [P1160.flags, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨n, -, d, hd, hd'⟩ := ht
    obtain ⟨c, hc, h3⟩ := child_get hd
    exact ⟨c, hc, (P913.children_split c).2 d (List.mem_of_getElem? h3) hd'⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_biUnion h1, P1160.flags_card] at h3
  simp only [P1160.flags_card, ← Finset.mul_sum] at h3
  omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem finiteArea_eq (p : PrimaryData Ω) (j : ℕ) (ω : Ω) (a : S12.Address) :
    finiteArea p j ω a = ENNReal.ofReal (pairAreaUnit (p.scale j) * (diskSize a (p.finite j ω) : ℝ)) :=
  finite_nodeArea _ _ _ _

/-- At every sample and every size the children have together at most the area of the parent. -/
theorem childTotal_le (p : PrimaryData Ω) (a : S12.Address) (j : ℕ) (ω : Ω) :
    finiteChildTotal p a j ω ≤ finiteArea p j ω a := by
  unfold finiteChildTotal
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h0 := pairAreaUnit_nonneg (p.scale j)
  simp only [finiteArea_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_children _ a s) h0)

/-- No area is lost in the limit tree of a primary extraction. -/
theorem limit_sum (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hp : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a, (p.limit ω).area a = ∑' k, (p.limit ω).area (childAddress a k) := by
  filter_upwards [P1456.trees_ae h1 h3 p hp] with ω h a
  simp only [limit_area]
  exact (h.2 a).2

/-- Squeeze: the total area of the finite children converges to the area of the limit parent. -/
theorem childTotal_tendsto (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hp : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finiteChildTotal p a j ω) atTop (𝓝 ((p.limit ω).area a)) := by
  filter_upwards [limit_sum h1 h3 hp, tendsto_finiteArea p hp] with ω hs ht a
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [hs a, ENNReal.tsum_eq_iSup_sum] at hc
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hc
    filter_upwards [(tendsto_finsetSum s fun k _ => ht (childAddress a k)).eventually (lt_mem_nhds hs)] with j hj
    exact hj.trans_le (ENNReal.sum_le_tsum s)
  · filter_upwards [(ht a).eventually (gt_mem_nhds hc)] with j hj
    exact (childTotal_le p a j ω).trans_lt hj

theorem measurable_childTotal (hp : IsPrimaryExtraction p) (a : S12.Address) (j : ℕ) :
    Measurable (finiteChildTotal p a j) :=
  Measurable.tsum fun k => measurable_finiteArea p hp j (childAddress a k)

theorem massCode_dist (u v : ℝ≥0∞) : dist (massCode u) (massCode v) ≤ 1 := by
  have h : ∀ u, massCode u ∈ Icc (0 : ℝ) 1 := fun u => (ENNReal.orderIsoUnitIntervalBirational u).2
  simpa using Real.dist_le_of_mem_Icc (h u) (h v)

/-- **`P558.Gap1`.** -/
theorem Gap1_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) : P558.Gap1 := by
  intro Ω _ p hp a
  have : IsProbabilityMeasure p.law := hp.2.2.1.1
  have hlim : ∀ᵐ ω ∂p.law, Tendsto (fun j => dist (massCode (finiteArea p j ω a))
      (massCode (finiteChildTotal p a j ω))) atTop (𝓝 0) := by
    filter_upwards [childTotal_tendsto h1 h3 hp, tendsto_finiteArea p hp] with ω hs ht
    simpa using ((continuous_massCode.tendsto _).comp (ht a)).dist ((continuous_massCode.tendsto _).comp (hs a))
  have h := tendsto_integral_of_dominated_convergence (μ := p.law) (fun _ => (1 : ℝ)) (fun j =>
    ((continuous_massCode.measurable.comp (measurable_finiteArea p hp j a)).dist
      (continuous_massCode.measurable.comp (measurable_childTotal hp a j))).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg dist_nonneg]; exact massCode_dist _ _) hlim
  simpa using h

/-- The user of the gap follows directly from the same fact, without `Gap2` and `Gap3`. -/
theorem L7_15_volume_actual_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) : I01.L7_15_volume_actual := by
  intro Ω _ p hp
  filter_upwards [limit_sum h1 h3 hp] with ω h n
  exact ⟨(h (addressAt n)).symm, by rw [← h (addressAt n), tsub_self]⟩

end CriticalFK.P942
#print axioms CriticalFK.P942.Gap1_of
#print axioms CriticalFK.P942.L7_15_volume_actual_of
