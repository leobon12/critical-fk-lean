import CriticalFK.S06DefsGeometry
import AllChargeCovariance.PlaneGlueMetric
import LQGMetric.Metric.InternalC

/-! P124, part 3. The continuous metrics of the plane as extended metrics; lengths. -/

noncomputable section
open Set Filter Topology MeasureTheory LQGMetric PositiveQMetric
open scoped ENNReal
open AllChargeCovariance AllChargeCovariance.Plane
namespace CriticalFK.P124

def toExt (M : ContMetric) : ExtMetric ℂ where
  dist p := ENNReal.ofReal (M.1 p)
  isExtMetric := by
    have n : ∀ p, 0 ≤ M.1 p := fun p => dist_nonneg (x := M.pt p.1) (y := M.pt p.2)
    refine ⟨fun x => ?_, fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
    · show ENNReal.ofReal (M.1 (x, x)) = 0
      rw [M.2.self_eq_zero, ENNReal.ofReal_zero]
    · exact M.2.eq_of_eq_zero _ _ (le_antisymm (ENNReal.ofReal_eq_zero.1 h) (n _))
    · show ENNReal.ofReal (M.1 (x, y)) = ENNReal.ofReal (M.1 (y, x))
      rw [M.2.symm]
    · show ENNReal.ofReal (M.1 (x, z)) ≤ ENNReal.ofReal (M.1 (x, y)) + ENNReal.ofReal (M.1 (y, z))
      rw [← ENNReal.ofReal_add (n _) (n _)]
      exact ENNReal.ofReal_le_ofReal (M.2.triangle _ _ _)

theorem toExt_apply (M : ContMetric) (p : ℂ × ℂ) : toExt M p = ENNReal.ofReal (M.1 p) := rfl

theorem inst_eq (M : ContMetric) :
    (inferInstanceAs (PseudoEMetricSpace M.Space) : PseudoEMetricSpace ℂ) =
      (inferInstanceAs (PseudoEMetricSpace (toExt M).Space) : PseudoEMetricSpace ℂ) := by
  refine PseudoEMetricSpace.ext ?_
  ext x y
  exact edist_dist (α := M.Space) x y

theorem internal_eq (M : ContMetric) (S : Set ℂ) (x y : ℂ) : M.internal S x y = intDist (toExt M) S x y := by
  have h : ∀ (i j : PseudoEMetricSpace ℂ), i = j →
      @MetricGeometry.internalEDist ℂ i (id '' S) x y = @MetricGeometry.internalEDist ℂ j (id '' S) x y := by
    rintro i _ rfl; rfl
  exact h _ _ (inst_eq M)

theorem continuous_val_toExt (M : ContMetric) : Continuous (toExt M).val := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := M.2.euclidean_of_small ((toExt M).val x) ε hε
  filter_upwards [Metric.eball_mem_nhds x (ENNReal.ofReal_pos.2 hδ)] with z hz
  have h2 : toExt M ((toExt M).val x, (toExt M).val z) < ENNReal.ofReal δ := by
    rw [Metric.mem_eball, edist_comm] at hz; exact hz
  rw [toExt_apply, ENNReal.ofReal_lt_ofReal_iff hδ] at h2
  have := h _ h2
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  exact this

theorem mem_ball_of {y z : ℂ} {r : ℝ} (h : ‖y - z‖ < r) : z ∈ Metric.ball y r := by
  rwa [Metric.mem_ball', dist_eq_norm]

/-- Near the diagonal the internal metric is the metric. -/
theorem eventually_internal (M : ContMetric) (hM : M.IsLength) {S : Set ℂ} (hS : IsOpen S) {y : ℂ} (hy : y ∈ S) :
    (∀ᶠ z in 𝓝 y, M.internal S y z = ENNReal.ofReal (M.1 (y, z))) ∧
      Tendsto (M.internal S y) (𝓝 y) (𝓝 0) := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS y hy
  obtain ⟨δ, hδ, h⟩ := M.2.euclidean_of_small y r hr
  have hsub : Metric.eball (M.pt y) (ENNReal.ofReal δ) ⊆ M.pt '' S := by
    intro z hz
    have h1 : M.1 (y, z) < δ := by
      rw [Metric.mem_eball, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hz; exact hz
    exact ⟨z, hrS (mem_ball_of (h z h1)), rfl⟩
  have hc : Tendsto (fun z => M.1 (y, z)) (𝓝 y) (𝓝 0) := by
    have := (M.1.continuous.comp (Continuous.prodMk_right y)).tendsto y
    simp only [Function.comp_apply, M.2.self_eq_zero] at this
    exact this
  have hc' : Tendsto (fun z => ENNReal.ofReal (M.1 (y, z))) (𝓝 y) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hc
  have hev : ∀ᶠ z in 𝓝 y, M.internal S y z = ENNReal.ofReal (M.1 (y, z)) := by
   filter_upwards [hc.eventually (gt_mem_nhds hδ)] with z hz
   have h0 : edist (M.pt y) (M.pt z) = ENNReal.ofReal (M.1 (y, z)) := edist_dist (α := M.Space) _ _
   have h1 := MetricGeometry.internalEDist_eq_edist_of_ball_subset (X := M.Space) hM hsub
     (y := M.pt z) (by rw [h0]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hz)
   exact h1.trans h0
  exact ⟨hev, hc'.congr' (hev.mono fun z hz => hz.symm)⟩

/-! ### `S06.length` is the length of the library -/

/-- A path of `U`, read in the space `U`. -/
def lift {U : Set ℂ} (p : ℝ → ℂ) (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) (t : ℝ) : U :=
  ⟨p (projIcc 0 1 zero_le_one t), hp _ (projIcc 0 1 zero_le_one t).2⟩

theorem lift_val {U : Set ℂ} {p : ℝ → ℂ} (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (lift p hp t : ℂ) = p t := by
  show p (projIcc 0 1 zero_le_one t) = p t
  rw [projIcc_of_mem _ ht]

theorem length_eq_len {U : Set ℂ} (D : ExtMetric U) {E : ℂ → ℂ → ℝ≥0∞} (hE : ∀ x y : U, E x y = D (x, y))
    {p : ℝ → ℂ} (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) : S06.length E p 0 1 = D.len (lift p hp) 0 1 := by
  have key : ∀ (n : ℕ) (t : ℕ → ℝ), (∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1) →
      ∑ i ∈ Finset.range n, E (p (t i)) (p (t (i + 1))) =
        ∑ i ∈ Finset.range n, edist ((D.pt ∘ lift p hp) (t (i + 1))) ((D.pt ∘ lift p hp) (t i)) := by
    intro n t ht
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [edist_comm]
    show _ = D (lift p hp (t i), lift p hp (t (i + 1)))
    rw [← hE, lift_val hp (ht i hi'.le), lift_val hp (ht (i + 1) hi')]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hm : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
    rw [key n t hm]
    have hs := eVariationOn.sum_le (f := D.pt ∘ lift p hp) (s := Icc (0 : ℝ) 1) (n := n) (u := fun i => t (min i n))
      (fun i j h => ht (min_le_min_right _ h)) (fun i => hm _ (min_le_right _ _))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hs
    have hi' := Finset.mem_range.1 hi
    simp only [min_eq_left hi'.le, min_eq_left (show i + 1 ≤ n from hi')]
  · rw [ExtMetric.len_eq_partitionLengthSup]
    refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hmono : Monotone fun i => t (min i n) := fun i j h =>
      ht.monotoneOn (mem_Iic.2 (min_le_right _ _)) (mem_Iic.2 (min_le_right _ _)) (min_le_min_right _ h)
    have hm : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
      ⟨h0 ▸ ht.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hi) (Nat.zero_le _),
        hn ▸ ht.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
    rw [← key n t hm]
    refine le_iSup_of_le n <| le_iSup_of_le (fun i => t (min i n)) <| le_iSup_of_le hmono <|
      le_iSup_of_le (by simpa using h0) <| le_iSup_of_le (by simpa using hn) ?_
    refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    simp only [min_eq_left hi'.le, min_eq_left (show i + 1 ≤ n from hi')]

end CriticalFK.P124
