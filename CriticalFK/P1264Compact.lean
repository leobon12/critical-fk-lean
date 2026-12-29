import CriticalFK.P162Adapters
import GMCTilings.Skorokhod.Topology

/-! Relative compactness in vector local J1 from compactness of the paths
stopped at all integer horizons. Stopping is not continuous, hence the limit is
glued from the limits of the stopped paths on the open horizons. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalFK.P1264
open S08

/-- Two J1 limits of sequences which agree before the time `m` agree there. -/
lemma limits_agree {z w : ℕ → VectorPath} {y y' : VectorPath} {m : ℝ≥0}
    (hz : Tendsto z atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 y'))
    (h : ∀ n, ∀ t < m, z n t = w n t) {t : ℝ≥0} (ht : t < m) : y t = y' t := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have h1 := (Metric.tendsto_nhds.1 (y.cadlag.1 t)) (ε / 4) (by positivity)
  have h2 := (Metric.tendsto_nhds.1 (y'.cadlag.1 t)) (ε / 4) (by positivity)
  obtain ⟨v, hv, hV⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1
    (inter_mem h1 (inter_mem h2 (Ioo_mem_nhdsGT ht)))
  have hv : t < v := hv
  obtain ⟨u, htu, huv⟩ := exists_between hv
  have htu' : (t : ℝ) < u := by exact_mod_cast htu
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  set δ : ℝ := min (ε / 4) (min ((u - t) / 4) ((v - u) / 4)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hd1 : δ ≤ ε / 4 := min_le_left _ _
  have hd2 : δ ≤ (u - t) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ ≤ (v - u) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, ⟨l, hl, hlz⟩, l', hl', hlw⟩ :=
    ((GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hz δ hδ v).and
      (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hw δ hδ v)).exists
  set s := l'.symm (l u) with hs
  have hls : l' s = l u := by simp [hs]
  have e1 := abs_le.1 (hl u)
  have e2 := abs_le.1 (hl' s)
  rw [hls] at e2
  have hsv : s < v := by
    have : (s : ℝ) < v := by linarith [e1.2, e2.1]
    exact_mod_cast this
  have hts : t < s := by
    have : (t : ℝ) < s := by linarith [e1.1, e2.2]
    exact_mod_cast this
  have hluv : l u < v := by
    have : (l u : ℝ) < v := by linarith [e1.2]
    exact_mod_cast this
  have htlu : t < l u := by
    have : (t : ℝ) < l u := by linarith [e1.1]
    exact_mod_cast this
  have a1 : dist (y u) (y t) < ε / 4 := (hV ⟨htu, huv⟩).1
  have a2 : dist (y' s) (y' t) < ε / 4 := (hV ⟨hts, hsv⟩).2.1
  have a3 : l u < m := (hV ⟨htlu, hluv⟩).2.2.2
  have a4 := hlz u huv.le
  have a5 := hlw s hsv.le
  rw [hls, ← h n _ a3] at a5
  have b1 := dist_triangle (y t) (y u) (y' t)
  have b2 := dist_triangle (y u) (z n (l u)) (y' t)
  have b3 := dist_triangle (z n (l u)) (y' s) (y' t)
  rw [dist_comm (y t) (y u)] at b1
  rw [dist_comm (y u) (z n (l u))] at b2
  linarith

/-- Convergence of all stopped sequences gives convergence of the sequence. -/
lemma exists_limit {x : ℕ → VectorPath} {y : ℕ → VectorPath}
    (h : ∀ m : ℕ, Tendsto (fun n => stopVector m (x n)) atTop (𝓝 (y m))) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  have hag : ∀ m k : ℕ, ∀ t : ℝ≥0, t < m → t < k → y m t = y k t := by
    intro m k t hm hk
    refine limits_agree (m := min (m : ℝ≥0) k) (h m) (h k) (fun n s hs => ?_) (lt_min hm hk)
    rw [P162.stopVector_eval, P162.stopVector_eval, min_eq_left (hs.le.trans (min_le_left _ _)),
      min_eq_left (hs.le.trans (min_le_right _ _))]
  let f : ℝ≥0 → BouRabeeGwynne.Euc 2 := fun t => y (⌊t⌋₊ + 1) t
  have hf : ∀ m : ℕ, ∀ t : ℝ≥0, t < m → f t = y m t := fun m t ht =>
    hag _ _ t (by exact_mod_cast Nat.lt_floor_add_one t) ht
  have hev : ∀ t : ℝ≥0, f =ᶠ[𝓝 t] fun s => y (⌊t⌋₊ + 1) s := fun t => by
    have : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by push_cast; exact Nat.lt_floor_add_one t
    filter_upwards [Iio_mem_nhds this] with s hs using hf _ s hs
  have hc : IsCadlag f := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact ((y (⌊t⌋₊ + 1)).cadlag.1 t).congr' ((hev t).filter_mono nhdsWithin_le_nhds).symm
    · obtain ⟨a, ha⟩ := (y (⌊t⌋₊ + 1)).cadlag.2 t
      exact ⟨a, ha.congr' ((hev t).filter_mono nhdsWithin_le_nhds).symm⟩
  refine ⟨⟨f, hc⟩, GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T => ?_⟩
  have hTm : (T : ℝ) + 1 < ((⌊T⌋₊ + 2 : ℕ) : ℝ) := by
    have : (T : ℝ) < ⌊T⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one T
    push_cast; linarith
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 (h (⌊T⌋₊ + 2))
    (min ε 1) (lt_min hε one_pos) T] with n ⟨l, hl, hx⟩
  refine ⟨l, fun t => (hl t).trans (min_le_left _ _), fun t ht => ?_⟩
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
  have h1 := (abs_le.1 (hl t)).2
  have h2 : l t ≤ ((⌊T⌋₊ + 2 : ℕ) : ℝ≥0) := by
    have : (l t : ℝ) ≤ ((⌊T⌋₊ + 2 : ℕ) : ℝ) := by linarith [min_le_right ε 1]
    exact_mod_cast this
  have h3 : t < ((⌊T⌋₊ + 2 : ℕ) : ℝ≥0) := by
    have : (t : ℝ) < ((⌊T⌋₊ + 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h4 := hx t ht
  rw [P162.stopVector_eval, min_eq_left h2, ← hf _ t h3] at h4
  exact h4.trans (min_le_left _ _)

/-- Compact containment of all stopped paths is relative compactness of the paths. -/
theorem compact_of_stopped (K : ℕ → Set VectorPath) (hK : ∀ m, IsCompact (K m)) :
    IsCompact (closure {x : VectorPath | ∀ m : ℕ, stopVector m x ∈ K m}) := by
  apply IsSeqCompact.isCompact
  intro u hu
  have hp : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by simp
  choose s hsS hs using fun n => EMetric.mem_closure_iff.1 (hu n) _ (hp n)
  obtain ⟨y, -, φ, hφ, hy⟩ := IsCompact.tendsto_subseq (isCompact_univ_pi hK)
    (x := fun n (m : ℕ) => stopVector (m : ℝ≥0) (s n)) (fun n m _ => hsS n m)
  obtain ⟨z, hz⟩ := exists_limit (x := s ∘ φ) (y := y) fun m => (tendsto_pi_nhds.1 hy) m
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hz' : Tendsto (u ∘ φ) atTop (𝓝 z) := by
    rw [tendsto_iff_edist_tendsto_0] at hz ⊢
    have h1 := (h0.comp hφ.tendsto_atTop).add hz
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => (edist_triangle _ (s (φ n)) _).trans ?_
    exact add_le_add (hs (φ n)).le le_rfl
  exact ⟨z, isClosed_closure.mem_of_tendsto hz' (Eventually.of_forall fun n => hu _), φ, hφ, hz'⟩

/-- A finite measure on a countable discrete space is carried by a finite set up to `ε`. -/
lemma exists_finite_carrier {X : Type*} [MeasurableSpace X] [Countable X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s : Set X, s.Finite ∧ μ sᶜ ≤ ε := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨s, hs, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ)) ε hε
  exact ⟨s, hs.finite_of_discrete, h μ rfl⟩

/-- Eventual tightness of every stopped path, for laws read from countable
sources, is tightness of the whole sequence in local J1. -/
theorem tight_of_stopped {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, Countable (X n)]
    [∀ n, DiscreteMeasurableSpace (X n)] (ρ : ∀ n, Measure (X n)) [∀ n, IsFiniteMeasure (ρ n)]
    (f : ∀ n, X n → VectorPath)
    (h : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ K : Set VectorPath, IsCompact K ∧
      ∀ᶠ n in atTop, ρ n {x | stopVector m (f n x) ∉ K} ≤ ENNReal.ofReal δ) :
    IsTightMeasureSet (range fun n => (ρ n).map (f n)) := by
  have h' : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ K : Set VectorPath, IsCompact K ∧
      ∀ n, ρ n {x | stopVector m (f n x) ∉ K} ≤ ENNReal.ofReal δ := by
    intro m δ hδ
    obtain ⟨K, hK, he⟩ := h m δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    choose s hs hsμ using fun n => exists_finite_carrier (ρ n) (ENNReal.ofReal_pos.2 hδ)
    refine ⟨K ∪ ⋃ n ∈ Finset.range N, (fun x => stopVector m (f n x)) '' s n,
      hK.union ((Finset.range N).isCompact_biUnion fun n _ => ((hs n).image _).isCompact),
      fun n => ?_⟩
    rcases le_or_gt N n with hn | hn
    · exact (measure_mono (by exact fun x hx hxK => hx (Or.inl hxK))).trans (hN n hn)
    · refine (measure_mono (?_ : _ ⊆ (s n)ᶜ)).trans (hsμ n)
      intro x hx hxs
      refine hx (Or.inr ?_)
      exact mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, x, hxs, rfl⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose K hK hKn using fun m => h' m (δ m) (by exact_mod_cast hδ m)
  refine ⟨_, compact_of_stopped K hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (Measurable.of_discrete) isClosed_closure.measurableSet.compl]
  calc ρ n (f n ⁻¹' (closure {x | ∀ m : ℕ, stopVector m x ∈ K m})ᶜ)
      ≤ ρ n (⋃ m : ℕ, {x | stopVector m (f n x) ∉ K m}) := measure_mono fun x hx => by
        by_contra hc
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hc
        exact hx (subset_closure hc)
    _ ≤ ∑' m, ρ n {x | stopVector m (f n x) ∉ K m} := measure_iUnion_le _
    _ ≤ ∑' m, (δ m : ℝ≥0∞) := ENNReal.tsum_le_tsum fun m => (hKn m n).trans (by simp)
    _ ≤ ε := hsum.le

end CriticalFK.P1264
