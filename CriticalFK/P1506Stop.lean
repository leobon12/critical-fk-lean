import CriticalFK.P574Cuts
import CriticalFK.P162Adapters

/-! Paths of a J1 compact set, stopped at arbitrary times of a bounded interval, stay in a
compact set. Stopping is not J1 continuous: the limit may be the path stopped just before the
limiting time. -/
noncomputable section
open MeasureTheory Set Filter Topology GMCTilings
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1506

variable {d : ℕ}

/-- The path stopped at time h. -/
def stop (h : ℝ≥0) (x : CadlagPath d) : CadlagPath d :=
  ⟨fun t => x (min t h), P162.cadlag_stop x.cadlag h⟩

theorem stop_apply (h : ℝ≥0) (x : CadlagPath d) (t : ℝ≥0) : stop h x t = x (min t h) := rfl

/-- The path before time h, then the constant l. -/
def before (h : ℝ≥0) (x : CadlagPath d) (l : EuclideanSpace ℝ (Fin d)) : CadlagPath d where
  toFun t := if t < h then x t else l
  cadlag := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · change Tendsto _ (𝓝[>] t) (𝓝 (if t < h then x t else l))
      by_cases ht : t < h
      · rw [ite_eq_left ht]
        refine (x.cadlag.isRightContinuous t).tendsto.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with s hs
        exact (ite_eq_left hs.2).symm
      · rw [ite_eq_right ht]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_right (not_lt.2 ((not_lt.1 ht).trans (le_of_lt hs)))).symm
    · by_cases ht : t ≤ h
      · obtain ⟨m, hm⟩ := x.cadlag.tendsto_nhdsLT t
        refine ⟨m, hm.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_left (lt_of_lt_of_le hs ht)).symm
      · refine ⟨l, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (not_le.1 ht)] with s hs
        exact (ite_eq_right (not_lt.2 hs.1.le)).symm

theorem before_apply (h : ℝ≥0) (x : CadlagPath d) (l : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    before h x l t = if t < h then x t else l := rfl

theorem stop_change (h : ℝ≥0) (x : CadlagPath d) (l : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    stop h x (l t) = x (l (min t (l.symm h))) := by
  rw [stop_apply, l.map_inf, l.apply_symm_apply]

/-- Stopped paths of a convergent sequence have a convergent subsequence. -/
theorem stop_subseq {z : ℕ → CadlagPath d} {x : CadlagPath d} (hz : Tendsto z atTop (𝓝 x))
    {h : ℕ → ℝ≥0} {h₀ : ℝ≥0} (hh : Tendsto h atTop (𝓝 h₀)) :
    ∃ (y : CadlagPath d) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => stop (h (φ n)) (z (φ n))) atTop (𝓝 y) := by
  obtain ⟨l, hl, hlz⟩ := CadlagPath.tendsto_atTop_iff_exists_timeChange.1 hz
  let s : ℕ → ℝ≥0 := fun n => (l n).symm (h n)
  have hs : Tendsto s atTop (𝓝 h₀) := by
    rw [← NNReal.tendsto_coe, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl (ε/2) (half_pos hε),
      Metric.tendsto_nhds.1 (NNReal.tendsto_coe.2 hh) (ε/2) (half_pos hε)] with n h1 h2
    have h3 := h1 (s n)
    simp only [s, OrderIso.apply_symm_apply] at h3
    rw [Real.dist_eq] at h2 ⊢
    have h4 := abs_sub_le ((s n : ℝ≥0) : ℝ) (h n) h₀
    rw [abs_sub_comm ((h n : ℝ≥0) : ℝ) ((l n).symm (h n))] at h3
    exact (h4.trans_lt (add_lt_add_of_le_of_lt h3 h2)).trans_eq (add_halves ε)
  -- it is enough to compare x at the time min t (s n) with the limit path at t
  have key : ∀ (φ : ℕ → ℕ) (y : CadlagPath d), StrictMono φ →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, dist (x (min t (s (φ n)))) (y t) ≤ ε) →
      Tendsto (fun n => stop (h (φ n)) (z (φ n))) atTop (𝓝 y) := by
    intro φ y hφ hy
    refine CadlagPath.tendsto_atTop_iff_exists_timeChange.2 ⟨fun n => l (φ n),
      fun ε hε => hφ.tendsto_atTop.eventually (hl ε hε), fun T ε hε => ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (hlz T (ε/2) (half_pos hε)),
      hy (ε/2) (half_pos hε)] with n h1 h2 t ht
    rw [stop_change]
    exact (dist_triangle _ _ _).trans ((add_le_add
      (h1 _ ((min_le_left _ _).trans ht)) (h2 t)).trans_eq (add_halves ε))
  by_cases hf : ∃ᶠ n in atTop, h₀ ≤ s n
  · obtain ⟨φ, hφ, hφs⟩ := extraction_of_frequently_atTop hf
    refine ⟨stop h₀ x, φ, hφ, key φ _ hφ fun ε hε => ?_⟩
    have hr : ∀ᶠ u in 𝓝[≥] h₀, dist (x u) (x h₀) ≤ ε := by
      have h1 : ContinuousWithinAt x (Ici h₀) h₀ :=
        continuousWithinAt_Ioi_iff_Ici.1 (x.cadlag.isRightContinuous h₀)
      exact h1.eventually (Metric.closedBall_mem_nhds _ hε)
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hr
    filter_upwards [(hs.comp hφ.tendsto_atTop).eventually_lt_const hb] with n hn t
    rw [stop_apply]
    rcases le_total t h₀ with ht | ht
    · rw [min_eq_left ht, min_eq_left (ht.trans (hφs n)), dist_self]
      exact hε.le
    · rw [min_eq_right ht]
      exact hbs ⟨le_min ht (hφs n), (min_le_right _ _).trans_lt hn⟩
  · rw [not_frequently] at hf
    obtain ⟨m, hm⟩ := x.cadlag.tendsto_nhdsLT h₀
    refine ⟨before h₀ x m, id, strictMono_id, key id _ strictMono_id fun ε hε => ?_⟩
    have hsl : Tendsto s atTop (𝓝[<] h₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hs, hf.mono fun n hn => not_le.1 hn⟩
    obtain ⟨n₀, hn₀⟩ := (hf.mono fun n hn => not_le.1 hn).exists
    have hr : ∀ᶠ u in 𝓝[<] h₀, dist (x u) m ≤ ε/2 :=
      hm.eventually (Metric.closedBall_mem_nhds _ (half_pos hε))
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hn₀).1 hr
    filter_upwards [hs.eventually_const_lt hb, hf] with n h1 h2 t
    have h2' : s n < h₀ := not_le.1 h2
    have h3 : dist (x (s n)) m ≤ ε/2 := hbs ⟨h1, h2'⟩
    rw [before_apply, id]
    split_ifs with ht
    · rcases le_total t (s n) with h4 | h4
      · rw [min_eq_left h4, dist_self]; exact hε.le
      · rw [min_eq_right h4]
        have h5 : dist (x t) m ≤ ε/2 := hbs ⟨lt_of_lt_of_le h1 h4, ht⟩
        exact (dist_triangle_right _ _ m).trans ((add_le_add h3 h5).trans_eq (add_halves ε))
    · rw [min_eq_right (h2'.le.trans (not_lt.1 ht))]
      exact h3.trans (half_le_self hε.le)

/-- All paths of K stopped at a time at most R. -/
def stops (K : Set (CadlagPath d)) (R : ℝ≥0) : Set (CadlagPath d) :=
  {y | ∃ x ∈ K, ∃ h ≤ R, y = stop h x}

theorem stops_compact {K : Set (CadlagPath d)} (hK : IsCompact K) (R : ℝ≥0) :
    IsCompact (closure (stops K R)) := by
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have h1 : ∀ n : ℕ, ∃ w ∈ stops K R, edist (y n) w < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    EMetric.mem_closure_iff.1 (hy n) _ (ENNReal.inv_pos.2 (by finiteness))
  choose w hw hyw using h1
  choose x hx h hh hwx using hw
  obtain ⟨p, -, φ, hφ, hp⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := R))).tendsto_subseq
    (x := fun n => (x n, h n)) fun n => ⟨hx n, zero_le, hh n⟩
  obtain ⟨q, ψ, hψ, hq⟩ := stop_subseq (z := fun n => x (φ n)) (h := fun n => h (φ n))
    ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp)
  have hq' : Tendsto (fun n => w (φ (ψ n))) atTop (𝓝 q) :=
    hq.congr fun n => (hwx (φ (ψ n))).symm
  refine ⟨q, mem_closure_of_tendsto hq' (.of_forall fun n =>
    ⟨x _, hx _, h _, hh _, hwx _⟩), φ ∘ ψ, hφ.comp hψ, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at hq' ⊢
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have h2 := (h0.comp (hφ.comp hψ).tendsto_atTop).add hq'
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (edist_triangle _ _ _).trans (add_le_add (hyw _).le le_rfl)

end CriticalFK.P1506
