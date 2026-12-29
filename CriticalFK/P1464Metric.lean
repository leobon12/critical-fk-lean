import CriticalFK.P530Select

/-! P1464: one closed condition on the metric gives uniform internal distances in small balls and
bounded corridors in half rectangles. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1464
open CriticalFK.S17 CriticalFK.P373

variable {O : Window}

theorem internal_mono (D : P02.Distance O) {U V : Set O} (h : U ⊆ V) (x y : O) :
    P02.internalDistance D V x y ≤ P02.internalDistance D U x y :=
  le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp =>
    iInf_le_of_le p (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le (fun t => h (hp t)) le_rfl)))

/-- Close points near `K` are joined at small cost inside a ball of radius `a`. -/
def Small (D : P02.Distance O) (K : Set O) (a : ℝ) (e : ℝ≥0) (r : ℝ) : Prop :=
  ∀ x ∈ K, ∀ z, dist x z ≤ r → P02.internalDistance D (Metric.ball x a) x z ≤ e

def step (e : ℝ≥0) (m : ℕ) : ℝ≥0 := e / (m + 1)

theorem step_pos {e : ℝ≥0} (he : 0 < e) (m : ℕ) : 0 < step e m := by unfold step; positivity

theorem step_le' (e : ℝ≥0) (m : ℕ) : step e m ≤ e :=
  div_le_self zero_le (by exact_mod_cast Nat.succ_pos m)

theorem step_lt {e : ℝ≥0} (he : 0 < e) (m : ℕ) : step e (m + 1) < step e m := by
  unfold step
  push_cast
  exact div_lt_div_of_pos_left he (by positivity) (by simp)

/-- A closed test on the metric. -/
def level (K : Set O) (a : ℝ) (e : ℝ≥0) (m n : ℕ) : Set (P02.Distance O) :=
  {D | (∀ y ∈ K, ∀ q, a ≤ dist y q → (step e m : ℝ≥0∞) ≤ D (y, q)) ∧
    ∀ y ∈ K, ∀ z, dist y z ≤ 1 / ((n : ℝ) + 1) → D (y, z) ≤ (step e (m + 1) : ℝ≥0∞)}

theorem isClosed_level (K : Set O) (a : ℝ) (e : ℝ≥0) (m n : ℕ) : IsClosed (level K a e m n) := by
  have : level K a e m n =
      (⋂ y ∈ K, ⋂ q, ⋂ (_ : a ≤ dist y q), {D | (step e m : ℝ≥0∞) ≤ D (y, q)}) ∩
      ⋂ y ∈ K, ⋂ z, ⋂ (_ : dist y z ≤ 1 / ((n : ℝ) + 1)),
        {D | D (y, z) ≤ (step e (m + 1) : ℝ≥0∞)} := by
    ext D; simp [level]
  rw [this]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun q =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_eval_const _)
  · exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun q =>
      isClosed_iInter fun _ => isClosed_le (continuous_eval_const _) continuous_const

def tested (K : Set O) (a : ℝ) (e : ℝ≥0) (n : ℕ) : Set (P02.Distance O) :=
  ⋃ m ∈ Finset.range (n + 1), level K a e m n

theorem measurable_tested (K : Set O) (a : ℝ) (e : ℝ≥0) (n : ℕ) :
    MeasurableSet (tested K a e n) :=
  Finset.measurableSet_biUnion _ fun m _ => (isClosed_level K a e m n).measurableSet

theorem tested_mono (K : Set O) (a : ℝ) (e : ℝ≥0) : Monotone (tested K a e) := by
  intro n k hnk D hD
  simp only [tested, mem_iUnion, Finset.mem_range] at hD ⊢
  obtain ⟨m, hm, h1, h2⟩ := hD
  refine ⟨m, by omega, h1, fun y hy z hz => h2 y hy z (hz.trans ?_)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnk)

theorem exists_tested {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) {K : Set O}
    (hK : IsCompact K) {a : ℝ} (ha : 0 < a) {e : ℝ≥0} (he : 0 < e) : ∃ n, D ∈ tested K a e n := by
  obtain ⟨σ, hσ, h1⟩ := P521.uniform_topology hD hK ha
  obtain ⟨m, hm⟩ := exists_nat_gt (e / σ)
  have hmσ : step e m ≤ σ := by
    unfold step
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hσ).1 hm
    calc e ≤ m * σ := this.le
      _ ≤ σ * (m + 1) := by rw [mul_comm]; gcongr; simp
  obtain ⟨ρ, hρ, h2⟩ := P521.uniform_small hD hK (step_pos he (m + 1))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  refine ⟨max m k, ?_⟩
  simp only [tested, mem_iUnion, Finset.mem_range]
  refine ⟨m, by omega, fun y hy q hq => ?_, fun y hy z hz => (h2 y hy z ?_).le⟩
  · by_contra hc
    exact absurd (h1 y hy q ((not_le.1 hc).trans_le (by exact_mod_cast hmσ))) (not_lt.2 hq)
  · refine hz.trans_lt (lt_of_le_of_lt ?_ hk)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right _ _)

theorem small_of_tested {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) {K : Set O}
    {a : ℝ} {e : ℝ≥0} (he : 0 < e) {n : ℕ} (h : D ∈ tested K a e n) :
    Small D K a e (1 / ((n : ℝ) + 1)) := by
  simp only [tested, mem_iUnion, Finset.mem_range] at h
  obtain ⟨m, -, h1, h2⟩ := h
  intro x hx z hz
  have h3 := h2 x hx z hz
  have h4 : D (x, z) < step e m := h3.trans_lt (by exact_mod_cast step_lt he m)
  rw [P521.internal_ball_eq hD (fun q hq => by
    by_contra hc
    exact absurd hq (not_lt.2 (h1 x hx q (not_lt.1 hc)))) h4]
  exact h4.le.trans (by exact_mod_cast step_le' e m)

/-- One measurable event of high probability with a deterministic scale. -/
theorem exists_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → P02.Distance O} (hm : Measurable D) (hloc : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω))
    {K : Set O} (hK : IsCompact K) {a η : ℝ} (ha : 0 < a) {e : ℝ≥0} (he : 0 < e) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : Set Ω, MeasurableSet H ∧ ENNReal.ofReal (1 - η) < μ H ∧
      ∀ ω ∈ H, P02.IsLocalLengthMetric (D ω) ∧ Small (D ω) K a e r := by
  let L : Set Ω := (toMeasurable μ {ω | ¬ P02.IsLocalLengthMetric (D ω)})ᶜ
  have hLm : MeasurableSet L := (measurableSet_toMeasurable _ _).compl
  have hL : ∀ ω ∈ L, P02.IsLocalLengthMetric (D ω) := fun ω hω => by
    by_contra hc; exact hω (subset_toMeasurable _ _ hc)
  have hLae : ∀ᵐ ω ∂μ, ω ∈ L := by
    rw [ae_iff]
    change μ Lᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact hloc
  let S : ℕ → Set Ω := fun n => L ∩ D ⁻¹' tested K a e n
  have hS : Monotone S := fun n k h => inter_subset_inter_right _
    (preimage_mono (tested_mono K a e h))
  have hfull : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, S n := by
    filter_upwards [hLae] with ω hω
    obtain ⟨n, hn⟩ := exists_tested (hL ω hω) hK ha he
    exact mem_iUnion.2 ⟨n, hω, hn⟩
  have h1 : μ (⋃ n, S n) = 1 := by
    rw [measure_congr (t := univ) (hfull.mono fun ω h => propext ⟨fun _ => trivial, fun _ => h⟩)]
    exact measure_univ
  rw [hS.measure_iUnion] at h1
  have h2 : ENNReal.ofReal (1 - η) < ⨆ n, μ (S n) := by
    rw [h1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
  exact ⟨_, by positivity, S n, hLm.inter (hm (measurable_tested K a e n)), hn,
    fun ω hω => ⟨hL ω hω.1, small_of_tested (hL ω hω.1) he hω.2⟩⟩

/-- Two points of a half rectangle are joined by a chain of `n` short steps. -/
theorem corridor {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) {K U : Set O} {a r d : ℝ}
    {e : ℝ≥0} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (hs : Small D K a e r) {R : HalfRectangle}
    (hw : R.width = d) (hRO : R.carrier ⊆ (O : Set ℂ))
    (hRK : ∀ p : O, p.1 ∈ R.carrier → p ∈ K ∧ Metric.ball p a ⊆ U)
    {n : ℕ} (hn : 4 * d / r < n) {x y : O} (hx : x.1 ∈ R.carrier) (hy : y.1 ∈ R.carrier) :
    P02.internalDistance D U x y ≤ ((n : ℝ≥0) * e : ℝ≥0) := by
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let P : ℕ → ℂ := fun k => x.1 + ((min (k : ℝ) n / n : ℝ) : ℂ) * (y.1 - x.1)
  have hP : ∀ k, P k ∈ R.carrier := fun k => P530.segment_mem hx hy
    (div_nonneg (le_min (Nat.cast_nonneg k) hn0.le) hn0.le)
    ((div_le_one hn0).2 (min_le_right _ _))
  let p : ℕ → O := fun k => ⟨P k, hRO (hP k)⟩
  have hxy : dist x.1 y.1 ≤ 4 * d := by
    have h1 := carrier_dist hx
    have h2 := carrier_dist hy
    rw [hw] at h1 h2
    linarith [dist_triangle_right x.1 y.1 R.center]
  have hstep : ∀ k, k < n → dist (p k) (p (k + 1)) ≤ r := by
    intro k hk
    have a1 : min (k : ℝ) n = k := min_eq_left (by exact_mod_cast hk.le)
    have a2 : min ((k + 1 : ℕ) : ℝ) n = k + 1 := by
      rw [min_eq_left (by exact_mod_cast hk)]; push_cast; rfl
    have h1 : dist (p k) (p (k + 1)) = dist x.1 y.1 / n := by
      change dist (P k) (P (k + 1)) = _
      have : P k - P (k + 1) = ((1 / n : ℝ) : ℂ) * (x.1 - y.1) := by
        simp only [P, a1, a2]
        push_cast
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        field_simp
        ring
      rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      ring
    rw [h1, div_le_iff₀ hn0]
    have := (div_lt_iff₀ hr).1 hn
    linarith
  have hind : ∀ k, k ≤ n → P02.internalDistance D U (p 0) (p k) ≤ ((k : ℝ≥0) * e : ℝ≥0) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [P46.internalDistance_self D hD ((hRK (p 0) (hP 0)).2 (Metric.mem_ball_self ha))]
      exact zero_le
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := hRK (p k) (hP k)
      calc _ ≤ _ := P46.internalDistance_triangle D hD U (p 0) (p k) (p (k + 1))
        _ ≤ ((k : ℝ≥0) * e : ℝ≥0) + (e : ℝ≥0∞) := add_le_add (ih (Nat.le_of_succ_le hk))
          ((internal_mono D h2 _ _).trans (hs _ h1 _ (hstep k hk)))
        _ = _ := by push_cast; ring
  have e0 : p 0 = x := Subtype.ext (by simp [p, P, hn0.le])
  have e1 : p n = y := Subtype.ext (by
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    simp [p, P, div_self h1])
  have h := hind n le_rfl
  rwa [e0, e1] at h

#print axioms exists_event
#print axioms corridor
end CriticalFK.P1464
