import CriticalFK.P202Decay

/-! P202: a random closed set which comes near every point only with power-small probability has almost surely
neighbourhoods of power-small area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem hit_ball_iff {F : Set ℂ} {z : ℂ} {δ : ℝ} : (F ∩ ball z δ).Nonempty ↔
    ∃ n k : ℕ, dist z (rationalPoint n) < 1 / ((k : ℝ) + 1) ∧
      (F ∩ ball (rationalPoint n) (δ - 1 / ((k : ℝ) + 1))).Nonempty := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [mem_ball] at hwz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 hwz))
    obtain ⟨n, hn⟩ := denseRange_rationalPoint.exists_mem_open (isOpen_ball (x := z) (ε := 1 / ((k : ℝ) + 1)))
      ⟨z, mem_ball_self Nat.one_div_pos_of_nat⟩
    rw [mem_ball, dist_comm] at hn
    refine ⟨n, k, hn, w, hw, ?_⟩
    rw [mem_ball]
    linarith [dist_triangle w z (rationalPoint n)]
  · rintro ⟨n, k, h1, w, hw, h2⟩
    rw [mem_ball] at h2
    refine ⟨w, hw, ?_⟩
    rw [mem_ball]
    linarith [dist_triangle w (rationalPoint n) z, dist_comm z (rationalPoint n)]

theorem meas_hit_joint {Ω : Type} [MeasurableSpace Ω] {F : Ω → Set ℂ}
    (hF : ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (F ω ∩ O).Nonempty}) (δ : ℝ) :
    MeasurableSet {q : Ω × ℂ | (F q.1 ∩ ball q.2 δ).Nonempty} := by
  have e : {q : Ω × ℂ | (F q.1 ∩ ball q.2 δ).Nonempty} = ⋃ n : ℕ, ⋃ k : ℕ,
      {q : Ω × ℂ | dist q.2 (rationalPoint n) < 1 / ((k : ℝ) + 1)} ∩
        {q : Ω × ℂ | (F q.1 ∩ ball (rationalPoint n) (δ - 1 / ((k : ℝ) + 1))).Nonempty} := by
    ext q
    simp only [mem_iUnion]
    exact hit_ball_iff
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
    (measurableSet_lt (measurable_snd.dist measurable_const) measurable_const).inter
      (measurable_fst (hF _ isOpen_ball))

theorem two_rpow (n : ℕ) (a : ℝ) : ((2 : ℝ) ^ (-(n : ℤ))) ^ a = ((2 : ℝ) ^ (-a)) ^ n := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; push_cast; ring

/-- One compact set. -/
theorem small_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set ℂ}
    (hF : ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (F ω ∩ O).Nonempty}) {V : Window} {C α : ℝ} (hC : 0 < C)
    (hα : 0 < α) (hb : ∀ (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R → closedBall z R ⊆ points V →
      P {ω | (F ω ∩ ball z δ).Nonempty} ≤ ENNReal.ofReal (C * (δ / R) ^ α))
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, volume {z : ℂ | ∃ w ∈ F ω ∩ K, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ≤
      ENNReal.ofReal (1 * Real.rpow 2 (-(n : ℝ) * (α / 2))) := by
  obtain ⟨R', hR', hsub⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  set R := R' / 2 with hR
  have hR0 : 0 < R := half_pos hR'
  set L := cthickening R K with hL
  have hLc : IsCompact L := hK.cthickening
  have hLB : ∀ z ∈ L, closedBall z R ⊆ points V := fun z hz w hw => hsub <| by
    have h1 : w ∈ cthickening R L := mem_cthickening_of_dist_le w z R L hz hw
    have h2 := cthickening_cthickening_subset hR0.le hR0.le K h1
    rwa [show R + R = R' by rw [hR]; ring] at h2
  let δ : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(n : ℤ))
  have hδ0 : ∀ n, 0 < δ n := fun n => zpow_pos two_pos _
  let G : ℕ → Set (Ω × ℂ) := fun n => {q | (F q.1 ∩ ball q.2 (δ n)).Nonempty} ∩ {q | q.2 ∈ L}
  have hG : ∀ n, MeasurableSet (G n) := fun n =>
    (meas_hit_joint hF _).inter (measurable_snd hLc.isClosed.measurableSet)
  let X : ℕ → Ω → ℝ≥0∞ := fun n ω => volume (Prod.mk ω ⁻¹' G n)
  have hX : ∀ n, Measurable (X n) := fun n => measurable_measure_prodMk_left (hG n)
  set q : ℝ := (2 : ℝ) ^ (-(α / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set M : ℝ := C * (1 / R) ^ α with hM
  have hM0 : 0 < M := by positivity
  have hδq : ∀ n, (δ n) ^ α = q ^ n * q ^ n := fun n => by
    show ((2 : ℝ) ^ (-(n : ℤ))) ^ α = _
    rw [two_rpow, ← mul_pow]
    congr 1
    rw [hq, ← Real.rpow_add two_pos]; congr 1; ring
  -- the mean area
  have hint : ∀ n, δ n ≤ R → ∫⁻ ω, X n ω ∂P ≤ ENNReal.ofReal (M * (q ^ n * q ^ n)) * volume L := fun n hn => by
    have e1 : ∫⁻ ω, X n ω ∂P = (P.prod volume) (G n) := (Measure.prod_apply (hG n)).symm
    rw [e1, Measure.prod_apply_symm (hG n)]
    have e2 : ∀ z, P ((fun ω => (ω, z)) ⁻¹' G n) ≤ L.indicator (fun _ => ENNReal.ofReal (M * (q ^ n * q ^ n))) z :=
      fun z => by
        by_cases hz : z ∈ L
        · rw [indicator_of_mem hz]
          refine (measure_mono (fun ω hω => hω.1)).trans ((hb z (δ n) R (hδ0 n) hn (hLB z hz)).trans ?_)
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          rw [div_eq_mul_one_div, Real.mul_rpow (hδ0 n).le (by positivity), hδq, hM]; ring
        · rw [indicator_of_notMem hz]
          exact le_of_eq (measure_mono_null (t := ∅) (fun ω hω => hz hω.2) measure_empty)
    refine (lintegral_mono e2).trans ?_
    rw [lintegral_indicator hLc.isClosed.measurableSet, setLIntegral_const]
  -- from some point on the scale is small
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, δ n ≤ R := by
    have ht : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N₀, h⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds hR0))
    refine ⟨N₀, fun n hn => ?_⟩
    have := h n hn
    show (2 : ℝ) ^ (-(n : ℤ)) ≤ R
    rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  have hvL : volume L < ⊤ := hLc.measure_lt_top
  have hmk : ∀ n ≥ N₀, P {ω | ENNReal.ofReal (q ^ n) ≤ X n ω} ≤ ENNReal.ofReal (M * (volume L).toReal * q ^ n) :=
    fun n hn => by
      have hqn : 0 < q ^ n := pow_pos hq0 n
      have h1 := mul_meas_ge_le_lintegral (μ := P) (hX n) (ENNReal.ofReal (q ^ n))
      have h2 := h1.trans (hint n (hN₀ n hn))
      rw [← ENNReal.ofReal_toReal hvL.ne, ← ENNReal.ofReal_mul (by positivity)] at h2
      have h3 : ENNReal.ofReal (M * (q ^ n * q ^ n) * (volume L).toReal) =
          ENNReal.ofReal (q ^ n) * ENNReal.ofReal (M * (volume L).toReal * q ^ n) := by
        rw [← ENNReal.ofReal_mul hqn.le]; congr 1; ring
      rw [h3] at h2
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hqn).ne' ENNReal.ofReal_ne_top).1 h2
  have hsum : ∑' n, P {ω | ENNReal.ofReal (q ^ (n + N₀)) ≤ X (n + N₀) ω} ≠ ⊤ := by
    have hs : Summable fun n : ℕ => M * (volume L).toReal * q ^ (n + N₀) :=
      ((summable_nat_add_iff N₀).2 (summable_geometric_of_lt_one hq0.le hq1)).mul_left _
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, M * (volume L).toReal * q ^ (n + N₀))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.tsum_le_tsum fun n => hmk _ (Nat.le_add_left _ _)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hω
  refine ⟨N₁ + N₀, fun n hn => ?_⟩
  have h1 := hN₁ (n - N₀) (by omega)
  rw [show n - N₀ + N₀ = n by omega] at h1
  have h2 : X n ω < ENNReal.ofReal (q ^ n) := not_le.1 h1
  have h3 : {z : ℂ | ∃ w ∈ F ω ∩ K, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ⊆ Prod.mk ω ⁻¹' G n := by
    rintro z ⟨w, ⟨hw, hwK⟩, hz⟩
    exact ⟨⟨w, hw, by rw [mem_ball, dist_comm]; exact hz⟩,
      mem_cthickening_of_dist_le z w R K hwK (hz.le.trans (hN₀ n (by omega)))⟩
  refine (measure_mono h3).trans (h2.le.trans (le_of_eq (congrArg _ ?_)))
  rw [one_mul, hq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  show _ = (2 : ℝ) ^ (-(n : ℝ) * (α / 2))
  congr 1; ring

/-- **The small carpet property from the one-point estimate.** -/
theorem small_of_hits {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set ℂ}
    (hF : ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (F ω ∩ O).Nonempty}) {V : Window} {C α : ℝ} (hC : 0 < C)
    (hα : 0 < α) (hb : ∀ (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R → closedBall z R ⊆ points V →
      P {ω | (F ω ∩ ball z δ).Nonempty} ≤ ENNReal.ofReal (C * (δ / R) ^ α)) :
    ∀ᵐ ω ∂P, SmallCarpet V (F ω) := by
  have h : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      volume {z : ℂ | ∃ w ∈ F ω ∩ exhaustK V j, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ≤
        ENNReal.ofReal (1 * Real.rpow 2 (-(n : ℝ) * (α / 2))) :=
    ae_all_iff.2 fun j => small_one hF hC hα hb (exhaustK V j).isCompact (exhaustK_subset V j)
  filter_upwards [h] with ω hω K hK hKV
  obtain ⟨j, hj⟩ := exists_exhaustK_superset V hK hKV
  obtain ⟨N, hN⟩ := hω j
  refine ⟨1, α / 2, one_pos, half_pos hα, N, fun n hn => (measure_mono ?_).trans (hN n hn)⟩
  rintro z ⟨w, hw, hz⟩
  exact ⟨w, ⟨hw.1, hj hw.2⟩, hz⟩

/-- **The carpets of a Dirichlet domain are small.** -/
theorem ae_small (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    ∀ᵐ h ∂gffLaw V (fun _ => c), ∀ n : ℕ, SmallCarpet V (fullCarpet n V c h) := by
  have := prob_gff hV c
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, α, hC, hα, hb⟩ := exists_bound h1 n
  exact small_of_hits (fun O hO => meas_carpet_at h1.1 V c hO n) hC hα fun z δ R hδ hR hB => hb hV c hδ hR hB

end CriticalFK.P202
