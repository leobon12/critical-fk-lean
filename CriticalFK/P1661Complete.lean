import GMCTilings.Skorokhod.Topology
import BrownianMotion.StochasticIntegral.Cadlag

/-! P1661: the local J1 metric with logarithmic slopes is complete. A fast Cauchy sequence gives time changes of
summable distortion; their infinite composition converges, and the paths read along it converge locally uniformly. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1661
open GMCTilings

variable {d : ℕ}

/-- Locally uniform limits of càdlàg functions are càdlàg. -/
theorem cadlag_limit {E : Type*} [MetricSpace E] [CompleteSpace E] {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (hf : ∀ n, IsCadlag (f n)) (h : ∀ T : ℕ, TendstoUniformlyOn f g atTop (Iic (T:ℝ≥0))) : IsCadlag g := by
  have near : ∀ t : ℝ≥0, ∃ T : ℕ, t < T := fun t => exists_nat_gt t
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨T, hT⟩ := near t
    have h1 : Iic (T:ℝ≥0) ∈ 𝓝[>] t := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT)
    have h2 : TendstoUniformlyOnFilter f g atTop (𝓝[>] t) :=
      (h T).tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 h1)
    exact h2.tendsto_of_eventually_tendsto (.of_forall fun n => (hf n).1 t) ((h T).tendsto_at hT.le)
  · rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht
    · exact ⟨g 0, by simp⟩
    obtain ⟨T, hT⟩ := near t
    have h1 : Iic (T:ℝ≥0) ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT)
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    choose l hl using fun n => (hf n).2 t
    have hc : CauchySeq l := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (h T).uniformCauchySeqOn (ε/2) (half_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h3 : dist (l m) (l n) ≤ ε/2 := by
        refine le_of_tendsto ((hl m).dist (hl n)) ?_
        filter_upwards [h1] with s hs using (hN m hm n hn s hs).le
      linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    have h2 : TendstoUniformlyOnFilter f g atTop (𝓝[<] t) :=
      (h T).tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 h1)
    exact ⟨a, h2.tendsto_of_eventually_tendsto (.of_forall hl) ha⟩

/-- Composition of the first `n` time changes. -/
def comps (l : ℕ → ℝ≥0 ≃o ℝ≥0) : ℕ → (ℝ≥0 ≃o ℝ≥0)
  | 0 => OrderIso.refl _
  | n+1 => (comps l n).trans (l n)

theorem comps_slope {l : ℕ → ℝ≥0 ≃o ℝ≥0} (hl : ∀ n, timeDistortion (l n) ≤ ENNReal.ofReal ((1/2)^(n+1))) (n : ℕ)
    {s t : ℝ≥0} (h : t ≤ s) : Real.exp (-1) * ((s:ℝ)-t) ≤ (comps l n s : ℝ) - comps l n t ∧
      (comps l n s : ℝ) - comps l n t ≤ Real.exp 1 * ((s:ℝ)-t) := by
  have h0 : (0:ℝ) ≤ (s:ℝ)-t := sub_nonneg.2 (by exact_mod_cast h)
  have key : Real.exp (-(1-(1/2)^n)) * ((s:ℝ)-t) ≤ (comps l n s : ℝ) - comps l n t ∧
      (comps l n s : ℝ) - comps l n t ≤ Real.exp (1-(1/2)^n) * ((s:ℝ)-t) := by
    induction n with
    | zero => simp [comps]
    | succ n ih =>
      obtain ⟨a, b⟩ := slope_bounds (hl n) (by positivity) ((comps l n).monotone h)
      change _ ≤ ((l n (comps l n s) : ℝ≥0):ℝ) - l n (comps l n t) ∧ ((l n (comps l n s) : ℝ≥0):ℝ) - l n (comps l n t) ≤ _
      have p : (1:ℝ)-(1/2)^(n+1) = (1/2)^(n+1) + (1-(1/2)^n) := by ring
      constructor
      · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le).trans a)
        rw [p, neg_add, Real.exp_add, mul_assoc]
      · refine (b.trans (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le)).trans (le_of_eq ?_)
        rw [p, Real.exp_add, mul_assoc]
  have hq : (0:ℝ) ≤ (1/2)^n := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h0).trans key.1,
    key.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h0)⟩

theorem iso_zero (l : ℝ≥0 ≃o ℝ≥0) : l 0 = 0 := by simpa using l.map_bot

theorem comps_le {l : ℕ → ℝ≥0 ≃o ℝ≥0} (hl : ∀ n, timeDistortion (l n) ≤ ENNReal.ofReal ((1/2)^(n+1))) (n : ℕ)
    (t : ℝ≥0) : (comps l n t : ℝ) ≤ 3 * t := by
  have h := (comps_slope hl n (zero_le : 0 ≤ t)).2
  rw [iso_zero] at h
  have := Real.exp_one_lt_d9
  simp only [NNReal.coe_zero, sub_zero] at h
  nlinarith [NNReal.coe_nonneg t]

/-- One more time change moves little. -/
theorem comps_step {l : ℕ → ℝ≥0 ≃o ℝ≥0} (hl : ∀ n, timeDistortion (l n) ≤ ENNReal.ofReal ((1/2)^(n+1))) (n : ℕ)
    (t : ℝ≥0) : dist (comps l n t : ℝ) (comps l (n+1) t) ≤ 3 * t * (1/2)^n := by
  have h1 := abs_apply_sub_le (hl n) (by positivity) (comps l n t)
  have h2 : Real.exp ((1/2:ℝ)^(n+1)) - 1 ≤ (1/2)^n := by
    have h3 : |(1/2:ℝ)^(n+1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_le h3)).2
    rw [abs_of_nonneg (by positivity)] at h4
    calc _ ≤ _ := h4
      _ = _ := by ring
  rw [dist_comm, Real.dist_eq]
  change |((l n (comps l n t) : ℝ≥0):ℝ) - comps l n t| ≤ _
  refine h1.trans ?_
  have h5 := comps_le hl n t
  have h6 : 0 ≤ (1/2:ℝ)^n := by positivity
  calc _ ≤ (1/2:ℝ)^n * (comps l n t : ℝ) := by gcongr
    _ ≤ (1/2:ℝ)^n * (3*t) := by gcongr
    _ = _ := by ring

/-- The limit of the compositions, as a time change. -/
theorem exists_comp {l : ℕ → ℝ≥0 ≃o ℝ≥0} (hl : ∀ n, timeDistortion (l n) ≤ ENNReal.ofReal ((1/2)^(n+1))) :
    ∃ L : ℝ≥0 ≃o ℝ≥0, ∀ (n : ℕ) (t : ℝ≥0), |(comps l n t : ℝ) - L t| ≤ 6 * t * (1/2)^n := by
  have hs := fun t n => comps_step hl n t
  have hg : ∀ t : ℝ≥0, ∃ a : ℝ, Tendsto (fun n => (comps l n t : ℝ)) atTop (𝓝 a) := fun t =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) (3*t) (by norm_num) (hs t))
  choose F hF using hg
  have hF0 : ∀ t, 0 ≤ F t := fun t => ge_of_tendsto' (hF t) fun n => NNReal.coe_nonneg _
  have slope : ∀ {s t : ℝ≥0}, t ≤ s → Real.exp (-1) * ((s:ℝ)-t) ≤ F s - F t ∧ F s - F t ≤ Real.exp 1 * ((s:ℝ)-t) :=
    fun h => ⟨ge_of_tendsto' ((hF _).sub (hF _)) fun n => (comps_slope hl n h).1,
      le_of_tendsto' ((hF _).sub (hF _)) fun n => (comps_slope hl n h).2⟩
  let G : ℝ≥0 → ℝ≥0 := fun t => ⟨F t, hF0 t⟩
  have hG : ∀ t, (G t : ℝ) = F t := fun _ => rfl
  have hmono : StrictMono G := fun t s h => by
    have h1 : (0:ℝ) < (s:ℝ)-t := sub_pos.2 (by exact_mod_cast h)
    have h2 := (slope h.le).1
    have h3 := mul_pos (Real.exp_pos (-1)) h1
    rw [← NNReal.coe_lt_coe, hG, hG]; linarith
  have hcont : Continuous G := by
    have : LipschitzWith (Real.exp 1).toNNReal G := LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.coe_toNNReal _ (Real.exp_pos 1).le, NNReal.dist_eq, NNReal.dist_eq, hG, hG]
      rcases le_total t s with h | h
      · have h1 : (0:ℝ) ≤ (s:ℝ)-t := sub_nonneg.2 (by exact_mod_cast h)
        have h2 := slope h
        rw [abs_of_nonneg h1, abs_of_nonneg (le_trans (by positivity) h2.1)]; exact h2.2
      · have h1 : (0:ℝ) ≤ (t:ℝ)-s := sub_nonneg.2 (by exact_mod_cast h)
        have h2 := slope h
        rw [abs_sub_comm (F s), abs_sub_comm (s:ℝ), abs_of_nonneg h1, abs_of_nonneg (le_trans (by positivity) h2.1)]
        exact h2.2
    exact this.continuous
  have hz : G 0 = 0 := by
    apply NNReal.coe_injective
    rw [hG]
    refine tendsto_nhds_unique (hF 0) ?_
    simp [iso_zero]
  have hsurj : Function.Surjective G := fun y => by
    refine mem_range_of_exists_le_of_exists_ge hcont ⟨0, by simp [hz]⟩ ⟨3*y, ?_⟩
    have h1 := (slope (zero_le : 0 ≤ 3*y)).1
    have h2 : F 0 = 0 := by rw [← hG, hz]; rfl
    have h3 : (1:ℝ)/3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    rw [← NNReal.coe_le_coe, hG]
    rw [h2] at h1
    push_cast at h1
    nlinarith [NNReal.coe_nonneg y]
  refine ⟨hmono.orderIsoOfSurjective _ hsurj, fun n t => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto (1/2) (3*(t:ℝ)) (by norm_num) (hs t) (hF t) n
  rw [Real.dist_eq] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
  rfl

/-- A fast Cauchy sequence converges. -/
theorem fast_converges {u : ℕ → CadlagPath d} (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hl : ∀ n, timeDistortion (l n) ≤ ENNReal.ofReal ((1/2)^(n+1)))
    (hu : ∀ n : ℕ, ∀ t : ℝ≥0, (t:ℝ) ≤ n → (l n t : ℝ) ≤ n → dist (u n t) (u (n+1) (l n t)) < (1/2)^(n+1)) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨L, hL⟩ := exists_comp hl
  let y : ℕ → ℝ≥0 → BouRabeeGwynne.Euc d := fun n t => u n (comps l n t)
  have hy : ∀ n, IsCadlag (y n) := fun n =>
    (u n).cadlag.comp_of_monotone_of_continuous (comps l n).monotone (comps l n).continuous
  have step : ∀ (T n : ℕ), 3*T ≤ n → ∀ t : ℝ≥0, t ≤ T → dist (y n t) (y (n+1) t) ≤ (1/2)^(n+1) := by
    intro T n hn t ht
    have ht' : (t:ℝ) ≤ T := by exact_mod_cast ht
    have hn' : 3*(T:ℝ) ≤ n := by exact_mod_cast hn
    refine (hu n (comps l n t) ?_ ?_).le
    · linarith [comps_le hl n t]
    · change (comps l (n+1) t : ℝ) ≤ n
      linarith [comps_le hl (n+1) t]
  have hlim : ∀ t, ∃ a, Tendsto (fun n => y n t) atTop (𝓝 a) := fun t => by
    obtain ⟨T, hT⟩ := exists_nat_ge t
    refine ((cauchySeq_shift (3*T)).1 ?_) |> cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_geometric (1/2) 1 (by norm_num) fun n => ?_
    have := step T (n+3*T) (Nat.le_add_left _ _) t hT
    rw [show n+1+3*T = n+3*T+1 by ring]
    refine this.trans ?_
    rw [one_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  choose g hg using hlim
  have hbound : ∀ (T n : ℕ), 3*T ≤ n → ∀ t : ℝ≥0, t ≤ T → dist (y n t) (g t) ≤ (1/2)^n := by
    intro T n hn t ht
    have h1 := dist_le_of_le_geometric_of_tendsto₀ (f := fun k => y (n+k) t) (a := g t) (1/2) ((1/2)^(n+1))
      (by norm_num) (fun k => by
        have := step T (n+k) (by omega) t ht
        rw [← add_assoc]
        refine this.trans (le_of_eq ?_)
        rw [← pow_add]; congr 1; ring)
      ((hg t).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id))
    refine h1.trans (le_of_eq ?_)
    rw [pow_succ]; ring
  have hhalf : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgc : IsCadlag g := by
    refine cadlag_limit hy fun T => ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hhalf.eventually (gt_mem_nhds hε), eventually_ge_atTop (3*T)] with n h1 h2 t ht
    rw [dist_comm]
    exact (hbound T n h2 t ht).trans_lt h1
  let x : CadlagPath d := ⟨g ∘ L.symm, hgc.comp_of_monotone_of_continuous L.symm.monotone L.symm.continuous⟩
  refine ⟨x, CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (L.symm T)
  have hN' : ∀ t ≤ T, L.symm t ≤ N := fun t ht => (L.symm.monotone ht).trans hN
  have h6 : Tendsto (fun n : ℕ => 6*(N:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) := by simpa using hhalf.const_mul (6*(N:ℝ))
  filter_upwards [hhalf.eventually (gt_mem_nhds hε), h6.eventually (gt_mem_nhds hε), eventually_ge_atTop (3*N)]
    with n h1 h2 h3
  refine ⟨truncIso (L.symm.trans (comps l n)) T, abs_truncIso_sub_le fun t ht => ?_, fun t ht => ?_⟩
  · have h4 := hL n (L.symm t)
    rw [L.apply_symm_apply] at h4
    refine h4.trans (le_trans ?_ h2.le)
    have : ((L.symm t : ℝ≥0):ℝ) ≤ N := by exact_mod_cast hN' t ht
    gcongr
  · rw [truncIso_apply, truncFun_of_le _ ht]
    exact (hbound N n h3 (L.symm t) (hN' t ht)).trans h1.le

/-- **The local J1 metric is complete.** -/
instance complete : CompleteSpace (CadlagPath d) := by
  refine EMetric.complete_of_convergent_controlled_sequences
    (fun n => 2⁻¹^(n+1) * ENNReal.ofReal ((1/2)^(n+1)))
    (fun n => ENNReal.mul_pos (pow_ne_zero _ (by simp)) (ENNReal.ofReal_pos.2 (by positivity)).ne') fun u hu => ?_
  have h : ∀ n : ℕ, ∃ l : ℝ≥0 ≃o ℝ≥0, timeDistortion l ≤ ENNReal.ofReal ((1/2)^(n+1)) ∧
      ∀ t : ℝ≥0, (t:ℝ) ≤ n → (l t:ℝ) ≤ n → dist (u n t) (u (n+1) (l t)) < (1/2)^(n+1) := fun n =>
    CadlagPath.exists_close_of_levelDist_lt (pow_le_one₀ (by norm_num) (by norm_num))
      (CadlagPath.levelDist_lt_of_edist_lt (hu n n (n+1) le_rfl (Nat.le_succ n)))
  choose l h1 h2 using h
  exact fast_converges l h1 h2

end CriticalFK.P1661
#print axioms CriticalFK.P1661.complete
