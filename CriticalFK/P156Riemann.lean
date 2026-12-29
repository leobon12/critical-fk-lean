import CriticalFK.P156Step

/-! Grid sums of the means of the steps converge to the occupation integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {z : ℝ × ℝ} {a : Side} {ε C : ℝ}
  {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

/-- Riemann sums as integrals of step functions. -/
lemma lint_grid {δ : ℝ} (hδ : 0 < δ) (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∫⁻ s in Ico 0 (N * δ), f ⌊s / δ⌋₊ = ENNReal.ofReal δ * ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : (N : ℝ) * δ ≤ (N + 1 : ℕ) * δ := by push_cast; nlinarith
    have he : EqOn (fun s => f ⌊s / δ⌋₊) (fun _ => f N) (Ico (N * δ) ((N + 1 : ℕ) * δ)) := by
      intro s hs
      have h1 : (N : ℝ) ≤ s / δ := (le_div_iff₀ hδ).2 hs.1
      have h2 : s / δ < N + 1 := (div_lt_iff₀ hδ).2 (by simpa using hs.2)
      have : ⌊s / δ⌋₊ = N := (Nat.floor_eq_iff ((Nat.cast_nonneg N).trans h1)).2 ⟨h1, h2⟩
      simp only [this]
    rw [← Ico_union_Ico_eq_Ico (by positivity : (0 : ℝ) ≤ N * δ) hle,
      lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same), ih,
      setLIntegral_congr_fun measurableSet_Ico he, setLIntegral_const, Real.volume_Ico,
      Finset.sum_range_succ, mul_add]
    congr 1
    rw [mul_comm]; congr 2; push_cast; ring

lemma lint_grid' (T : ℝ≥0) (n : ℕ) (hT : 0 < T) (f : ℕ → ℝ≥0∞) :
    ∫⁻ s in Ioc (0 : ℝ) T, f ⌊s / mesh T n⌋₊ =
      ENNReal.ofReal (mesh T n) * ∑ k ∈ Finset.range (n + 1), f k := by
  have h := lint_grid (show (0 : ℝ) < mesh T n from mesh_pos hT n) f (n + 1)
  rw [mesh_mul] at h
  rw [← h]
  exact setLIntegral_congr Ico_ae_eq_Ioc.symm

lemma measurable_al (z : ℝ × ℝ) {Ψ : ℝ × ℝ → ℝ} (h : Measurable Ψ) :
    Measurable fun p : CadlagPath × ℝ≥0 =>
      if p ∈ Al z then ENNReal.ofReal (Ψ (z + p.1.val p.2)) else 0 :=
  Measurable.ite (measurableSet_Al z)
    (h.comp (measurable_const.add measurable_cadlag_evaluation)).ennreal_ofReal measurable_const

lemma measurable_gp (δ : ℝ≥0) : Measurable (gp δ) :=
  (measurable_from_top (f := fun k : ℕ => (k : ℝ≥0) * δ)).comp
    (Nat.measurable_floor.comp (measurable_id.div_const _))

/-- Sum over the grid with survival up to the left end. -/
theorem sum_left (hP : IsCauchyPairLaw P) (h : Test a ε C F G) (z : ℝ × ℝ) {T : ℝ≥0} (hT : 0 < T)
    (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ∫⁻ w, (if (w, (k : ℝ≥0) * mesh T n) ∈ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ∂P =
      ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, (if (w, gp (mesh T n) s) ∈ Al z then
        ENNReal.ofReal (st G (mesh T n) (z + w.val (gp (mesh T n) s)) / mesh T n) else 0) ∂volume ∂P := by
  set δ := mesh T n
  have hδ : 0 < δ := mesh_pos hT n
  have hd : (0 : ℝ) < δ := hδ
  have e1 : ∀ w : CadlagPath, ∫⁻ s in Ioc (0 : ℝ) T, (if (w, gp δ s) ∈ Al z then
      ENNReal.ofReal (st G δ (z + w.val (gp δ s)) / δ) else 0) =
      ∑ k ∈ Finset.range (n + 1), if (w, (k : ℝ≥0) * δ) ∈ Al z then
        ENNReal.ofReal (st G δ (z + w.val (k * δ))) else 0 := fun w => by
    have := lint_grid' T n hT fun k => if (w, (k : ℝ≥0) * δ) ∈ Al z then
      ENNReal.ofReal (st G δ (z + w.val (k * δ)) / δ) else 0
    refine this.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← ENNReal.ofReal_mul hd.le, mul_div_cancel₀ _ hd.ne']
    · exact mul_zero _
  simp only [e1]
  have mk : ∀ k : ℕ, Measurable fun w : CadlagPath => if (w, (k : ℝ≥0) * δ) ∈ Al z then
      ENNReal.ofReal (st G δ (z + w.val (k * δ))) else 0 := fun k =>
    (measurable_al z (h.measurable_st δ)).comp
      (measurable_id.prodMk measurable_const : Measurable fun w : CadlagPath => (w, (k : ℝ≥0) * δ))
  rw [lintegral_finsetSum _ fun k _ => mk k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k + 1 : ℕ) : ℝ≥0) * δ = k * δ + δ := by push_cast; ring
  rw [hk, al_step hP z (k * δ) δ (H := fun x => ENNReal.ofReal (G x)) h.cG.measurable.ennreal_ofReal]
  refine lintegral_congr fun w => ?_
  split_ifs
  · exact (ofReal_integral_eq_lintegral_ofReal (h.intble _ _) (.of_forall fun _ => (h.G0 _ _).1)).symm
  · rfl

/-- The limit of the grid sums. -/
def occ (P : Measure CadlagPath) (z : ℝ × ℝ) (T : ℝ≥0) (Ψ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, (if (w, s.toNNReal) ∈ Al z then
    ENNReal.ofReal (Ψ (z + w.val s.toNNReal)) else 0) ∂volume ∂P

/-- The integrand attached to the grid. -/
def stp (G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (w : CadlagPath) (s : ℝ) : ℝ≥0∞ :=
  if (w, gp δ s) ∈ Al z then ENNReal.ofReal (st G δ (z + w.val (gp δ s)) / δ) else 0

lemma Test.stp_le (h : Test a ε C F G) (z : ℝ × ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (w : CadlagPath) (s : ℝ) :
    stp G z δ w s ≤ ENNReal.ofReal (Kc ε C * K0) := by
  unfold stp
  split_ifs
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (show (0 : ℝ) < δ from hδ), mul_comm]
    exact h.st_le hδ _
  · exact zero_le

lemma Test.measurable_stp (h : Test a ε C F G) (z : ℝ × ℝ) (δ : ℝ≥0) :
    Measurable (Function.uncurry (stp G z δ)) :=
  (measurable_al z ((h.measurable_st δ).div_const _)).comp
    (measurable_fst.prodMk ((measurable_gp δ).comp measurable_snd))

lemma Test.stp_tendsto (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) {w : CadlagPath}
    (hw : ∀ s : ℝ≥0, (s : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ (w, s) ∈ Al z) :
    ∀ᵐ s : ℝ, 0 < s → Tendsto (fun n => stp G z (mesh T n) w s) atTop
      (𝓝 (if (w, s.toNNReal) ∈ Al z then ENNReal.ofReal (KG a G (z + w.val s.toNNReal)) else 0)) := by
  have hne : ∀ᵐ s : ℝ, s ≠ (quadrantExit (translatedPath z w)).toReal := by
    simp only [ae_iff, not_not, ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hne, path_gp (fun n => mesh_pos hT n) (mesh_zero T) w] with s hs1 hs2 hs3
  have hX := (hs2 hs3).const_add z
  have hg := (gp_tendsto (fun n => mesh_pos hT n) (mesh_zero T) hs3.le)
  unfold stp
  by_cases hA : (w, s.toNNReal) ∈ Al z
  · have hev : ∀ n, (w, gp (mesh T n) s) ∈ Al z := fun n => Al_mono (NNReal.coe_le_coe.1 (by
      rw [Real.coe_toNNReal s hs3.le]; exact gp_le (mesh_pos hT n) hs3.le)) hA
    simp only [hev, hA, ite_true]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (h.st_limit (fun n => mesh_pos hT n) (mesh_zero T) hX)
  · rw [ite_eq_right hA]
    have h1 : quadrantExit (translatedPath z w) ≤ s.toNNReal := not_lt.1 fun h' => hA ((hw _).1 h')
    have h2 : quadrantExit (translatedPath z w) < s.toNNReal := lt_of_le_of_ne h1 fun he => hs1 (by
      rw [he, ENNReal.coe_toReal, Real.coe_toNNReal s hs3.le])
    have h3 := (ENNReal.continuous_coe.tendsto s.toNNReal).comp (hg.mono_right inf_le_left)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3.eventually_const_lt h2] with n hn
    exact (ite_eq_right fun hh => lt_asymm hn ((hw _).2 hh)).symm

lemma Test.measurable_inner (h : Test a ε C F G) (z : ℝ × ℝ) (δ T : ℝ≥0) :
    Measurable fun w : CadlagPath => ∫⁻ s in Ioc (0 : ℝ) T, stp G z δ w s :=
  (h.measurable_stp z δ).lintegral_prod_right'

lemma Test.inner_le (h : Test a ε C F G) (z : ℝ × ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (T : ℝ≥0) (w : CadlagPath) :
    ∫⁻ s in Ioc (0 : ℝ) T, stp G z δ w s ≤ ENNReal.ofReal (Kc ε C * K0) * T := by
  refine (lintegral_mono fun s => h.stp_le z hδ w s).trans ?_
  simp

lemma Test.measurable_slice (h : Test a ε C F G) (z : ℝ × ℝ) (δ : ℝ≥0) (w : CadlagPath) :
    Measurable (stp G z δ w) := (h.measurable_stp z δ).of_uncurry_left

lemma Test.inner_tendsto (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) {w : CadlagPath}
    (hw : ∀ s : ℝ≥0, (s : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ (w, s) ∈ Al z) :
    Tendsto (fun n => ∫⁻ s in Ioc (0 : ℝ) T, stp G z (mesh T n) w s) atTop
      (𝓝 (∫⁻ s in Ioc (0 : ℝ) T, if (w, s.toNNReal) ∈ Al z then
        ENNReal.ofReal (KG a G (z + w.val s.toNNReal)) else 0)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (Kc ε C * K0))
    (fun n => h.measurable_slice z (mesh T n) w)
    (fun n => .of_forall fun s => h.stp_le z (mesh_pos hT n) w s) (by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  filter_upwards [ae_restrict_of_ae (h.stp_tendsto hT hw), ae_restrict_mem measurableSet_Ioc]
    with s hs1 hs2 using hs1 hs2.1

theorem riemann (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (h : Test a ε C F G)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, stp G z (mesh T n) w s ∂volume ∂P) atTop
      (𝓝 (occ P z T (KG a G))) := by
  have := hP.1
  unfold occ
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (Kc ε C * K0) * T)
    (fun n => h.measurable_inner z _ T) (fun n => .of_forall fun w => h.inner_le z (mesh_pos hT n) T w)
    ?_ ((alive_iff' hP hz).mono fun w hw => h.inner_tendsto hT hw)
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

/-- The path leaves the quadrant at its exit time. -/
lemma exit_out {w : CadlagPath} {t : ℝ≥0} (h : quadrantExit (translatedPath z w) = t) :
    z + w.val t ∉ positiveQuadrant := by
  intro hs
  have ho : IsOpen positiveQuadrant := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)
  have h1 : ∀ᶠ x in 𝓝[>] t, z + w.val x ∈ positiveQuadrant :=
    ((w.2.isRightContinuous t).const_add z).tendsto.eventually (ho.mem_nhds hs)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine absurd h (ne_of_gt ((ENNReal.coe_lt_coe.2 hb).trans_le (le_iInf fun r => ?_)))
  refine ENNReal.coe_le_coe.2 (not_lt.1 fun hr => r.2 ?_)
  rcases lt_trichotomy t r.1 with h' | h' | h'
  · exact hb' ⟨h', hr⟩
  · rw [← h']; exact hs
  · exact mem_quadrant_before_exit (by rw [h]; exact ENNReal.coe_lt_coe.2 h')

/-- The step during which the path leaves the quadrant is negligible. -/
theorem exit_step (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (h : Test a ε C F G)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), ∫⁻ w, (if (w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ∂P)
      atTop (𝓝 0) := by
  have := hP.1
  have mG : ∀ s t : ℝ≥0, Measurable fun w : CadlagPath => ENNReal.ofReal (G (z + w.val s, z + w.val t)) :=
    fun s t => (h.cG.measurable.comp (((measurable_val s).const_add z).prodMk
      ((measurable_val t).const_add z))).ennreal_ofReal
  have mA : ∀ s : ℝ≥0, MeasurableSet {w : CadlagPath | (w, s) ∈ Al z} := fun s =>
    (measurable_id.prodMk measurable_const : Measurable fun w : CadlagPath => (w, s)) (measurableSet_Al z)
  have mk : ∀ n k : ℕ, Measurable fun w : CadlagPath => if (w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0 :=
    fun n k => Measurable.ite ((mA _).inter (mA _).compl) (mG _ _) measurable_const
  simp only [← lintegral_finsetSum _ fun k _ => mk _ k]
  have key : ∀ᵐ w ∂P, ∀ n k : ℕ, ((w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z) → ∃ t : ℝ≥0,
        quadrantExit (translatedPath z w) = t ∧ 0 < t ∧ k = cell (mesh T n) t := by
    filter_upwards [alive_iff' hP hz] with w hw n k hk
    have h1 := (hw _).2 hk.1
    have h2 := not_lt.1 fun h' => hk.2 ((hw _).1 h')
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = quadrantExit (translatedPath z w) :=
      ⟨_, ENNReal.coe_toNNReal (h2.trans_lt ENNReal.coe_lt_top).ne⟩
    rw [← ht] at h1 h2
    have h1 := ENNReal.coe_lt_coe.1 h1
    have ht0 : 0 < t := zero_le.trans_lt h1
    exact ⟨t, ht.symm, ht0, (cell_unique ht0 h1 (ENNReal.coe_le_coe.1 h2)).symm⟩
  have h0 : 𝓝 (0 : ℝ≥0∞) = 𝓝 (∫⁻ _ : CadlagPath, 0 ∂P) := by rw [lintegral_zero]
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal C)
    (fun n => Finset.measurable_fun_sum _ fun k _ => mk n k) (fun n => ?_) (by simp) ?_
  · filter_upwards [key] with w hk
    have hle : ∀ k ∈ Finset.range (n + 1), (if (w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ≤
        if k = cell (mesh T n) (quadrantExit (translatedPath z w)).toNNReal then
          ENNReal.ofReal C else 0 := by
      intro k _
      split_ifs with h1 h2 h2
      · exact ENNReal.ofReal_le_ofReal (h.G0 _ _).2
      · obtain ⟨t, ht, -, hk'⟩ := hk n k h1
        exact absurd (by rw [ht, ENNReal.toNNReal_coe]; exact hk') h2
      · exact zero_le
      · exact zero_le
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_ite_eq']; split_ifs
    · exact le_rfl
    · exact zero_le
  filter_upwards [key] with w hk
  by_cases hfin : ∃ t : ℝ≥0, quadrantExit (translatedPath z w) = t ∧ 0 < t
  · obtain ⟨t, ht, ht0⟩ := hfin
    have hlim : Tendsto (fun n => ENNReal.ofReal (G (z + w.val (cell (mesh T n) t * mesh T n),
        z + w.val ((cell (mesh T n) t + 1 : ℕ) * mesh T n)))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp ((h.cG.tendsto _).comp
        (((cell_left hT w ht0).const_add z).prodMk_nhds ((cell_right hT w ht0).const_add z)))
      rwa [h.supp _ _ (exit_out ht), ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have hle : ∀ k ∈ Finset.range (n + 1), (if (w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ≤
        if k = cell (mesh T n) t then
          ENNReal.ofReal (G (z + w.val (cell (mesh T n) t * mesh T n),
            z + w.val ((cell (mesh T n) t + 1 : ℕ) * mesh T n))) else 0 := by
      intro k _
      split_ifs with h1 h2 h2
      · rw [h2]
      · obtain ⟨t', ht', -, hk'⟩ := hk n k h1
        have : t' = t := ENNReal.coe_injective (ht'.symm.trans ht)
        exact absurd (this ▸ hk') h2
      · exact zero_le
      · exact zero_le
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_ite_eq']; split_ifs
    · exact le_rfl
    · exact zero_le
  · refine tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun k _ => ite_eq_right fun h1 => ?_).symm
    obtain ⟨t, ht, ht0, -⟩ := hk n k h1
    exact hfin ⟨t, ht, ht0⟩

/-- Grid sums with survival up to the right end. -/
theorem riemann_right (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (h : Test a ε C F G)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), ∫⁻ w,
      (if (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∈ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ∂P)
      atTop (𝓝 (occ P z T (KG a G))) := by
  have hr := riemann hP hz h hT
  have he := exit_step hP hz h hT
  have hs := ENNReal.Tendsto.sub hr he (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hs
  refine hs.congr' ?_
  have hne : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (n + 1), ∫⁻ w, (if (w, (k : ℝ≥0) * mesh T n) ∈ Al z ∧
      (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∉ Al z then
        ENNReal.ofReal (G (z + w.val (k * mesh T n), z + w.val ((k + 1 : ℕ) * mesh T n))) else 0) ∂P ≠ ⊤ := by
    filter_upwards [he.eventually_lt_const ENNReal.zero_lt_top] with n hn using hn.ne
  filter_upwards [hne] with n hn
  unfold stp
  rw [← sum_left hP h z hT n]
  refine ENNReal.sub_eq_of_eq_add hn ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have mA : ∀ s : ℝ≥0, MeasurableSet {w : CadlagPath | (w, s) ∈ Al z} := fun s =>
    (measurable_id.prodMk measurable_const : Measurable fun w : CadlagPath => (w, s)) (measurableSet_Al z)
  have mG : ∀ s t : ℝ≥0, Measurable fun w : CadlagPath => ENNReal.ofReal (G (z + w.val s, z + w.val t)) :=
    fun s t => (h.cG.measurable.comp (((measurable_val s).const_add z).prodMk
      ((measurable_val t).const_add z))).ennreal_ofReal
  rw [← lintegral_add_left (Measurable.ite (mA _) (mG _ _) measurable_const)]
  refine lintegral_congr fun w => ?_
  have hmono : (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∈ Al z → (w, (k : ℝ≥0) * mesh T n) ∈ Al z :=
    Al_mono (mul_le_mul_left (Nat.cast_le.2 k.le_succ) _)
  by_cases h1 : (w, ((k + 1 : ℕ) : ℝ≥0) * mesh T n) ∈ Al z
  · simp only [h1, hmono h1, not_true, and_false, ite_true, ite_false, add_zero]
  · simp only [h1, not_false_eq_true, and_true, ite_false, zero_add]

end CriticalFK.P156
