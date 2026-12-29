import CriticalFK.P156Telescope

/-! The occupation bound for the killed generator of `S^q` (Fatou along grids). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

variable {P : Measure CadlagPath} {q η : ℝ}

lemma measurable_Lam (q : ℝ) : Measurable (Lam q) := by
  have a : Measurable fun p : (ℝ × ℝ) × ℝ => dL q p.1 p.2 / (2 * p.2 ^ 2) := by
    unfold dL
    have h1 := (measurable_GG q).comp (measurable_fst : Measurable (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
    have hu : Measurable fun p : (ℝ × ℝ) × ℝ => ((p.2, 0) : ℝ × ℝ) := measurable_snd.prodMk measurable_const
    have h2 := (measurable_GG q).comp (measurable_fst.add hu)
    have h3 := (measurable_GG q).comp (measurable_fst.sub hu)
    exact (h1.sub ((h2.add h3).div_const 2)).div (by fun_prop)
  have b : Measurable fun z => ∫ u, dL q z u / (2 * u ^ 2) :=
    (StronglyMeasurable.integral_prod_right' a.stronglyMeasurable).measurable
  have : Lam q = fun z => (∫ u, dL q z u / (2 * u ^ 2)) + ∫ u, dL q z.swap u / (2 * u ^ 2) := by
    funext z; unfold Lam; simp only [dR_eq]
  rw [this]
  exact b.add (b.comp measurable_swap)

/-- The step function in time attached to the drift. -/
def stepF (q η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (w : CadlagPath) (s : ℝ) : ℝ :=
  (gridIn η z δ ⌊s / δ⌋₊).indicator (fun w => drift q δ (z + w.val (⌊s / δ⌋₊ * δ)) / δ) w

lemma measurable_stepF (q η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) :
    Measurable (Function.uncurry (stepF q η z δ)) := by
  set g : ℕ × CadlagPath → ℝ := fun p => (gridIn η z δ p.1).indicator
      (fun w => drift q δ (z + w.val (p.1 * δ)) / δ) p.2 with hg
  have h : Measurable g := by
    refine measurable_from_prod_countable_right fun k => ?_
    simp only [hg]
    exact (((measurable_drift q δ).comp ((measurable_val _).const_add z)).div_const _).indicator
      (measurableSet_gridIn η z δ k)
  have h2 : Measurable fun p : CadlagPath × ℝ => (⌊p.2 / δ⌋₊, p.1) :=
    (Nat.measurable_floor.comp (measurable_snd.div_const _)).prodMk measurable_fst
  have e : Function.uncurry (stepF q η z δ) = g ∘ fun p : CadlagPath × ℝ => (⌊p.2 / δ⌋₊, p.1) := by
    funext p; simp only [Function.uncurry, stepF, Function.comp_apply, hg]
  rw [e]; exact h.comp h2

lemma stepF_bound (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1) {δ : ℝ≥0} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hC : 0 ≤ Cb q η) (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ) :
    |stepF q η z δ w s| ≤ Cb q η := by
  have hd : (0 : ℝ) < δ := hδ
  unfold stepF
  by_cases hw : w ∈ gridIn η z δ ⌊s / δ⌋₊
  · rw [indicator_of_mem hw, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact (drift_bound h0 hq h h1 hδ hδ1 (hw _ le_rfl)).trans_eq (mul_comm _ _)
  · rw [indicator_of_notMem hw, abs_zero]; exact hC

lemma stepF_integral (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1)
    (hC : 0 ≤ Cb q η) (z : ℝ × ℝ) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hδ1 : mesh T n ≤ 1) :
    ∫ p, Function.uncurry (stepF q η z (mesh T n)) p ∂P.prod (volume.restrict (Ioc (0 : ℝ) T)) ≤
      GG q z := by
  have := hP.1
  have hδ := mesh_pos hT n
  have hd : (0 : ℝ) < mesh T n := hδ
  have hi : Integrable (Function.uncurry (stepF q η z (mesh T n)))
      (P.prod (volume.restrict (Ioc (0 : ℝ) T))) :=
    .of_bound (measurable_stepF _ _ _ _).aestronglyMeasurable (Cb q η)
      (.of_forall fun p => stepF_bound h0 hq h h1 hδ hδ1 hC z p.1 p.2)
  rw [integral_prod_symm _ hi, ← intervalIntegral.integral_of_le T.coe_nonneg]
  have e : ∀ s : ℝ, ∫ w, Function.uncurry (stepF q η z (mesh T n)) (w, s) ∂P =
      (fun k : ℕ => (∫ w in gridIn η z (mesh T n) k, drift q (mesh T n) (z + w.val (k * mesh T n)) ∂P) /
        mesh T n) ⌊s / mesh T n⌋₊ := fun s => by
    simp only [Function.uncurry, stepF]
    rw [integral_indicator (measurableSet_gridIn _ _ _ _), integral_div]
  simp only [e]
  have g := (grid_sum hd (fun k : ℕ => (∫ w in gridIn η z (mesh T n) k,
    drift q (mesh T n) (z + w.val (k * mesh T n)) ∂P) / mesh T n) (n + 1)).2
  rw [mesh_mul] at g
  change ∫ s in (0 : ℝ)..T, _ = _ at g
  rw [g, ← Finset.sum_div, mul_div_cancel₀ _ hd.ne']
  exact sum_drift hP h0 hq h h1 hδ hδ1 z (n + 1)

/-- The path has stayed at distance `2η` from the axes. -/
def InB (η : ℝ) (z : ℝ × ℝ) : Set (CadlagPath × ℝ≥0) := {p | ∀ r ≤ p.2, z + p.1.val r ∈ Bx η}

lemma measurableSet_InB (η : ℝ) (z : ℝ × ℝ) : MeasurableSet (InB η z) :=
  measurableSet_stays (isClosed_Bx η) z

/-- The limit integrand. -/
def lim (q η : ℝ) (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ) : ℝ :=
  if (w, s.toNNReal) ∈ InB η z then Lam q (z + w.val s.toNNReal) else 0

lemma liminf_step (h0 : -1 < q) (hq : q ≤ 0) (hc : 0 ≤ cd q) (h : 0 < η) (h1 : η ≤ 1) (z : ℝ × ℝ)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (hC : 0 ≤ Cb q η)
    (w : CadlagPath) : ∀ᵐ s : ℝ, 0 < s → ENNReal.ofReal (lim q η z w s) + ENNReal.ofReal (Cb q η) ≤
      liminf (fun n => ENNReal.ofReal (stepF q η z (δ n) w s + Cb q η)) atTop := by
  filter_upwards [path_gp hδ hδ0 w] with s hs hs0
  have hX : Tendsto (fun n => z + w.val (gp (δ n) s)) atTop (𝓝 (z + w.val s.toNNReal)) :=
    (hs hs0).const_add z
  set x := z + w.val s.toNNReal with hx
  -- the drift at points in the box
  have hD : x ∈ Bx η → Tendsto (fun n => drift q (δ n)
      (if z + w.val (gp (δ n) s) ∈ Bx η then z + w.val (gp (δ n) s) else x) / δ n) atTop
        (𝓝 (Lam q x)) := fun hxB => by
    refine drift_limit h0 hq h h1 hδ hδ0 (fun n => ?_) ?_
    · split_ifs with h' <;> assumption
    · exact Tendsto.if (hX.mono_left inf_le_left) tendsto_const_nhds
  -- lower envelope
  suffices H : ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 (lim q η z w s)) ∧
      ∀ᶠ n in atTop, L n ≤ stepF q η z (δ n) w s by
    obtain ⟨L, hL, hle⟩ := H
    have hln : 0 ≤ lim q η z w s := by
      unfold lim; split_ifs with h'
      · exact Lam_nonneg h0 hq hc (Bx_sub h (h' _ le_rfl))
      · rfl
    rw [← ENNReal.ofReal_add hln hC]
    have ht : Tendsto (fun n => ENNReal.ofReal (L n + Cb q η)) atTop
        (𝓝 (ENNReal.ofReal (lim q η z w s + Cb q η))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hL.add_const _)
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (hle.mono fun n hn => ENNReal.ofReal_le_ofReal (by linarith))
  by_cases hin : (w, s.toNNReal) ∈ InB η z
  · have hxB : x ∈ Bx η := hin _ le_rfl
    refine ⟨_, ?_, .of_forall fun n => le_rfl⟩
    rw [lim, ite_eq_left hin]
    refine (hD hxB).congr fun n => ?_
    have hg : ∀ k ≤ ⌊s / δ n⌋₊, z + w.val (k * δ n) ∈ Bx η := fun k hk => hin _ <| by
      have a : (k : ℝ≥0) * δ n ≤ gp (δ n) s := mul_le_mul_left (Nat.cast_le.2 hk) _
      refine a.trans (NNReal.coe_le_coe.1 ?_)
      change (gp (δ n) s : ℝ) ≤ s.toNNReal
      rw [Real.coe_toNNReal s hs0.le]; exact gp_le (hδ n) hs0.le
    rw [ite_eq_left (show z + w.val (gp (δ n) s) ∈ Bx η from hg _ le_rfl), stepF,
      indicator_of_mem (show w ∈ gridIn η z (δ n) _ from hg)]
    rfl
  · rw [lim, ite_eq_right hin]
    by_cases hxB : x ∈ Bx η
    · refine ⟨fun n => min 0 (drift q (δ n)
        (if z + w.val (gp (δ n) s) ∈ Bx η then z + w.val (gp (δ n) s) else x) / δ n), ?_,
        .of_forall fun n => ?_⟩
      · have := (tendsto_const_nhds (x := (0 : ℝ))).min (hD hxB)
        rwa [min_eq_left (Lam_nonneg h0 hq hc (Bx_sub h hxB))] at this
      · unfold stepF
        by_cases hg : w ∈ gridIn η z (δ n) ⌊s / δ n⌋₊
        · beta_reduce
          rw [indicator_of_mem hg, ite_eq_left (show z + w.val (gp (δ n) s) ∈ Bx η from hg _ le_rfl)]
          exact min_le_right _ _
        · rw [indicator_of_notMem hg]; exact min_le_left _ _
    · refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
      filter_upwards [hX.eventually ((isClosed_Bx η).isOpen_compl.mem_nhds hxB)] with n hn
      unfold stepF
      rw [indicator_of_notMem (show w ∉ gridIn η z (δ n) ⌊s / δ n⌋₊ from fun hg => hn (hg _ le_rfl))]

lemma step_upper (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1)
    (hC : 0 ≤ Cb q η) (z : ℝ × ℝ) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hδ1 : mesh T n ≤ 1) :
    ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (stepF q η z (mesh T n) w s + Cb q η) ∂volume ∂P ≤
      ENNReal.ofReal (GG q z) + ENNReal.ofReal (Cb q η) * T := by
  have := hP.1
  have hδ := mesh_pos hT n
  set ν := P.prod (volume.restrict (Ioc (0 : ℝ) T)) with hν
  have hi : Integrable (Function.uncurry (stepF q η z (mesh T n))) ν :=
    .of_bound (measurable_stepF _ _ _ _).aestronglyMeasurable (Cb q η)
      (.of_forall fun p => stepF_bound h0 hq h h1 hδ hδ1 hC z p.1 p.2)
  have hc : Integrable (fun _ : CadlagPath × ℝ => Cb q η) ν := integrable_const _
  have h2 : ∀ p : CadlagPath × ℝ, 0 ≤ Function.uncurry (stepF q η z (mesh T n)) p + Cb q η := fun p => by
    have := (abs_le.1 (stepF_bound h0 hq h h1 hδ hδ1 hC z p.1 p.2)).1
    change 0 ≤ stepF q η z (mesh T n) p.1 p.2 + Cb q η; linarith
  have e := ofReal_integral_eq_lintegral_ofReal (hi.add hc) (.of_forall h2)
  have m : Measurable fun p : CadlagPath × ℝ =>
      ENNReal.ofReal (stepF q η z (mesh T n) p.1 p.2 + Cb q η) :=
    ((measurable_stepF q η z (mesh T n)).add_const _).ennreal_ofReal
  have e3 := lintegral_prod (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) T)) _ m.aemeasurable
  refine (e3.symm.trans e.symm).trans_le ?_
  have hu : ν.real univ = T := by
    rw [hν, measureReal_def, ← univ_prod_univ, Measure.prod_prod]; simp
  have e2 : ∫ p, (Function.uncurry (stepF q η z (mesh T n)) p + Cb q η) ∂ν =
      (∫ p, Function.uncurry (stepF q η z (mesh T n)) p ∂ν) + T * Cb q η := by
    rw [integral_add hi hc, integral_const, hu, smul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal (e2.trans_le (add_le_add_left
    (stepF_integral hP h0 hq h h1 hC z hT hδ1) _))).trans ?_
  rw [ENNReal.ofReal_add (GG_nonneg q z) (by positivity), mul_comm (T : ℝ),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_coe_nnreal]

lemma measurable_innerF (q η : ℝ) (z : ℝ × ℝ) (δ T : ℝ≥0) : Measurable fun w : CadlagPath =>
    ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (stepF q η z δ w s + Cb q η) := by
  have m : Measurable fun p : CadlagPath × ℝ => ENNReal.ofReal (stepF q η z δ p.1 p.2 + Cb q η) :=
    ((measurable_stepF q η z δ).add_const _).ennreal_ofReal
  exact m.lintegral_prod_right'

lemma inner_liminf (h0 : -1 < q) (hq : q ≤ 0) (hc : 0 ≤ cd q) (h : 0 < η) (h1 : η ≤ 1) (z : ℝ × ℝ)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (hC : 0 ≤ Cb q η) (T : ℝ≥0)
    (w : CadlagPath) :
    ∫⁻ s in Ioc (0 : ℝ) T, (ENNReal.ofReal (lim q η z w s) + ENNReal.ofReal (Cb q η)) ≤
      liminf (fun n => ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (stepF q η z (δ n) w s + Cb q η)) atTop := by
  have m : ∀ n, Measurable fun s : ℝ => ENNReal.ofReal (stepF q η z (δ n) w s + Cb q η) := fun n =>
    (((measurable_stepF q η z (δ n)).comp (measurable_prodMk_left (x := w))).add_const _).ennreal_ofReal
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le m)
  filter_upwards [ae_restrict_of_ae (liminf_step h0 hq hc h h1 z hδ hδ0 hC w),
    ae_restrict_mem measurableSet_Ioc] with s hs hs' using hs hs'.1

/-- Occupation bound up to time `T`, at distance `2η` from the axes. -/
theorem green_box (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (hc : 0 ≤ cd q) (h : 0 < η)
    (h1 : η ≤ 1) (z : ℝ × ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (lim q η z w s) ∂volume ∂P ≤ ENNReal.ofReal (GG q z) := by
  have := hP.1
  have hC : 0 ≤ Cb q η := by
    have := (abs_nonneg _).trans (drift_bound h0 hq h h1 one_pos le_rfl
      (z := (2 * η, 2 * η)) ⟨le_rfl, le_rfl⟩)
    simpa using this
  obtain ⟨m, hm⟩ := exists_nat_ge T
  have hδ1 : ∀ n, mesh T (n + m) ≤ 1 := fun n => by
    change T / _ ≤ 1
    refine div_le_one_of_le₀ (hm.trans ?_) zero_le
    push_cast; exact (le_add_self).trans le_self_add
  have main := (lintegral_mono fun w => inner_liminf h0 hq hc h h1 z (δ := fun n => mesh T (n + m))
    (fun n => mesh_pos hT _) ((mesh_zero T).comp (tendsto_add_atTop_nat m)) hC T w :
      ∫⁻ w, _ ∂P ≤ ∫⁻ w, _ ∂P).trans (lintegral_liminf_le fun n => measurable_innerF q η z _ T)
  have hup : liminf (fun n => ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T,
      ENNReal.ofReal (stepF q η z (mesh T (n + m)) w s + Cb q η) ∂volume ∂P) atTop ≤
      ENNReal.ofReal (GG q z) + ENNReal.ofReal (Cb q η) * T :=
    liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (step_upper hP h0 hq h h1 hC z hT (hδ1 n))
  have e3 : ∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T,
      (ENNReal.ofReal (lim q η z w s) + ENNReal.ofReal (Cb q η)) ∂volume ∂P =
      (∫⁻ w, ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (lim q η z w s) ∂volume ∂P) +
        ENNReal.ofReal (Cb q η) * T := by
    simp only [lintegral_add_right _ measurable_const]
    simp
  have h4 := e3.symm.trans_le (main.trans hup)
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.coe_ne_top)).1 h4

lemma measurable_lim (q η : ℝ) (z : ℝ × ℝ) : Measurable (Function.uncurry (lim q η z)) := by
  have ht : Measurable fun p : CadlagPath × ℝ => (p.1, p.2.toNNReal) :=
    measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)
  exact Measurable.ite (ht (measurableSet_InB η z))
    ((measurable_Lam q).comp ((measurable_cadlag_evaluation.comp ht).const_add z)) measurable_const

/-- **Occupation bound** before the exit from the quadrant. -/
theorem green (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (hc : 0 ≤ cd q) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) :
    ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), (if (s.toNNReal : ℝ≥0∞) < quadrantExit (translatedPath z w) then
      ENNReal.ofReal (Lam q (z + w.val s.toNNReal)) else 0) ∂volume ∂P ≤ ENNReal.ofReal ((z.1 + z.2) ^ q) := by
  set G : ℕ → CadlagPath → ℝ → ℝ≥0∞ := fun j w s => (Ioc (0 : ℝ) ((j + 1 : ℕ) : ℝ≥0)).indicator
    (fun s => ENNReal.ofReal (lim q (1 / ((j : ℝ) + 1)) z w s)) s with hG
  have hmG : ∀ j, Measurable (Function.uncurry (G j)) := fun j =>
    ((measurable_lim q _ z).ennreal_ofReal).indicator (measurable_snd measurableSet_Ioc)
  have hanti : ∀ {i j : ℕ}, i ≤ j → Bx (1 / ((i : ℝ) + 1)) ⊆ Bx (1 / ((j : ℝ) + 1)) := fun hij y hy => by
    have : 1 / ((_ : ℝ) + 1) ≤ 1 / ((_ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2 hij) 1)
    exact ⟨le_trans (by linarith) hy.1, le_trans (by linarith) hy.2⟩
  have hGm : ∀ w s, Monotone fun j => G j w s := fun w s i j hij => by
    simp only [hG, indicator]
    by_cases hs : s ∈ Ioc (0 : ℝ) ((i + 1 : ℕ) : ℝ≥0)
    · have hs' : s ∈ Ioc (0 : ℝ) ((j + 1 : ℕ) : ℝ≥0) := ⟨hs.1, hs.2.trans (by
        push_cast; exact add_le_add_left (Nat.cast_le.2 hij) 1)⟩
      rw [ite_eq_left hs, ite_eq_left hs']
      refine ENNReal.ofReal_le_ofReal ?_
      unfold lim
      by_cases hb : (w, s.toNNReal) ∈ InB (1 / ((i : ℝ) + 1)) z
      · rw [ite_eq_left hb, ite_eq_left (show (w, s.toNNReal) ∈ InB (1 / ((j : ℝ) + 1)) z from
          fun r hr => hanti hij (hb r hr))]
      · rw [ite_eq_right hb]; split_ifs with hb'
        · exact Lam_nonneg h0 hq hc (Bx_sub (by positivity) (hb' _ le_rfl))
        · rfl
    · rw [ite_eq_right hs]; exact zero_le
  have hbound : ∀ j, ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), G j w s ∂volume ∂P ≤ ENNReal.ofReal ((z.1 + z.2) ^ q) := by
    intro j
    have := green_box hP h0 hq hc (η := 1 / ((j : ℝ) + 1)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) z
      (T := ((j + 1 : ℕ) : ℝ≥0)) (by positivity)
    rw [GG, ite_eq_left hz] at this
    refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) this
    simp only [hG]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Ioi_self]
  calc _ ≤ ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), ⨆ j, G j w s ∂volume ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [alive_iff hP hz] with w hw
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        split_ifs with hlt
        · obtain ⟨j, hj⟩ := (hw _).1 hlt
          obtain ⟨i, hi⟩ := exists_nat_ge s
          have hs0 : (0 : ℝ) < s := hs
          refine le_trans ?_ (le_iSup _ (max i j))
          simp only [hG]
          rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) ((max i j + 1 : ℕ) : ℝ≥0) from ⟨hs0, by
            have : (i : ℝ) ≤ (max i j : ℕ) := Nat.cast_le.2 (le_max_left _ _)
            push_cast at this ⊢; linarith⟩), lim, ite_eq_left]
          exact fun r hr => hanti (le_max_right i j) ⟨(hj r hr).1, (hj r hr).2⟩
        · exact zero_le
    _ = ⨆ j, ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), G j w s ∂volume ∂P := by
        have e : ∀ w, ∫⁻ s in Ioi (0 : ℝ), ⨆ j, G j w s = ⨆ j, ∫⁻ s in Ioi (0 : ℝ), G j w s := fun w =>
          lintegral_iSup (fun j => (hmG j).comp measurable_prodMk_left) fun i j hij s => hGm w s hij
        simp only [e]
        exact lintegral_iSup (fun j => (hmG j).lintegral_prod_right') fun i j hij w =>
          lintegral_mono fun s => hGm w s hij
    _ ≤ _ := iSup_le hbound

end CriticalFK.P156
