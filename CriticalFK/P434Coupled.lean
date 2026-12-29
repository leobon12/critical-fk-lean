import CriticalFK.P434Step
import CriticalFK.P434Tail

/-! P434, part 10: the coupling. On one probability space, with exact laws, almost surely the line with the far mark `-x n` equals the limit line up
to a time after which both stay outside a given ball, for all large `n`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_3Fin (Reads Big Back Tight measurableSet_big measurableSet_back measurableSet_tight_at measurable_stage_drive)

/-- The curve `c` is the path of a stage which equals `a` until both have left the ball of radius `r` for ever. -/
def Close (r : ℝ) (a : Stage) (c : Curve) : Prop :=
  ∃ b : Stage, b.path = c ∧ b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = ⊤ ∧
    ∃ t : ℝ≥0, (∀ u ≤ t, b.η u = a.η u) ∧ ∀ u, t ≤ u → r ≤ ‖b.η u‖ ∧ r ≤ ‖a.η u‖

/-- The parameters for the radius `m+1`: times, sizes, and the level of the gaps. -/
structure Par (m : ℕ) where
  s : ℝ≥0
  t : ℝ≥0
  N : ℝ
  K : ℝ
  M : ℝ
  hst : s < t
  hM : 0 < M
  back : stageLaw 4 wBase (Back (m + 1) s) ≤ (2⁻¹ : ℝ≥0∞) ^ m
  big : stageLaw 4 wBase (Big N s) ≤ (2⁻¹ : ℝ≥0∞) ^ m
  tight : stageLaw 4 wBase (Stage.toDrive ⁻¹' Tight K t) ≤ (2⁻¹ : ℝ≥0∞) ^ m
  big' : stageLaw 4 wBase (Big M t) ≤ (2⁻¹ : ℝ≥0∞) ^ m
  bad : ∀ v : Word, v.legal → Mild v → ∀ S : Set Past, MeasurableSet S →
    stageLaw 4 v (past t ⁻¹' S ∩ Bad v t K (4 * (m + 1) + (24 * N + 8 * √s) + N + 1)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * stageLaw 4 v (past t ⁻¹' S)

theorem exists_par (m : ℕ) : Nonempty (Par m) := by
  have hr := N5_2.ready_of_legal base_legal
  have := StageLaw.isProbabilityMeasure_stageLaw ord4.1 hr.1
  have hf := life_top base_legal
  have hc : ∀ᵐ a ∂stageLaw 4 wBase, N8_3Fin.Cont a := hf.mono fun a h => N8_3Fin.cont_of h.1
  have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ m := ENNReal.pow_pos (by simp) m
  obtain ⟨s, hs⟩ := N8_3Fin.exists_back (hf.mono fun a h hl => N2_8Transfer.tendsto_norm_of_pole (h.1.gen.2.2.2 hl)) ((m : ℝ) + 1) hε
  obtain ⟨N, hN⟩ := N8_3Fin.exists_big hc s hε
  obtain ⟨K, hK0, hK⟩ := bad_small (4 * (m + 1) + (24 * (N : ℝ) + 8 * √s) + N + 1) (show (0 : ℝ) < (1 / 2) ^ m by positivity)
  obtain ⟨t, hst, hT⟩ := N8_3Fin.exists_sep ord4.1 inner_ordered (fun s => by
    cases s
    · show (-2 : ℝ) < ∑ i : Fin 0, _
      simp
    · show (-2 : ℝ) < ∑ i : Fin 1, (([(0, -1)] : List (ℝ × ℝ)).get i).2
      rw [Fin.sum_univ_one]; norm_num) hK0 hε s
  obtain ⟨M, hM⟩ := N8_3Fin.exists_big hc t hε
  exact ⟨⟨s, t, N, K, M + 1, hst, by positivity, hs, hN _ le_rfl, hT, hM _ (by linarith), fun v hv hm S hS =>
    hK v hm t (lt_of_le_of_lt bot_le hst) ((life_top hv).mono fun a h => by rw [h.2]; exact ENNReal.coe_lt_top) S hS⟩⟩

/-- **The coupling.** -/
theorem coupled {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (hl : Tendsto x atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (A : Ω → Stage) (W : ℕ → Ω → Curve),
      (Measurable A ∧ P.map A = stageLaw 4 wBase) ∧ (∀ n, Measurable (W n) ∧ P.map (W n) = chordal 4 (wFar (-(x n)))) ∧
      ∀ᵐ ω ∂P, (N7_3Fin.Facts wBase (A ω) ∧ (A ω).life = ⊤) ∧ ∀ r : ℝ, ∀ᶠ n in atTop, Close r (A ω) (W n ω) := by
  classical
  have hr := N5_2.ready_of_legal base_legal
  have hx' : ∀ n, -(x n) < 0 := fun n => neg_lt_zero.2 (hx n)
  obtain ⟨Ω, mΩ, P, hP, X, Z, hX, hXl, -, hZ, hZ1, hZ2, hY⟩ := far_all ord4.1 hr
  have hXa : ∀ {p : Stage → Prop}, (∀ᵐ a ∂stageLaw 4 wBase, p a) → ∀ᵐ ω ∂P, p (X ω) := fun h => ae_of_ae_map hX.aemeasurable (hXl ▸ h)
  have hf := life_top base_legal
  set p : ∀ m, Par m := fun m => (exists_par m).some with hpdef
  -- the densities, for each radius and along a diagonal
  have hlim : ∀ m, ∀ᵐ ω ∂P, Tendsto (fun n => Z (p m).M (-(x n)) ω) atTop (𝓝 1) := fun m => by
    refine ae_tendsto_one (P := P) (C := farC 4 (p m).M) (u := fun n => (x n)⁻¹) (fun n => hZ _ _)
      (fun n => (inv_pos.2 (hx n)).le) (tendsto_inv_atTop_zero.comp hl) (farC_nonneg _ _) (fun n => ?_) fun i j => ?_
    · have := hZ1 (p m).M (-(x n)) (hx' n)
      rwa [neg_neg] at this
    · have := hZ2 (p m).M (-(x i)) (-(x j)) (hx' i) (hx' j)
      rwa [neg_neg, neg_neg] at this
  obtain ⟨m, hm, hmp, hmZ⟩ := diagonal P (Z := fun m n => Z (p m).M (-(x n))) (fun m n => hZ _ _) hlim
    (p := fun m n => 14 * (p m).M + 2 ≤ x n) fun m => hl.eventually_ge_atTop _
  -- the readers
  have hrd : ∀ n, ∃ G, Reads 4 (wFar (-(x n))) G := fun n => N8_1Fin.reader ord4 (N5_2.ready_of_legal (far_legal (hx' n)))
  choose G hG using hrd
  -- the kernels
  have hker : ∀ n, ∃ g : Kernel Ω Curve, (∀ ω, g ω univ ≤ 1) ∧ (P ⊗ₘ g).map Prod.snd ≤ chordal 4 (wFar (-(x n))) ∧
      (∀ᵐ y ∂P ⊗ₘ g, past (p (m n)).t (X y.1) = past (p (m n)).t (G n y.2) ∧
        G n y.2 ∉ Bad (wFar (-(x n))) (p (m n)).t (p (m n)).K (4 * ((m n : ℝ) + 1) + (24 * (p (m n)).N + 8 * √(p (m n)).s) + (p (m n)).N + 1)) ∧
      (14 * (p (m n)).M + 2 ≤ x n → ∀ᵐ ω ∂P, X ω ∉ Big (p (m n)).M (p (m n)).t → 0 < Z (p (m n)).M (-(x n)) ω →
        min 1 (ENNReal.ofReal (Z (p (m n)).M (-(x n)) ω)) * (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (m n))) ≤ g ω univ) := fun n => by
    by_cases hq : 14 * (p (m n)).M + 2 ≤ x n
    · obtain ⟨Y, hYm, hYl, hYa⟩ := hY (p (m n)).M (-(x n)) (p (m n)).hM (by linarith) (N5_2.ready_of_legal (far_legal (hx' n)))
      obtain ⟨g, g1, g2, g3, g4⟩ := step_kernel (P := P) (v := wFar (-(x n))) (far_ordered (hx' n)) (t := (p (m n)).t) (R := (p (m n)).M)
        ((p (m n)).bad _ (far_legal (hx' n)) (far_mild (hx' n))) (hG n) hX hYm (hZ (p (m n)).M (-(x n)))
        (hXa (p := fun a => N8_3Fin.Cont a ∧ a.life = ⊤) (hf.mono fun a h => ⟨N8_3Fin.cont_of h.1, h.2⟩)) hYl (hYa.mono fun ω h => h.2)
      exact ⟨g, g1, g2, g3, fun _ => g4⟩
    · refine ⟨0, fun ω => by simp, ?_, ?_, fun h => absurd h hq⟩
      · rw [Measure.compProd_zero_right, Measure.map_zero]; exact Measure.zero_le _
      · rw [Measure.compProd_zero_right]; rw [ae_zero]; exact Filter.mem_bot
  choose g g1 g2 g3 g4 using hker
  -- the good events of the limit line
  have hBC : ∀ {S : ℕ → Set Stage}, (∀ i, stageLaw 4 wBase (S i) ≤ (2⁻¹ : ℝ≥0∞) ^ i) → ∀ᵐ a ∂stageLaw 4 wBase, ∀ᶠ i in atTop, a ∉ S i :=
    fun h => ae_eventually_notMem (ne_top_of_le_ne_top (by simp [ENNReal.tsum_geometric]) (ENNReal.tsum_le_tsum h))
  have e1 := hBC fun i => (p i).back
  have e2 := hBC fun i => (p i).big
  have e3 := hBC fun i => (p i).tight
  have e4 := hBC fun i => (p i).big'
  have hg4 : ∀ n, ∀ᵐ ω ∂P, 14 * (p (m n)).M + 2 ≤ x n → X ω ∉ Big (p (m n)).M (p (m n)).t → 0 < Z (p (m n)).M (-(x n)) ω →
      min 1 (ENNReal.ofReal (Z (p (m n)).M (-(x n)) ω)) * (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (m n))) ≤ g n ω univ := fun n => by
    by_cases hq : 14 * (p (m n)).M + 2 ≤ x n
    · exact (g4 n hq).mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hq
  -- the masses tend to 1
  have hmass : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω univ) atTop (𝓝 1) := by
    filter_upwards [hXa e4, hmZ, ae_all_iff.2 hg4] with ω h1 h2 h3
    have h4 : Tendsto (fun n => min 1 (ENNReal.ofReal (Z (p (m n)).M (-(x n)) ω)) * (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (m n)))) atTop (𝓝 1) := by
      have a1 : Tendsto (fun n => min 1 (ENNReal.ofReal (Z (p (m n)).M (-(x n)) ω))) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min (ENNReal.tendsto_ofReal h2)
        rwa [ENNReal.ofReal_one, min_self] at this
      have a2 : Tendsto (fun n => 1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (m n))) atTop (𝓝 1) := by
        have b1 : Tendsto (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m n))) atTop (𝓝 0) := by
          have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hm)
          rwa [ENNReal.ofReal_zero] at this
        have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) b1 (Or.inl ENNReal.one_ne_top)
        rwa [tsub_zero] at this
      have := ENNReal.Tendsto.mul a1 (Or.inl one_ne_zero) a2 (Or.inl one_ne_zero)
      rwa [one_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 tendsto_const_nhds ?_ (Eventually.of_forall fun n => g1 n ω)
    filter_upwards [hm.eventually h1, hmp, h2.eventually (lt_mem_nhds one_pos)] with n n1 n2 n3
    exact h3 n n2 n1 n3
  -- the coupling
  have hνp : ∀ n, IsProbabilityMeasure (chordal 4 (wFar (-(x n)))) := fun n => StageLaw.isProbabilityMeasure_chordal ord4.1 (far_ordered (hx' n))
  obtain ⟨Ω', mΩ', P', hP', π, W, hπ, hW, hev⟩ := couple_kernel P (ν := fun n => chordal 4 (wFar (-(x n)))) g1 g2 hmass g3
  refine ⟨Ω', mΩ', P', hP', X ∘ π, W, ⟨hX.comp hπ.measurable, ?_⟩, hW, ?_⟩
  · rw [← Measure.map_map hX hπ.measurable, hπ.map_eq, hXl]
  have hre : ∀ n, ∀ᵐ c ∂chordal 4 (wFar (-(x n))), (G n c).path = c ∧ N7_3Fin.Facts (wFar (-(x n))) (G n c) ∧ (G n c).life = ⊤ ∧
      ∀ i, N15_1.RestartTraceAt (wFar (-(x n))) (p i).t (G n c) := fun n => by
    have h1 := life_top (far_legal (hx' n))
    rw [← (hG n).2.1] at h1
    have h2 := ae_all_iff.2 fun i => N8_3Fin.ae_restart ord4.1 (far_ordered (hx' n)) (hG n) (lt_of_le_of_lt bot_le (p i).hst)
    filter_upwards [(hG n).2.2, ae_of_ae_map (hG n).1.aemeasurable h1, h2] with c c1 c2 c3
    exact ⟨c1.1, c1.2, c2.2, fun i => c3 i (by rw [c2.2]; exact ENNReal.coe_lt_top)⟩
  have hre' : ∀ᵐ ω ∂P', ∀ n, (G n (W n ω)).path = W n ω ∧ N7_3Fin.Facts (wFar (-(x n))) (G n (W n ω)) ∧ (G n (W n ω)).life = ⊤ ∧
      ∀ i, N15_1.RestartTraceAt (wFar (-(x n))) (p i).t (G n (W n ω)) :=
    ae_all_iff.2 fun n => ae_of_ae_map (hW n).1.aemeasurable ((hW n).2 ▸ hre n)
  have hπa : ∀ {q : Stage → Prop}, (∀ᵐ a ∂stageLaw 4 wBase, q a) → ∀ᵐ ω ∂P', q (X (π ω)) := fun h =>
    hπ.quasiMeasurePreserving.ae (hXa h)
  filter_upwards [hev, hre', hπa hf, hπa e1, hπa e2, hπa e3] with ω h1 h2 h3 h4 h5 h6
  refine ⟨h3, fun r => ?_⟩
  filter_upwards [h1, hm.eventually h4, hm.eventually h5, hm.eventually h6,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop r] with n n1 n4 n5 n6 n7
  obtain ⟨b1, b2, b3, b4⟩ := h2 n
  obtain ⟨c1, c2⟩ := close_of (R := (m n : ℝ) + 1) h3.1 h3.2 b2 b3 (p (m n)).hst (b4 _) n1.1 n1.2 n4 n5 n6 (by linarith) (by positivity)
  have n7' : r ≤ (m n : ℝ) + 1 := by
    have : r ≤ (m n : ℝ) := n7
    linarith
  exact ⟨G n (W n ω), b1, b2.gen, b2.frozen.1, b2.zero, b3, (p (m n)).t, c1, fun u hu => ⟨n7'.trans (c2 u hu).1, n7'.trans (c2 u hu).2⟩⟩

end CriticalFK.P434
