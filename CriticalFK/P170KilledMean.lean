import CriticalFK.P170Killed

/-! P170: the occupation integral of killed planar Brownian motion is conformally invariant. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

variable {ρ : ℂ → ℝ} {c C : ℝ} {Φ φ : ℂ → ℂ} {V D : Set ℂ} {z : ℂ}

/-- The occupation integral over all times. -/
def occ (ρ : ℂ → ℝ) (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) (ω : PathC) : ℝ≥0∞ :=
  ∫⁻ b in {b : ℝ | b ∈ Ioi 0 ∧ Stay V (b.toNNReal, ω)}, ENNReal.ofReal (ρ (ω b.toNNReal)) * H (b.toNNReal, stopC b.toNNReal ω)

theorem occT_le_occ (ρ : ℂ → ℝ) (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) (T : ℝ) (ω : PathC) :
    occT ρ V H T ω ≤ occ ρ V H ω := lintegral_mono_set fun _ hb => ⟨hb.1.1, hb.2⟩

theorem occ_eq_iSup (ρ : ℂ → ℝ) (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (ω : PathC) :
    occ ρ V H ω = ⨆ n : ℕ, occT ρ V H (a * n) ω := by
  have hu : {b : ℝ | b ∈ Ioi 0 ∧ Stay V (b.toNNReal, ω)} =
      ⋃ n : ℕ, {b : ℝ | b ∈ Ioo 0 (a * n) ∧ Stay V (b.toNNReal, ω)} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
      exact ⟨n, ⟨h1, by rw [mul_comm]; exact (div_lt_iff₀ ha).1 hn⟩, h2⟩
    · rintro ⟨n, h1, h2⟩; exact ⟨h1.1, h2⟩
  rw [occ, hu, setLIntegral_iUnion_of_directed]
  · rfl
  · refine (monotone_nat_of_le_succ fun n b hb => ⟨⟨hb.1.1, hb.1.2.trans_le ?_⟩, hb.2⟩).directed_le
    push_cast; nlinarith

theorem lint_occ (hρ : Continuous ρ) (hV : IsOpen V) {H : ℝ≥0 × PathC → ℝ≥0∞} (hH : Measurable H) {a : ℝ}
    (ha : 0 < a) (z : ℂ) : ∫⁻ w, occ ρ V H (tr z w) ∂wienerC = ⨆ n : ℕ, ∫⁻ w, occT ρ V H (a * n) (tr z w) ∂wienerC := by
  simp only [occ_eq_iSup ρ V H ha]
  refine lintegral_iSup (fun n => (measurable_occT hρ hV hH _).comp (measurable_tr z)) fun m n hmn w => ?_
  exact occT_mono ρ V H _ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmn) ha.le)

/-- The law of a planar Brownian motion from a fixed point. -/
theorem lint_planar {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsPlanarBrownian 𝓗 Z P) (x : ℂ) (h0 : ∀ ω, Z 0 ω = x) {G : PathC → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ⟨fun t => Z t ω, hZ.continuous ω⟩ ∂P = ∫⁻ w, G (tr x w) ∂wienerC := by
  have h1 := MoT.Pf.S02_C6.isPlanarBrownian_move hZ (c := 1) (by simp) (-x)
  have h2 (ω : Ω) : 1 * (-x + Z 0 ω) = 0 := by rw [h0]; ring
  have h3 := MoT.Pf.S02_C8bb.map_pathC h1 h2
  have hm : Measurable (MoT.Pf.S02_C8bb.pathC h1.continuous) := measurable_path fun s =>
    ((hZ.measurable' s).const_add (-x)).const_mul 1
  rw [← h3]
  refine Eq.trans ?_ (lintegral_map (hG.comp (measurable_tr x)) hm).symm
  refine lintegral_congr fun ω => congrArg G (ContinuousMap.ext fun s => ?_)
  change Z s ω = x + (1 * (-x + Z s ω) - 1 * (-x + Z 0 ω))
  rw [h0]; ring

/-- **Conformal invariance of the occupation integral of killed planar Brownian motion.** -/
theorem killed_image (h : Weight ρ c C) (hΦ : Continuous Φ) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hD : IsOpen D) (hVD : closure V ⊆ D) (hφ : DifferentiableOn ℂ φ D) (hi : InjOn φ D)
    (hΦφ : ∀ w ∈ closure V, Φ w = φ w) (hρφ : ∀ w ∈ closure V, ρ w = ‖deriv φ w‖ ^ 2) (hU : IsOpen (φ '' V))
    {H : ℝ≥0 × PathC → ℝ≥0∞} (hH : Measurable H) (hz : z ∈ V) :
    ∫⁻ w, occ ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) (tr z w) ∂wienerC =
      ∫⁻ w, occ (fun _ => 1) (φ '' V) H (tr (φ z) w) ∂wienerC := by
  have hH' : Measurable fun p : ℝ≥0 × PathC => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2) :=
    hH.comp ((measurable_real_toNNReal.comp ((measurable_ck h).comp measurable_swap)).prodMk
      ((measurable_im h hΦ).comp measurable_snd))
  have hB : IsPlanarBrownian pastC (fun t (w : PathC) => tr z w t) wienerC := planar_coord z
  have hzz : Φ z = φ z := hΦφ z (subset_closure hz)
  have key (T : ℝ≥0) :
      ∫⁻ w, occT (fun _ => 1) (φ '' V) H (c * T) (tr (φ z) w) ∂wienerC ≤
          ∫⁻ w, occT ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) T (tr z w) ∂wienerC ∧
        ∫⁻ w, occT ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) T (tr z w) ∂wienerC ≤
          ∫⁻ w, occT (fun _ => 1) (φ '' V) H (C * T + 1) (tr (φ z) w) ∂wienerC := by
    obtain ⟨Z, 𝓗, hZ, hZ0, hZt⟩ := time_changed hB (tr_zero z) hV hVb hz hD hVD hφ hΦ hΦφ h.cont h.pos h.mem hρφ T
    have hp (w : PathC) := change_clock h hΦ hV hVD hi hΦφ H (ω := tr z w) (Z := ⟨fun t => Z t w, hZ.continuous w⟩)
      (by rw [tr_zero]; exact hz) (T := T) (S := exitCut V (fun t w => tr z w t) T w) (exitCut_le T w)
      (fun s hs => by
        refine mem_of_lt_exitTime (D := V) (γ := fun t => tr z w t) ?_
        have := ENNReal.coe_lt_coe.2 hs
        rw [coe_exitCut] at this
        exact this.trans_le (min_le_left _ _))
      (fun hs => by
        have h1 := ENNReal.coe_lt_coe.2 hs
        have h2 := coe_exitCut (V := V) (B := fun t w => tr z w t) T w
        rw [h2] at h1
        have h3 : exitTime V (fun t => tr z w t) < T := (min_lt_iff.1 h1).resolve_right (lt_irrefl _)
        obtain ⟨t, ht, htV⟩ := exists_eq_exitTime hV (tr z w).continuous (h3.trans_le le_top).ne
        rw [min_eq_left h3.le, ht] at h2
        rwa [ENNReal.coe_injective h2])
      (fun t ht => hZt w t ht)
    have e (T' : ℝ) := lint_planar hZ (φ z) (fun ω => (hZ0 ω).trans hzz)
      (measurable_occT continuous_const hU hH T' (ρ := fun _ => 1))
    exact ⟨(e _).symm.trans_le (lintegral_mono fun w => (hp w).1), (lintegral_mono fun w => (hp w).2).trans_eq (e _)⟩
  refine le_antisymm ?_ ?_
  · rw [lint_occ h.cont hV hH' one_pos z]
    refine iSup_le fun n => ?_
    have h1 := (key n).2
    rw [one_mul]
    exact h1.trans (lintegral_mono fun w => occT_le_occ _ _ _ _ _)
  · rw [lint_occ continuous_const hU hH h.pos (φ z) (ρ := fun _ => 1)]
    refine iSup_le fun n => ?_
    have h1 := (key n).1
    exact h1.trans (lintegral_mono fun w => occT_le_occ _ _ _ _ _)

end CriticalFK.P170
