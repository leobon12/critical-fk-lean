import CriticalFK.P283Sample
import IGBlueprint.Lib.ExtZhanUI

/-! P283: **S41.Q3_limit**, the limit of one bead with prescribed length of one bank. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P283
open CriticalFK.S41

/-! ## The integrand -/

theorem coded_real : P99.Coded ℝ := by
  refine ⟨ℕ, inferInstance, fun k x => ⌊((k : ℝ) + 1) * x⌋, fun k => Int.measurable_floor.comp (measurable_id.const_mul _), fun x y H => ?_⟩
  exact P99.tendsto_of_floor H

/-- Continuous functions of the state and two numbers are measurable. -/
theorem measurable_test {f : S04.DiskState × (ℝ × ℝ) → ℝ} (hf : Continuous f) : Measurable f :=
  (((P99.coded_dist quantumStrip).prod (P99.coded_finiteMeasure.prod P99.coded_finiteMeasure)).prod
    (coded_real.prod coded_real)).measurable hf

theorem measurable_sideLens (γ : ℝ) : Measurable (sideLens γ) :=
  (P285.measurable_len γ .left).ennreal_toReal.prodMk (P285.measurable_len γ .right).ennreal_toReal

/-- A bead as a point of the space of tests. -/
def pt' (γ : ℝ) (h : HField) : S04.DiskState × (ℝ × ℝ) := (state γ h, sideLens γ h)

theorem good_shape {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hN : Near γ) :
    ∀ᵐ ω ∂noise, P285.Good γ (beadShape γ (W γ) ω) :=
  (good_ae hW hN).mono fun ω h => by rw [beadShape_eq]; exact h

section one
variable {W : ℝ → ℝ} {γ : ℝ} {f : S04.DiskState × (ℝ × ℝ) → ℝ}

theorem aem_len (γ : ℝ) (s : Side) (w : ℝ) : AEMeasurable (fun ω => len γ s (beadShape γ w ω)) noise :=
  (P285.measurable_len γ s).comp_aemeasurable (P280.aem_shape γ w)

/-- The value of the test, on the sample space. -/
def val (γ : ℝ) (w : ℝ) (s : Side) (l : ℝ) (f : S04.DiskState × (ℝ × ℝ) → ℝ) (ω : Noise) : ℝ :=
  (len γ s (beadShape γ w ω) ^ rate γ w).toReal * f (pt' γ (setLen γ s l (beadShape γ w ω)))

theorem ae_test (hW : BeadW W) (hN : Near γ) (hf : Continuous f) (s : Side) (l : ℝ) :
    AEStronglyMeasurable (fun ω => f (pt' γ (setLen γ s l (beadShape γ (W γ) ω)))) noise := by
  have m1 : Measurable fun h : HField => f (P285.st γ h, sideLens γ h) :=
    (measurable_test hf).comp ((P285.measurable_st γ).prodMk (measurable_sideLens γ))
  have m2 := m1.comp_aemeasurable ((P280.measurable_setLen γ s l).comp_aemeasurable (P280.aem_shape γ (W γ)))
  refine (m2.congr ?_).aestronglyMeasurable
  filter_upwards [good_shape hW hN] with ω h
  show f (P285.st γ _, _) = f (state γ _, _)
  rw [P285.state_eq_st (show P285.Good γ (setLen γ s l (beadShape γ (W γ) ω)) from h.shift _)]; rfl

theorem ae_val (hW : BeadW W) (hN : Near γ) (hf : Continuous f) (s : Side) (l : ℝ) :
    AEStronglyMeasurable (val γ (W γ) s l f) noise :=
  ((aem_len γ s _).pow_const _).ennreal_toReal.aestronglyMeasurable.mul (ae_test hW hN hf s l)

/-- The integral under `beadBy` on the sample space. -/
theorem bead_int (hW : BeadW W) (hN : Near γ) (hf : Continuous f) (s : Side) {l : ℝ} (hl : 0 < l) :
    ∫ h, f (state γ h, sideLens γ h) ∂beadBy γ (W γ) s l =
      2 / γ * l ^ (-1 - rate γ (W γ)) * ∫ ω, val γ (W γ) s l f ω ∂noise := by
  have hp : 0 < γ := one_pos.trans (near_gt hN).2
  have hm : AEMeasurable (fun ω => setLen γ s l (beadShape γ (W γ) ω)) noise :=
    (P280.measurable_setLen γ s l).comp_aemeasurable (P280.aem_shape γ (W γ))
  have hw : AEMeasurable (fun ω => len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ)) noise := (aem_len γ s _).pow_const _
  have hac : noise.withDensity (fun ω => len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ)) ≪ noise := withDensity_absolutelyContinuous _ _
  have hfin : ∀ᵐ ω ∂noise, len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ) < ⊤ := (good_shape hW hN).mono fun ω h =>
    ENNReal.rpow_lt_top_of_nonneg (rate_nonneg hW hN) (h s).2.ne
  have m1 : Measurable fun h : HField => f (P285.st γ h, sideLens γ h) :=
    (measurable_test hf).comp ((P285.measurable_st γ).prodMk (measurable_sideLens γ))
  have h1 : AEStronglyMeasurable (fun h : HField => f (state γ h, sideLens γ h))
      ((noise.withDensity fun ω => len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ)).map fun ω => setLen γ s l (beadShape γ (W γ) ω)) := by
    refine (m1.aemeasurable.congr ?_).aestronglyMeasurable
    have mG : MeasurableSet {h | P285.Good γ h} := by
      have e : {h | P285.Good γ h} = ⋂ t : Side, {h | 0 < len γ t h ∧ len γ t h < ⊤} := by ext h; simp [P285.Good]
      have : Countable Side := by
        refine (Function.Injective.countable (f := fun t : Side => t = Side.left) fun a b h => ?_)
        cases a <;> cases b <;> simp_all
      rw [e]
      exact MeasurableSet.iInter fun t => (measurableSet_lt measurable_const (P285.measurable_len γ t)).inter
        (measurableSet_lt (P285.measurable_len γ t) measurable_const)
    have hG : ∀ᵐ h ∂(noise.withDensity fun ω => len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ)).map
        fun ω => setLen γ s l (beadShape γ (W γ) ω), P285.Good γ h :=
      (ae_map_iff (hm.mono_ac hac) mG).2 (hac.ae_le ((good_shape hW hN).mono fun ω h => h.shift _))
    exact hG.mono fun h hh => by simp only [P285.state_eq_st hh]
  unfold beadBy
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (div_pos two_pos hp).le (Real.rpow_nonneg hl.le _)), smul_eq_mul,
    integral_map (hm.mono_ac hac) h1, integral_withDensity_eq_integral_toReal_smul₀ hw hfin]
  rfl

end one

/-! ## The passage to the limit -/

theorem scl_tendsto {x : ℕ → S04.DiskState} {x₀ : S04.DiskState} {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => P285.scl (a n) (b n) (x n)) atTop (𝓝 (P285.scl a₀ b₀ x₀)) :=
  Tendsto.comp (g := fun p : S04.DiskState × (ℝ × ℝ) => P285.scl p.2.1 p.2.2 p.1) (f := fun n => (x n, (a n, b n)))
    (P285.continuous_scl.tendsto (x₀, (a₀, b₀))) (hx.prodMk_nhds (ha.prodMk_nhds hb))

/-- A good field with a constant added. -/
theorem pt_shift {γ : ℝ} {k : HField} (c : ℝ) (hk : P285.Good γ k) :
    pt' γ (shift k c) = (P285.scl c (Real.exp (γ / 2 * c)) (state γ k),
      (Real.exp (γ / 2 * c) * (len γ .left k).toReal, Real.exp (γ / 2 * c) * (len γ .right k).toReal)) := by
  have e2 : ∀ t : Side, (len γ t (shift k c)).toReal = Real.exp (γ / 2 * c) * (len γ t k).toReal :=
    fun t => by rw [P285.len_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [pt', sideLens, e2, e2, P285.state_eq_st (hk.shift c), P285.st_shift, P285.state_eq_st hk]

theorem pt_tendsto {u κ : ℕ → ℝ} {κ₀ : ℝ} {h : ℕ → HField} {h₀ : HField} (hu : Tendsto u atTop (𝓝 2)) (hk : Tendsto κ atTop (𝓝 κ₀))
    (g : ∀ n, P285.Good (u n) (h n)) (g₀ : P285.Good 2 h₀)
    (hs : Tendsto (fun n => state (u n) (h n)) atTop (𝓝 (state 2 h₀)))
    (hR : ∀ t, Tendsto (fun n => (len (u n) t (h n)).toReal) atTop (𝓝 (len 2 t h₀).toReal)) :
    Tendsto (fun n => pt' (u n) (shift (h n) (κ n))) atTop (𝓝 (pt' 2 (shift h₀ κ₀))) := by
  have he : Tendsto (fun n => Real.exp (u n / 2 * κ n)) atTop (𝓝 (Real.exp (2 / 2 * κ₀))) :=
    (Real.continuous_exp.tendsto _).comp ((hu.div_const 2).mul hk)
  rw [pt_shift κ₀ g₀, funext fun n => pt_shift (κ n) (g n)]
  exact (scl_tendsto hs hk he).prodMk_nhds ((he.mul (hR .left)).prodMk_nhds (he.mul (hR .right)))

/-- One sample: the state with the prescribed length. -/
theorem val_tendsto {u l : ℕ → ℝ} {l₀ : ℝ} {h : ℕ → HField} {h₀ : HField} (hu : Tendsto u atTop (𝓝 2)) (hl : Tendsto l atTop (𝓝 l₀))
    (h0 : 0 < l₀) (s : Side) (g : ∀ n, P285.Good (u n) (h n)) (g₀ : P285.Good 2 h₀)
    (hs : Tendsto (fun n => state (u n) (h n)) atTop (𝓝 (state 2 h₀)))
    (hL : ∀ t, Tendsto (fun n => len (u n) t (h n)) atTop (𝓝 (len 2 t h₀))) :
    Tendsto (fun n => pt' (u n) (setLen (u n) s (l n) (h n))) atTop (𝓝 (pt' 2 (setLen 2 s l₀ h₀))) := by
  have hR : ∀ t, Tendsto (fun n => (len (u n) t (h n)).toReal) atTop (𝓝 (len 2 t h₀).toReal) := fun t =>
    (ENNReal.tendsto_toReal (g₀ t).2.ne).comp (hL t)
  have hp : 0 < (len 2 s h₀).toReal := ENNReal.toReal_pos (g₀ s).1.ne' (g₀ s).2.ne
  have hk : Tendsto (fun n => 2 / u n * Real.log (l n / (len (u n) s (h n)).toReal)) atTop
      (𝓝 (2 / 2 * Real.log (l₀ / (len 2 s h₀).toReal))) :=
    (tendsto_const_nhds.div hu two_ne_zero).mul ((hl.div (hR s) hp.ne').log (div_pos h0 hp).ne')
  unfold setLen
  exact pt_tendsto hu hk g g₀ hs hR

/-- The moment of order 5/4 of the integrand. -/
theorem val_moment {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hN : Near γ) (hr : rate γ (W γ) * (5 / 4) ≤ 3 / 4) {C : ℝ} (hC : 0 ≤ C) {s : Side}
    (hm : ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ) ∂noise ≤ ENNReal.ofReal C)
    {f : S04.DiskState × (ℝ × ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (l : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (|val γ (W γ) s l f ω| ^ (1 + 1 / 4 : ℝ)) ∂noise ≤ ENNReal.ofReal (B ^ (5 / 4 : ℝ) * (1 + C)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (state γ 0, (0, 0)))
  have hBp : 0 ≤ B ^ (5 / 4 : ℝ) := Real.rpow_nonneg hB0 _
  have key : ∀ ω, ENNReal.ofReal (|val γ (W γ) s l f ω| ^ (1 + 1 / 4 : ℝ)) ≤
      ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * (1 + len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ)) := fun ω => by
    set x := len γ s (beadShape γ (W γ) ω)
    have h1 : |val γ (W γ) s l f ω| ≤ B * (x ^ rate γ (W γ)).toReal := by
      unfold val
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _) ENNReal.toReal_nonneg
    calc _ ≤ ENNReal.ofReal ((B * (x ^ rate γ (W γ)).toReal) ^ (5 / 4 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num]
          exact Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
      _ = ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * ENNReal.ofReal (x ^ rate γ (W γ)).toReal ^ (5 / 4 : ℝ) := by
          rw [Real.mul_rpow hB0 ENNReal.toReal_nonneg, ENNReal.ofReal_mul hBp,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
      _ ≤ ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * (x ^ rate γ (W γ)) ^ (5 / 4 : ℝ) := by
          gcongr; exact ENNReal.ofReal_toReal_le
      _ ≤ _ := by
          rw [← ENNReal.rpow_mul]
          gcongr
          exact P98.rpow_one_add (mul_nonneg (rate_nonneg hW hN) (by norm_num)) hr x
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * (1 + len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ)) ∂noise := lintegral_mono key
    _ = ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * (1 + ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ) ∂noise) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (B ^ (5 / 4 : ℝ)) * (1 + ENNReal.ofReal C) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hBp, ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]

/-- **S41.Q3_limit**, without hypotheses. -/
theorem Q3_limit_of : CriticalFK.S41.Q3_limit := by
  obtain ⟨C, g₀, hC, hg₀, hM⟩ := len_moment
  intro W hW
  refine ⟨⟨C, g₀, hg₀, hM W hW⟩, fun γ hN hγ s l l₀ h0 hl f hf ⟨B, hB⟩ => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hγ' : Tendsto (fun n => γ (ns n)) atTop (𝓝 2) := hγ.comp hns
  have hrt : Tendsto (fun n => rate (γ (ns n)) (W (γ (ns n)))) atTop (𝓝 (rate 2 (W 2))) := (rate_cont hW).tendsto.comp hγ'
  have hr : ∀ᶠ n in atTop, rate (γ (ns n)) (W (γ (ns n))) < 3 / 5 :=
    hrt.eventually_lt_const ((rate_two_le hW).trans_lt (by norm_num))
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (hr.and ((hγ'.eventually (lt_mem_nhds hg₀)).and ((hl.comp hns).eventually (lt_mem_nhds h0))))
  let k : ℕ → ℕ := fun n => ns (n + N)
  have hk : Tendsto k atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  have hP : ∀ n, rate (γ (k n)) (W (γ (k n))) < 3 / 5 ∧ g₀ < γ (k n) ∧ 0 < l (k n) := fun n => hN' (n + N) (Nat.le_add_left N n)
  obtain ⟨ms, hms, H⟩ := shape_limit hW (fun n => hN (k n)) (hγ.comp hk)
  refine ⟨fun n => ms n + N, ?_⟩
  show Tendsto (fun n => ∫ h, f (state (γ (k (ms n))) h, sideLens (γ (k (ms n))) h) ∂beadBy (γ (k (ms n))) (W (γ (k (ms n)))) s (l (k (ms n)))) atTop _
  have hj : Tendsto (fun n => k (ms n)) atTop atTop := hk.comp hms.tendsto_atTop
  have a1 : Tendsto (fun n => γ (k (ms n))) atTop (𝓝 2) := hγ.comp hj
  have a2 : Tendsto (fun n => l (k (ms n))) atTop (𝓝 l₀) := hl.comp hj
  have a3 : Tendsto (fun n => rate (γ (k (ms n))) (W (γ (k (ms n))))) atTop (𝓝 (rate 2 (W 2))) := (rate_cont hW).tendsto.comp a1
  simp only [bead_int hW near_two hf s h0, fun n => bead_int hW (hN (k (ms n))) hf s (hP (ms n)).2.2]
  refine Tendsto.mul ((tendsto_const_nhds.div a1 two_ne_zero).mul (a2.rpow (a3.const_sub (-1)) (Or.inl h0.ne'))) ?_
  refine (Lib.ExtZhan.tendsto_integral_of_moment (δ := 1 / 4) (C := B ^ (5 / 4 : ℝ) * (1 + C)) (fun n => ae_val hW (hN _) hf s _) ?_ (by norm_num)
    fun n => val_moment hW (hN _) (by linarith [(hP (ms n)).1]) hC (hM W hW _ (hP (ms n)).2.1 (hN _) s) hB _).2
  have hG : ∀ᵐ ω ∂noise, ∀ n, P285.Good (γ (k (ms n))) (beadShape (γ (k (ms n))) (W (γ (k (ms n)))) ω) :=
    ae_all_iff.2 fun n => good_shape hW (hN _)
  have H' : ∀ᵐ ω ∂noise, _ := H
  filter_upwards [H', hG, good_shape hW near_two] with ω b1 b2 b3
  have c1 := (hf.tendsto _).comp (val_tendsto a1 a2 h0 s b2 b3 b1.1 b1.2)
  have c2 : Tendsto (fun n => (len (γ (k (ms n))) s (beadShape (γ (k (ms n))) (W (γ (k (ms n)))) ω)).toReal) atTop
      (𝓝 (len 2 s (beadShape 2 (W 2) ω)).toReal) := (ENNReal.tendsto_toReal (b3 s).2.ne).comp (b1.2 s)
  have c3 := c2.rpow a3 (Or.inl (ENNReal.toReal_pos (b3 s).1.ne' (b3 s).2.ne).ne')
  simp only [ENNReal.toReal_rpow] at c3
  exact c3.mul c1

end CriticalFK.P283
