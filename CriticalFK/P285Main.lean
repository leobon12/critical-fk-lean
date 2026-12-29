import CriticalFK.P285Per
import LQGMetric.Papers.DFGPS.L2_17Core3B

/-! P285, 13: `S41.Q3_chain_limit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

theorem near_two : Near 2 := ⟨by rw [Real.sqrt_lt' two_pos]; norm_num, le_rfl⟩

theorem weight_two : chainWeight 2 = 1 := by norm_num [chainWeight]

theorem ix_tendsto {γ : ℕ → ℝ} (h : Tendsto γ atTop (𝓝 2)) : Tendsto (fun n => ix (γ n)) atTop (𝓝 (ix 2)) :=
  tendsto_const_nhds.div (h.pow 2) (by norm_num)

theorem mass_tendsto (hQ : Q3_limit) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2)) (s : Side) :
    Tendsto (fun n => (mass (γ n) s).toReal) atTop (𝓝 (mass 2 s).toReal) := by
  have h1 := (hQ _ beadW).2 γ hγ h s (fun _ => 1) 1 one_pos tendsto_const_nhds (fun _ => 1) continuous_const ⟨1, by simp⟩
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  exact h1

theorem integral_unit (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (g : BeadTest) (s : Side) {F : Pt → ℝ} (hF : Continuous F) :
    ∫ y, F y ∂unit γ g s =
      (mass γ s).toReal⁻¹ * ∫ h, F (tst g (state γ h), sideLens γ h) ∂beadBy γ (beadWeight γ) s 1 := by
  unfold unit
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_map (measurable_co γ g).aemeasurable hF.measurable.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae ((ae_good_one hL hγ s).mono fun h hh => ?_)
  simp only [co, state_eq_st hh.1]

/-- `unit` as a probability measure. -/
def unitP (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (g : BeadTest) (s : Side) : ProbabilityMeasure Pt :=
  ⟨unit γ g s, unit_prob hL hγ g s⟩

/-- The coordinates of a bead with length 1 converge in law. -/
theorem unit_tendsto (hL : Q3_lengths) (hQ : Q3_limit) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2))
    (g : BeadTest) (s : Side) :
    Tendsto (fun n => unitP hL (hγ n) g s) atTop (𝓝 (unitP hL near_two g s)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
  show Tendsto (fun n => ∫ y, F y ∂unit (γ n) g s) atTop (𝓝 (∫ y, F y ∂unit 2 g s))
  refine Tendsto.congr (fun n => (integral_unit hL (hγ n) g s F.continuous).symm) ?_
  rw [integral_unit hL near_two g s F.continuous]
  refine ((mass_tendsto hQ hγ h s).inv₀ (mass_pos hL near_two s).ne').mul ?_
  exact (hQ _ beadW).2 γ hγ h s (fun _ => 1) 1 one_pos tendsto_const_nhds (fun x => F (tst g x.1, x.2))
    (F.continuous.comp (((tst g).continuous.comp continuous_fst).prodMk continuous_snd)) ⟨‖F‖, fun x => F.norm_coe_le_norm _⟩

theorem fine_unit (hL : Q3_lengths) (hC : Q3_chain) {γ : ℝ} (hγ : Near γ) (g : BeadTest) (s : Side) :
    ∀ᵐ y ∂unit γ g s, Fine g.cut s y := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_co γ g).aemeasurable (measurableSet_fine _ _)]
  exact ae_fine hL hC hγ s g

/-- The mass of the cut off lengths on the driving space. -/
theorem hh_mass {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hL : Q3_lengths)
    {γ : ℝ} (hγ : Near γ) (g : BeadTest) (s e : Side) {ξ : Ω → Pt} (hξ : Measurable ξ) (h : P.map ξ = unit γ g s) :
    ∫⁻ z, ENNReal.ofReal (hh e (bd (2 / γ) (mass γ s).toReal (ix γ) ξ) z) ∂lam P =
      ENNReal.ofReal (mass γ e).toReal * (ENNReal.ofReal (1 / (1 - ix γ)) + ENNReal.ofReal (1 / ix γ)) := by
  have mF : Measurable fun y : Pt => ENNReal.ofReal (min (pr e y.2) 1) :=
    (((continuous_pr e).measurable.comp measurable_snd).min measurable_const).ennreal_ofReal
  have h1 := lintegral_map (μ := lam P) mF (measurable_bd (2 / γ) (mass γ s).toReal (ix γ) hξ)
  rw [← map_co hL hγ g s hξ h, lintegral_map mF (measurable_co γ g)] at h1
  refine h1.symm.trans (Eq.trans ?_ (cut_len hL hγ e))
  refine lintegral_congr fun x => ?_
  show ENNReal.ofReal (min (pr e (sideLens γ x)) 1) = _
  rw [pr_sideLens]

/-- The integral in `Q3_chain_limit`. -/
def J (γ T : ℝ) (s t : Side) (g : BeadTest) (f : ℝ → ℝ) : ℝ :=
  ∫ r, f (chainLen γ s.opp r).toReal * laplace γ t g r ∂chainBy γ (chainWeight γ) s T

theorem core (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n))
    (h : Tendsto γ atTop (𝓝 2)) (s t : Side) {T : ℕ → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀) (pT : ∀ n, 0 < T n)
    (hT : Tendsto T atTop (𝓝 T₀)) (g : BeadTest) {f : ℝ → ℝ} (hf : Continuous f) {Cf : ℝ} (hCf : ∀ x, |f x| ≤ Cf) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun i => J (γ (ns i)) (T (ns i)) s t g f) atTop (𝓝 (J 2 T₀ s t g f)) := by
  obtain ⟨Ω, mΩ, _, P, hP, ξ, ξ₀, mξ, mξ₀, h1, h2, h3⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb (unit_tendsto hL hQ hγ h g s)
  have h1 : ∀ n, P.map (ξ n) = unit (γ n) g s := h1
  have h2 : P.map ξ₀ = unit 2 g s := h2
  have : Nonempty Ω := P.nonempty_of_neZero
  let _ : Inhabited Ω := Classical.inhabited_of_nonempty this
  have hix := ix_tendsto h
  have b0 := ix_mem near_two
  have hF : ∀ n, ∀ᵐ ω ∂P, Fine g.cut s (ξ n ω) := fun n =>
    ae_of_ae_map (mξ n).aemeasurable (h1 n ▸ fine_unit hL hC (hγ n) g s)
  have hF₀ : ∀ᵐ ω ∂P, Fine g.cut s (ξ₀ ω) := ae_of_ae_map mξ₀.aemeasurable (h2 ▸ fine_unit hL hC near_two g s)
  obtain ⟨ns, hns, h4⟩ := limit (P := P) (t := t) hf hCf g.cut_pos hT
    ((tendsto_const_nhds (x := (2 : ℝ))).div h two_ne_zero) (mass_tendsto hQ hγ h s) hix hT₀ (mass_pos hL near_two s) b0
    (fun n => mass_pos hL (hγ n) s) (fun n => ix_mem (hγ n)) mξ mξ₀ h3 hF hF₀ (by
      refine Tendsto.congr (fun n => (hh_mass hL (hγ n) g s s.opp (mξ n) (h1 n)).symm) ?_
      rw [hh_mass hL near_two g s s.opp mξ₀ h2]
      exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (mass_tendsto hQ hγ h s.opp)) (Or.inr (by simp))
        ((ENNReal.tendsto_ofReal (tendsto_const_nhds.div (hix.const_sub 1) (by linarith [b0.2]))).add
          (ENNReal.tendsto_ofReal (tendsto_const_nhds.div hix b0.1.ne'))) (Or.inr ENNReal.ofReal_ne_top)) (by
      rw [hh_mass hL near_two g s s.opp mξ₀ h2]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
  refine ⟨ns, hns, ?_⟩
  refine Tendsto.congr (fun i => ((integral_chainBy hL (hγ (ns i)) s t g (pT (ns i)) hf).trans (congrArg _
    (integral_chainLaw hL (hγ (ns i)) g s t (mξ (ns i)) (h1 (ns i)) hf (T (ns i))))).symm) ?_
  have e0 : J 2 T₀ s t g f = _ := (integral_chainBy hL near_two s t g hT₀ hf).trans (congrArg _
    (integral_chainLaw hL near_two g s t mξ₀ h2 hf T₀))
  rw [e0]
  have hs := hns.tendsto_atTop
  exact ((hix.comp hs).mul ((hT.comp hs).rpow ((hix.comp hs).sub_const 1) (Or.inl hT₀.ne'))).mul h4

/-- **Q3, limit of a chain.** -/
theorem Q3_chain_limit_of (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_limit) (h3 : CriticalFK.S41.Q3_chain) :
    CriticalFK.S41.Q3_chain_limit := by
  refine ⟨fun γ hγ s t g T _ => aesm_laplace h1 hγ s t g T, fun γ hγ hlim s t T T₀ hT₀ hT g f hf ⟨Cf, hCf⟩ => ?_⟩
  have e : ∫ r, f (chainLen 2 s.opp r).toReal * laplace 2 t g r ∂chainBy 2 1 s T₀ = J 2 T₀ s t g f := by
    unfold J; rw [weight_two]
  rw [e]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hT.comp hns).eventually (lt_mem_nhds hT₀))
  have hsh : Tendsto (fun i => ns (i + N)) atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  obtain ⟨ms, hms, h4⟩ := core h1 h2 h3 (γ := fun i => γ (ns (i + N))) (fun i => hγ _) (hlim.comp hsh) s t hT₀
    (T := fun i => T (ns (i + N))) (fun i => hN _ (Nat.le_add_left _ _)) (hT.comp hsh) g hf hCf
  exact ⟨fun i => ms i + N, h4⟩

end CriticalFK.P285
