import CriticalFK.P107Slice
import CriticalFK.S05Statements5

/-! P107: the domination on invariant tests which read the remaining field before a level only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P107
open CriticalFK.S05

theorem ae_swap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {p : X × Y → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have h1 : ∀ᵐ z ∂ν.prod μ, p z.swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

/-- The first clause of U4.4-tail puts the slab of the average before the level. -/
theorem slab_good {F : ℂ → ℂ}
    (h : ∃ G : ℂ → ℂ, ∃ R : ℝ, ∃ ε : ℝ, 0 < ε ∧
      DifferentiableOn ℂ G {z | R < z.re ∧ -ε < z.im ∧ z.im < Real.pi + ε} ∧
      EqOn G F {z | R < z.re ∧ z ∈ points quantumStrip} ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ V : ℝ, ∀ z : ℂ, V < z.re → 0 ≤ z.im → z.im ≤ Real.pi →
          ‖iteratedDeriv k (fun w => G w - w) z‖ ≤ C * Real.exp (-z.re)) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ points (slab (n - 3 / n) (n - 1 / (2 * n))), (F z).re < n := by
  obtain ⟨G, R, -, -, -, hE, hk⟩ := h
  obtain ⟨C, hC, V, hV⟩ := hk 0
  have h1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x) * (2 * C * Real.exp 3)) atTop (𝓝 (0 * (2 * C * Real.exp 3))) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const _
  rw [zero_mul] at h1
  have h2 := (h1.eventually_lt_const one_pos).and
    ((eventually_gt_atTop (R + 3)).and ((eventually_gt_atTop (V + 3)).and (eventually_ge_atTop 1)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h2] with n hn z hz
  obtain ⟨h3, h4, h5, h6⟩ := hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h7 : 3 / (n : ℝ) ≤ 3 := div_le_self (by norm_num) h6
  obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
  have z4 := S06O2.mem_strip.1 z1
  have h8 := hV z (by linarith) z4.1.le z4.2.le
  rw [iteratedDeriv_zero] at h8
  rw [← hE ⟨by linarith, z1⟩]
  have h9 := (Complex.re_le_norm (G z - z)).trans h8
  rw [Complex.sub_re] at h9
  have h10 : C * Real.exp (-z.re) ≤ C * (Real.exp 3 * Real.exp (-(n : ℝ))) := by
    rw [← Real.exp_add]; gcongr; linarith
  have h11 : C * (Real.exp 3 * Real.exp (-(n : ℝ))) < 1 / (2 * n) := by
    rw [lt_div_iff₀ (by positivity)]
    calc _ = (n : ℝ) ^ 1 * Real.exp (-n) * (2 * C * Real.exp 3) := by ring
      _ < 1 := h3
  linarith

theorem prod_past_le (K : ℝ) : MeasurableSpace.prod (inferInstance : MeasurableSpace CutConfiguration) (fieldPast K) ≤
    (inferInstance : MeasurableSpace StripOutput) :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (fieldPast_le K))

theorem past_prod_le (n : ℕ) : MeasurableSpace.prod (stripPast n) (inferInstance : MeasurableSpace Geometry) ≤
    (inferInstance : MeasurableSpace (Lift × Geometry)) :=
  sup_le_sup (MeasurableSpace.comap_mono (stripPast_meas n)) le_rfl

theorem poly {γ : ℝ} {F G : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → F ≤ ENNReal.ofReal (Real.exp (drift γ * ε)) * G) : F ≤ G := by
  have c : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (drift γ * ε)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (drift γ * ε))) (𝓝[>] 0) (𝓝 1) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h2 := ENNReal.Tendsto.mul_const (b := G) h1 (Or.inl one_ne_zero)
  rw [one_mul] at h2
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

/-- **The domination on tests of the past.** -/
theorem past_ineq (h0 : U4_4_exploration) (h1 : U4_4_strip) (h2 : U4_4_tail) (h3 : U4_4_clock) (h4 : TailReadout)
    {γ : ℝ} (hγ : Subcritical γ) (t : ℝ≥0) {K : ℝ} {f : StripOutput → ℝ≥0∞}
    (hf : Measurable[MeasurableSpace.prod inferInstance (fieldPast K)] f) (hi : OutputInvariant γ f) :
    ∫⁻ o, f o ∂diskOutputMeasure γ t ≤ ∫⁻ o, f o ∂productOutputMeasure γ t := by
  have mf : Measurable f := hf.mono (prod_past_le K) le_rfl
  have : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ hγ).2.1
  have hfair : ∀ᵐ g ∂branchLaw (kappa γ), Fair g := P112.ae_branch (h0.2.2 γ hγ).2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := h1 γ hγ
  obtain ⟨aW, hprod⟩ := hs t
  have aD := (h4 γ hγ t).1
  have a : AEMeasurable (stripOutput γ t) ((sigmaW γ + sigmaD γ).prod (branchLaw (kappa γ))) := by
    rw [Measure.add_prod]; exact aW.add_measure aD
  obtain ⟨Φ, mΦ, e⟩ := a
  rw [Measure.add_prod] at e
  have eW : ∀ᵐ p ∂(sigmaW γ).prod (branchLaw (kappa γ)), stripOutput γ t p = Φ p := (ae_add_measure_iff.1 e).1
  have eD : ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)), stripOutput γ t p = Φ p := (ae_add_measure_iff.1 e).2
  obtain ⟨A, mA, mI, hA, hev⟩ := (h3 γ hγ).2.2 t K f hf hi
  have hevD := hev (sigmaD γ) (Or.inr rfl)
  set S' : Set (Lift × Geometry) := {p | ∀ᶠ n in atTop, p ∈ A n} with hS'
  have mS' : MeasurableSet S' := by
    have : S' = ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n := by
      ext p; simp only [hS', mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, ge_iff_le]
    rw [this]
    exact .iUnion fun N => .iInter fun n => .iInter fun _ => past_prod_le n _ (mA n)
  have eS : {p : Lift × Geometry | Survives (pinchRun γ (fieldParent (liftField p.1)) p.2) t}
      =ᵐ[(sigmaD γ).prod (branchLaw (kappa γ))] S' := by
    filter_upwards [hevD] with p hp
    refine propext ⟨fun h => hp h, fun h => ?_⟩
    obtain ⟨n, hn⟩ := Eventually.exists (show ∀ᶠ n in atTop, p ∈ A n from h)
    exact hA n p hn
  have L : ∫⁻ o, f o ∂diskOutputMeasure γ t =
      ∫⁻ g, ∫⁻ l, S'.indicator (fun p => f (Φ p)) (l, g) ∂sigmaD γ ∂branchLaw (kappa γ) := by
    unfold diskOutputMeasure
    rw [Measure.restrict_congr_set eS, lintegral_map' mf.aemeasurable aD.restrict,
      ← lintegral_prod_symm' (S'.indicator fun p => f (Φ p)) ((mf.comp mΦ).indicator mS'), lintegral_indicator mS']
    exact lintegral_congr_ae ((ae_restrict_of_ae eD).mono fun p hp => congrArg f hp)
  refine poly (γ := γ) fun ε hε => ?_
  set c := ENNReal.ofReal (Real.exp (drift γ * ε)) with hc
  let Q : ℕ → StripOutput → ℝ≥0∞ := fun n o => f o * wt γ (smooth n o.2)
  have mQ : ∀ n, Measurable (Q n) := fun n => mf.mul ((measurable_wt γ).comp ((measurable_smooth n).comp measurable_snd))
  have mJ : ∀ n, Measurable fun g => ∫⁻ l, Q n (Φ (l, g)) ∂sigmaW γ := fun n =>
    ((mQ n).comp mΦ).lintegral_prod_left'
  have R : ∀ n : ℕ, 0 < n → K ≤ n - 2 / n →
      ∫⁻ g, ∫⁻ l, Q n (Φ (l, g)) ∂sigmaW γ ∂branchLaw (kappa γ) ≤ ∫⁻ o, f o ∂productOutputMeasure γ t := fun n hn hK => by
    have q1 : ∫⁻ g, ∫⁻ l, Q n (Φ (l, g)) ∂sigmaW γ ∂branchLaw (kappa γ) =
        ∫⁻ p, Q n (stripOutput γ t p) ∂(sigmaW γ).prod (branchLaw (kappa γ)) := by
      rw [← lintegral_prod_symm' (fun p => Q n (Φ p)) ((mQ n).comp mΦ)]
      exact lintegral_congr_ae (eW.mono fun p hp => (congrArg (Q n) hp).symm)
    have q2 : OutputInvariant γ (Q n) := fun x y h hxy => by
      show f (x, h) * _ = f (y, h) * _; rw [hi x y h hxy]
    rw [q1, hprod _ (mQ n) q2]
    unfold productOutputMeasure
    rw [lintegral_prod _ (mQ n).aemeasurable, lintegral_prod _ mf.aemeasurable]
    refine lintegral_mono fun x => ?_
    rw [lintegral_map (f := fun h => Q n (x, h)) ((mQ n).comp measurable_prodMk_left) P105.meas_liftField,
      lintegral_map (f := fun h => f (x, h)) (mf.comp measurable_prodMk_left) P105.meas_liftField]
    exact wedge_side hγ hn hK (hf.comp (@measurable_prodMk_left _ _ _ (fieldPast K) x))
  rw [L]
  calc _ ≤ ∫⁻ g, liminf (fun n => c * ∫⁻ l, Q n (Φ (l, g)) ∂sigmaW γ) atTop ∂branchLaw (kappa γ) := by
        refine lintegral_mono_ae ?_
        have t1 := ae_swap (h2.2 γ hγ t)
        filter_upwards [hfair, ae_swap eW, ae_swap eD, t1] with g g1 g2 g3 g4
        have mM : ∀ᵐ l ∂sigmaW γ, l ∈ {l | stripOutput γ t (l, g) = Φ (l, g)} := g2
        have s := slice hγ (t := t) g1 (Φ := fun l => Φ (l, g)) (mΦ.comp measurable_prodMk_right)
          (M := {l | stripOutput γ t (l, g) = Φ (l, g)}) g2 g3 (fun l hl => hl) mf (A := fun n => {l | (l, g) ∈ A n})
          (fun n => (mI n).comp (@measurable_prodMk_right _ _ (stripPast n) _ g)) (fun n l hl => hA n _ hl)
          (g4.mono fun l hl hS => slab_good (hl hS).1) (g4.mono fun l hl hS => (hl hS).2.2.1) hε
        exact s
    _ ≤ liminf (fun n => ∫⁻ g, c * ∫⁻ l, Q n (Φ (l, g)) ∂sigmaW γ ∂branchLaw (kappa γ)) atTop :=
        lintegral_liminf_le fun n => (mJ n).const_mul c
    _ ≤ liminf (fun _ : ℕ => c * ∫⁻ o, f o ∂productOutputMeasure γ t) atTop := by
        refine liminf_le_liminf ?_
        have h5 := (eventually_ge_atTop (K + 2)).and (eventually_ge_atTop (1 : ℝ))
        filter_upwards [tendsto_natCast_atTop_atTop.eventually h5] with n hn
        have hn0 : (0 : ℝ) < n := by linarith [hn.2]
        have h7 : 2 / (n : ℝ) ≤ 2 := div_le_self (by norm_num) hn.2
        rw [lintegral_const_mul _ (mJ n)]
        exact mul_le_mul_right (R n (Nat.cast_pos.1 hn0) (by linarith [hn.1])) c
    _ = _ := liminf_const _

end CriticalFK.P107
#print axioms CriticalFK.P107.past_ineq
