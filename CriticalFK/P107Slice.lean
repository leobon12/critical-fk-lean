import CriticalFK.P107Avg
import CriticalFK.P107Geo
import CriticalFK.P100ProductLaw

/-! P107: the comparison of disk and wedge for one fixed branch, before a level `n`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P107
open CriticalFK.S05

/-- The disk survives beyond the time `t`. -/
def Surv (γ : ℝ) (t : ℝ≥0) (p : Lift × Geometry) : Prop := Survives (run γ (fieldParent (liftField p.1)) p.2) t

theorem surv_clock {γ : ℝ} {t : ℝ≥0} {p : Lift × Geometry} (h : Surv γ t p) :
    ∃ r, (t : ℝ) < quantumClock γ (fieldParent (liftField p.1)) p.2 r := by
  have h1 : (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (quantumClock γ (fieldParent (liftField p.1)) p.2 s) := h
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 h1
  exact ⟨r, Real.lt_toNNReal_iff_coe_lt.1 (ENNReal.coe_lt_coe.1 hr)⟩

/-- The slab read by the average at the level `n` is sent before `n`. -/
def SlabGood (γ : ℝ) (t : ℝ≥0) (p : Lift × Geometry) (n : ℕ) : Prop :=
  ∀ z ∈ points (slab (n - 3 / n) (n - 1 / (2 * n))), (tailChart γ (liftField p.1) p.2 t z).re < n

theorem slice {γ : ℝ} (hγ : Subcritical γ) {t : ℝ≥0} {g : Geometry} (hg : Fair g)
    {Φ : Lift → StripOutput} (mΦ : Measurable Φ) {M : Set Lift} (hMW : ∀ᵐ l ∂sigmaW γ, l ∈ M)
    (hMD : ∀ᵐ l ∂sigmaD γ, l ∈ M) (hM : ∀ l ∈ M, stripOutput γ t (l, g) = Φ l)
    {F : StripOutput → ℝ≥0∞} (hF : Measurable F) {A : ℕ → Set Lift}
    (mX : ∀ n : ℕ, Measurable[stripPast n] ((A n).indicator fun l => F (stripOutput γ t (l, g))))
    (hA : ∀ n, ∀ l ∈ A n, Surv γ t (l, g))
    (h3 : ∀ᵐ l ∂sigmaD γ, Surv γ t (l, g) → ∀ᶠ n : ℕ in atTop, SlabGood γ t (l, g) n)
    (h4 : ∀ᵐ l ∂sigmaD γ, Surv γ t (l, g) →
      Tendsto (fun n : ℕ => l.1 n - smoothedTail γ (l, g) t n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ l, {l | ∀ᶠ n in atTop, l ∈ A n}.indicator (fun l => F (Φ l)) l ∂sigmaD γ ≤
      liminf (fun n : ℕ => ENNReal.ofReal (Real.exp (drift γ * ε)) *
        ∫⁻ l, F (Φ l) * wt γ (smooth n (Φ l).2) ∂sigmaW γ) atTop := by
  have ha : 0 < drift γ := P105.drift_pos hγ
  have mev : ∀ y : ℝ, Measurable fun l : Lift => l.1 y := fun y => (P105.meas_ev y).comp measurable_fst
  let Sn : ℕ → Set Lift := fun n => {l | |l.1 n - smooth n (Φ l).2| ≤ ε}
  have mS : ∀ n, MeasurableSet (Sn n) := fun n =>
    measurableSet_le (((mev n).sub ((measurable_smooth n).comp mΦ.snd)).abs) measurable_const
  let H : ℕ → Set Lift := fun n => {l | l ∈ M ∧ 0 < n ∧ SlabGood γ t (l, g) n ∧
    ∃ r, Before g r n ∧ (t : ℝ) < quantumClock γ (fieldParent (liftField l)) g r}
  have hMa : ∀ᵐ l ∂(sigmaW γ + sigmaD γ), l ∈ M := ae_add_measure_iff.2 ⟨hMW, hMD⟩
  have key : ∀ n : ℕ, ∃ B : Set (C(ℝ, ℝ) × Fld (low n)), MeasurableSet B ∧
      (∀ᵐ l ∂(sigmaW γ + sigmaD γ), look n l ∈ B → l ∈ Sn n) ∧
      ∀ᵐ l ∂(sigmaW γ + sigmaD γ), l ∈ H n → l ∈ Sn n → look n l ∈ B := fun n => by
    refine past_interior _ (measurable_look n) (mS n) hMa ?_
    rintro l ⟨h1, h0, h2, r, h5, h6⟩ hl l' hl' hlook
    obtain ⟨e1, e2⟩ := look_eq hlook
    have e3 := remaining_congr hg h5 e2 h6 h2
    have o : ∀ k ∈ M, (Φ k).2 = remainingStrip γ (liftField k) g t := fun k hk => by rw [← hM k hk]; rfl
    show |l'.1 n - smooth n (Φ l').2| ≤ ε
    have hl0 : |l.1 n - smooth n (Φ l).2| ≤ ε := hl
    rw [o l h1] at hl0
    rw [o l' hl', e1, smooth_congr h0 e3]
    exact hl0
  choose B mB b1 b2 using key
  let X : ℕ → Lift → ℝ≥0∞ := fun n => (look n ⁻¹' B n).indicator ((A n).indicator fun l => F (stripOutput γ t (l, g)))
  have mX' : ∀ n : ℕ, Measurable[stripPast n] (X n) := fun n => (mX n).indicator (look_past n (mB n))
  have mX2 : ∀ n, Measurable (X n) := fun n => (mX' n).mono (stripPast_meas n) le_rfl
  calc _ ≤ ∫⁻ l, liminf (fun n => X n l) atTop ∂sigmaD γ := by
        refine lintegral_mono_ae ?_
        have c2 : ∀ᵐ l ∂sigmaD γ, ∀ n, l ∈ H n → l ∈ Sn n → look n l ∈ B n :=
          ae_all_iff.2 fun n => (ae_add_measure_iff.1 (b2 n)).2
        filter_upwards [c2, h3, h4, hMD] with l k2 k3 k4 k5
        by_cases hl : ∀ᶠ n in atTop, l ∈ A n
        swap
        · rw [indicator_of_notMem (show l ∉ {l | ∀ᶠ n in atTop, l ∈ A n} from hl)]; exact zero_le
        rw [indicator_of_mem (show l ∈ {l | ∀ᶠ n in atTop, l ∈ A n} from hl)]
        obtain ⟨m, hm⟩ := hl.exists
        have hs := hA m l hm
        obtain ⟨r, hr⟩ := surv_clock hs
        obtain ⟨N, hN⟩ := exists_before hg.1 r
        have t1 := (k4 hs).eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hl, k3 hs, t1, eventually_gt_atTop 0,
          tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n a1 a2 a3 a4 a5
        have s1 : l ∈ Sn n := by
          show |l.1 n - smooth n (Φ l).2| ≤ ε
          rw [Real.dist_eq, sub_zero] at a3
          rw [← hM l k5]; exact a3
        have s2 := k2 n ⟨k5, a4, a2, r, hN.mono a5, hr⟩ s1
        show _ ≤ (look n ⁻¹' B n).indicator ((A n).indicator fun l => F (stripOutput γ t (l, g))) l
        rw [indicator_of_mem (show l ∈ look n ⁻¹' B n from s2), indicator_of_mem a1, hM l k5]
    _ ≤ liminf (fun n => ∫⁻ l, X n l ∂sigmaD γ) atTop := lintegral_liminf_le mX2
    _ ≤ _ := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [lintegral_likelihood hγ n (mX' n)]
        have m1 : Measurable fun l => F (Φ l) * wt γ (smooth n (Φ l).2) :=
          (hF.comp mΦ).mul ((measurable_wt γ).comp ((measurable_smooth n).comp mΦ.snd))
        rw [← lintegral_const_mul _ m1]
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_add_measure_iff.1 (b1 n)).1, hMW] with l k1 k5
        by_cases hl : look n l ∈ B n
        swap
        · have : X n l = 0 := indicator_of_notMem (show l ∉ look n ⁻¹' B n from hl) _
          rw [this, zero_mul]; exact zero_le
        have s1 : |l.1 n - smooth n (Φ l).2| ≤ ε := k1 hl
        have x1 : X n l ≤ F (Φ l) := by
          show (look n ⁻¹' B n).indicator _ l ≤ _
          rw [indicator_of_mem (show l ∈ look n ⁻¹' B n from hl), ← hM l k5]
          exact indicator_le_self _ _ l
        have x2 : ENNReal.ofReal (Real.exp (-drift γ * l.1 n)) ≤
            ENNReal.ofReal (Real.exp (drift γ * ε)) * wt γ (smooth n (Φ l).2) := by
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          nlinarith [(abs_le.1 s1).1, mul_le_mul_of_nonneg_left (abs_le.1 s1).1 ha.le]
        calc _ ≤ F (Φ l) * (ENNReal.ofReal (Real.exp (drift γ * ε)) * wt γ (smooth n (Φ l).2)) := mul_le_mul' x1 x2
          _ = _ := by ring

end CriticalFK.P107
#print axioms CriticalFK.P107.slice
