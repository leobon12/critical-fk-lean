import CriticalFK.P435StateB
import CriticalFK.P435Pack

/-! P435, second cut, part 19: a weak limit of measures on states passes to the products of smoothed readings by area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

theorem ev_le {b : ℕ → ℝ≥0∞} {b₀ ε : ℝ≥0∞} (h : b₀ ≤ liminf b atTop) (hb : b₀ ≠ ⊤) (hε : ε ≠ 0) : ∀ᶠ n in atTop, b₀ ≤ b n + ε := by
  by_cases h1 : b₀ ≤ ε
  · exact Eventually.of_forall fun n => h1.trans le_add_self
  · push Not at h1
    have h2 : b₀ - ε < b₀ := ENNReal.sub_lt_self hb (zero_le.trans_lt h1).ne' hε
    exact (eventually_lt_of_lt_liminf (h2.trans_le h)).mono fun n hn => tsub_le_iff_right.1 hn.le

/-- Two lower bounds and the limit of the sum. -/
theorem split_lim {a b : ℕ → ℝ≥0∞} {a₀ b₀ : ℝ≥0∞} (ha : a₀ ≤ liminf a atTop) (hb : b₀ ≤ liminf b atTop)
    (h : Tendsto (fun n => a n + b n) atTop (𝓝 (a₀ + b₀))) (hf : a₀ + b₀ ≠ ⊤) : Tendsto a atTop (𝓝 a₀) := by
  have fb : b₀ ≠ ⊤ := ne_top_of_le_ne_top hf le_add_self
  have fa : a₀ ≠ ⊤ := ne_top_of_le_ne_top hf le_self_add
  refine tendsto_order.2 ⟨fun c hc => eventually_lt_of_lt_liminf (hc.trans_le ha), fun c hc => ?_⟩
  obtain ⟨δ, hδ, hδc⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc
  have hε : (δ / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hδ.ne')).ne'
  have h1 : ∀ᶠ n in atTop, a n + b n ≤ a₀ + b₀ + δ / 2 :=
    (h.eventually (gt_mem_nhds (ENNReal.lt_add_right hf hε))).mono fun n hn => hn.le
  filter_upwards [h1, ev_le hb fb hε] with n n1 n2
  refine lt_of_le_of_lt ?_ hδc
  have h2 : a n + b₀ ≤ a₀ + δ + b₀ := by
    calc a n + b₀ ≤ a n + (b n + δ / 2) := by gcongr
      _ = (a n + b n) + δ / 2 := (add_assoc _ _ _).symm
      _ ≤ a₀ + b₀ + δ / 2 + δ / 2 := by gcongr
      _ = a₀ + b₀ + δ := by rw [add_assoc, ENNReal.add_halves]
      _ = a₀ + δ + b₀ := by ring
  exact (ENNReal.add_le_add_iff_right fb).1 h2

/-- Convergence under a convergent bound. -/
theorem pratt {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ≥0∞} {f₀ g₀ : X → ℝ≥0∞} (mf : ∀ n, Measurable (f n)) (mg : ∀ n, Measurable (g n))
    (h : ∀ n x, f n x ≤ g n x) (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g₀ x)))
    (hI : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 (∫⁻ x, g₀ x ∂μ))) (fin : ∫⁻ x, g₀ x ∂μ ≠ ⊤) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, f₀ x ∂μ)) := by
  have m0 : Measurable f₀ := measurable_of_tendsto_metrizable mf (tendsto_pi_nhds.2 hf)
  have n0 : Measurable g₀ := measurable_of_tendsto_metrizable mg (tendsto_pi_nhds.2 hg)
  have h0 : ∀ x, f₀ x ≤ g₀ x := fun x => le_of_tendsto_of_tendsto' (hf x) (hg x) fun n => h n x
  have e : ∀ {u v : X → ℝ≥0∞}, Measurable u → (∀ x, u x ≤ v x) → ∫⁻ x, v x ∂μ = ∫⁻ x, u x ∂μ + ∫⁻ x, v x - u x ∂μ := fun hu huv => by
    rw [← lintegral_add_left hu]; exact lintegral_congr fun x => (add_tsub_cancel_of_le (huv x)).symm
  have a1 : ∫⁻ x, f₀ x ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le mf)
    exact lintegral_congr fun x => (hf x).liminf_eq.symm
  have a2 : ∫⁻ x, g₀ x - f₀ x ∂μ ≤ liminf (fun n => ∫⁻ x, g n x - f n x ∂μ) atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n => (mg n).sub (mf n))
    refine lintegral_congr_ae ((ae_lt_top n0 fin).mono fun x hx => ?_)
    exact (ENNReal.Tendsto.sub (hg x) (hf x) (Or.inl hx.ne)).liminf_eq.symm
  refine split_lim a1 a2 ?_ (by rw [← e m0 h0]; exact fin)
  rw [← e m0 h0]
  exact hI.congr fun n => e (mf n) (h n)

/-! ## The class of tests -/

/-- Continuous, bounded, nonnegative functions of the state, zero for large area. -/
structure Cls (G : S04.DiskState → ℝ) : Prop where
  cont : Continuous G
  nn : ∀ d, 0 ≤ G d
  bdd : ∃ M C : ℝ, 0 ≤ M ∧ (∀ d, G d ≤ C) ∧ ∀ d, M < ms d → G d = 0

theorem Cls.meas {G : S04.DiskState → ℝ} (H : Cls G) : Measurable fun g : HField => G (st0 g) := by
  have hO : OpensMeasurableSpace S04.DiskState := P91.net_diskState.opens
  exact Measurable.comp (g := G) (f := st0) H.cont.measurable measurable_st0

/-- A factor which is bounded by the area. -/
theorem Cls.mul {G K : S04.DiskState → ℝ} (H : Cls G) (hc : Continuous K) (h0 : ∀ d, 0 ≤ K d) {c : ℝ} (h1 : ∀ d, K d ≤ c * (ms d + 1)) (hc0 : 0 ≤ c) :
    Cls fun d => G d * K d := by
  obtain ⟨M, C, hM, b1, b2⟩ := H.bdd
  refine ⟨H.cont.mul hc, fun d => mul_nonneg (H.nn d) (h0 d), M, C * (c * (M + 1)), hM, fun d => ?_, fun d hd => by rw [b2 d hd, zero_mul]⟩
  have hC : 0 ≤ C := (H.nn d).trans (b1 d)
  by_cases hd : M < ms d
  · rw [b2 d hd, zero_mul]; positivity
  · push Not at hd
    refine mul_le_mul (b1 d) ((h1 d).trans ?_) (h0 d) hC
    gcongr

/-- The product of the readings. -/
def prL (Ls : List (ℕ × List Cj)) (g : HField) : ℝ≥0∞ := (Ls.map fun q => wr (sm q.1 (tl q.2)) g).prod

theorem measurable_prL (Ls : List (ℕ × List Cj)) : Measurable (prL Ls) := by
  unfold prL
  induction Ls with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact (measurable_wr (ct_sm a.1 (ct_tl a.2)).meas).mul ih

theorem prL_le (Ls : List (ℕ × List Cj)) (g : HField) : prL Ls g ≤ at' g ^ Ls.length := by
  unfold prL
  induction Ls with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul' (wr_le (ct_sm a.1 (ct_tl a.2)).le g) ih

theorem Cls.bound {G : S04.DiskState → ℝ} (H : Cls G) (Ls : List (ℕ × List Cj)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ g, Af g → ENNReal.ofReal (G (st0 g)) * prL Ls g ≤ K := by
  obtain ⟨M, C, hM, b1, b2⟩ := H.bdd
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal M ^ Ls.length, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), fun g A => ?_⟩
  by_cases hd : M < ms (st0 g)
  · rw [b2 _ hd]; simp
  · push Not at hd
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (b1 _)) ((prL_le Ls g).trans ?_)
    rw [← ms_st0 A]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hd) _

/-- **Products.** -/
theorem prod_lim {ν : ℕ → Measure HField} {ν₀ : Measure HField} (f1 : ∀ n, IsFiniteMeasure (ν n)) (f0 : IsFiniteMeasure ν₀)
    (A1 : ∀ n, ∀ᵐ g ∂ν n, Af g) (A0 : ∀ᵐ g ∂ν₀, Af g)
    (HH : ∀ G, Cls G → Tendsto (fun n => ∫⁻ g, ENNReal.ofReal (G (st0 g)) ∂ν n) atTop (𝓝 (∫⁻ g, ENNReal.ofReal (G (st0 g)) ∂ν₀)))
    (Ls : List (ℕ × List Cj)) : ∀ G, Cls G → Tendsto (fun n => ∫⁻ g, ENNReal.ofReal (G (st0 g)) * prL Ls g ∂ν n) atTop
      (𝓝 (∫⁻ g, ENNReal.ofReal (G (st0 g)) * prL Ls g ∂ν₀)) := by
  induction Ls with
  | nil =>
    intro G hG
    have e : ∀ g, prL [] g = 1 := fun g => rfl
    simp only [e, mul_one]
    exact HH G hG
  | cons a L ih =>
    obtain ⟨m, l⟩ := a
    intro G hG
    have cA : ∀ y, Cls fun d => G d * aK m y d := fun y => hG.mul (aK_cont m y) (aK_nonneg m y) (c := m + 1) (fun d => (aK_le m y d).trans (by
      have := ms_nonneg d; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (by positivity)
    have cT : ∀ y, Cls fun d => G d * aK m y d * fT l y d := fun y => (cA y).mul (fT_cont l y) (fun d => (fT_mem l y d).1) (c := 1) (fun d => by
      have := ms_nonneg d; have := (fT_mem l y d).2; linarith) zero_le_one
    have cM : Cls fun d => G d * ms d := hG.mul ms_cont ms_nonneg (c := 1) (fun d => by linarith) zero_le_one
    let F : ℝ × HField → ℝ≥0∞ := fun q => ENNReal.ofReal (G (st0 q.2) * aK m q.1 (st0 q.2) * fT l q.1 (st0 q.2)) * prL L q.2
    let E : ℝ × HField → ℝ≥0∞ := fun q => ENNReal.ofReal (G (st0 q.2) * aK m q.1 (st0 q.2)) * prL L q.2
    have mG : Measurable fun q : ℝ × HField => ENNReal.ofReal (G (st0 q.2)) := hG.meas.ennreal_ofReal.comp measurable_snd
    have mE : Measurable E := by
      have h := (mG.mul (meas_aK m)).mul ((measurable_prL L).comp measurable_snd)
      refine (congrArg Measurable (funext fun q => ?_)).mp h
      show ENNReal.ofReal _ * ENNReal.ofReal _ * _ = ENNReal.ofReal _ * _
      rw [ENNReal.ofReal_mul (hG.nn _)]; rfl
    have mF : Measurable F := by
      have h := ((mG.mul (meas_aK m)).mul (meas_fT l)).mul ((measurable_prL L).comp measurable_snd)
      refine (congrArg Measurable (funext fun q => ?_)).mp h
      show ENNReal.ofReal _ * ENNReal.ofReal _ * ENNReal.ofReal _ * _ = ENNReal.ofReal _ * _
      rw [ENNReal.ofReal_mul (mul_nonneg (hG.nn _) (aK_nonneg _ _ _)), ENNReal.ofReal_mul (hG.nn _)]; rfl
    have eF : ∀ ρ : Measure HField, IsFiniteMeasure ρ → (∀ᵐ g ∂ρ, Af g) →
        ∫⁻ g, ENNReal.ofReal (G (st0 g)) * prL ((m, l) :: L) g ∂ρ = ∫⁻ y, ∫⁻ g, F (y, g) ∂ρ := fun ρ hρ hA => by
      rw [lintegral_lintegral_swap mF.aemeasurable]
      refine lintegral_congr_ae (hA.mono fun g A => ?_)
      have h1 : prL ((m, l) :: L) g = wr (sm m (tl l)) g * prL L g := rfl
      have hf : prL L g ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _)) (prL_le L g)
      simp only [h1, wr_sm A]
      rw [mul_comm (∫⁻ _, _) (prL L g), ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)]
      refine lintegral_congr fun y => ?_
      show _ = ENNReal.ofReal _ * _
      rw [ENNReal.ofReal_mul (mul_nonneg (hG.nn _) (aK_nonneg _ _ _)), ENNReal.ofReal_mul (hG.nn _)]; ring
    have eE : ∀ ρ : Measure HField, IsFiniteMeasure ρ → (∀ᵐ g ∂ρ, Af g) →
        Nr * ∫⁻ g, ENNReal.ofReal (G (st0 g) * ms (st0 g)) * prL L g ∂ρ = ∫⁻ y, ∫⁻ g, E (y, g) ∂ρ := fun ρ hρ hA => by
      rw [lintegral_lintegral_swap mE.aemeasurable, ← lintegral_const_mul' _ _ Nr_ne]
      refine lintegral_congr_ae (hA.mono fun g A => ?_)
      have hf : prL L g ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _)) (prL_le L g)
      simp only []
      rw [ENNReal.ofReal_mul (hG.nn _), ms_st0 A]
      have h2 : ∫⁻ y, E (y, g) = (ENNReal.ofReal (G (st0 g)) * prL L g) * ∫⁻ y, ENNReal.ofReal (aK m y (st0 g)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)]
        refine lintegral_congr fun y => ?_
        show ENNReal.ofReal _ * _ = _
        rw [ENNReal.ofReal_mul (hG.nn _)]; ring
      rw [h2, aK_int A]; ring
    rw [eF ν₀ f0 A0]
    simp only [fun n => eF (ν n) (f1 n) (A1 n)]
    refine pratt (g := fun n y => ∫⁻ g, E (y, g) ∂ν n) (g₀ := fun y => ∫⁻ g, E (y, g) ∂ν₀)
      (fun n => mF.lintegral_prod_right') (fun n => mE.lintegral_prod_right') (fun n y => lintegral_mono fun g => ?_) (fun y => ih _ (cT y)) (fun y => ih _ (cA y)) ?_ ?_
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_of_le_one_right (mul_nonneg (hG.nn _) (aK_nonneg _ _ _)) (fT_mem l y _).2
    · rw [← eE ν₀ f0 A0]
      simp only [← fun n => eE (ν n) (f1 n) (A1 n)]
      exact ENNReal.Tendsto.const_mul (ih _ cM) (Or.inr Nr_ne)
    · rw [← eE ν₀ f0 A0]
      obtain ⟨K, hK, hb⟩ := cM.bound L
      refine ENNReal.mul_ne_top Nr_ne (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (measure_ne_top ν₀ univ)) ?_)
      calc _ ≤ ∫⁻ _, K ∂ν₀ := lintegral_mono_ae (A0.mono fun g A => hb g A)
        _ = _ := lintegral_const _

end CriticalFK.P435
