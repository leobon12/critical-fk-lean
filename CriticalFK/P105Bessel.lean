import CriticalFK.S05DefsBranch
import MoT.POIAA

/-! P105: the Laplace transition semigroup determines the law of the squared Bessel path, and the law is scale invariant. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05

theorem meas_eval (t : ℝ≥0) : Measurable fun w : RadialPath => w t := (continuous_eval_const t).measurable

theorem past_le (s : ℝ≥0) : radialPast s ≤ (inferInstance : MeasurableSpace RadialPath) := by
  refine Measurable.comap_le (measurable_pi_iff.2 fun u => ?_)
  exact meas_eval (min u s)

theorem past_eval {s u : ℝ≥0} (h : u ≤ s) : Measurable[radialPast s] fun w : RadialPath => w u := by
  have h1 : Measurable[radialPast s] fun (w : RadialPath) (r : ℝ≥0) => w (min r s) := comap_measurable _
  have h2 := (measurable_pi_apply u).comp h1
  simpa [Function.comp_def, min_eq_left h] using h2

/-- The exponential test at one time. -/
def et (q : ℝ) (t : ℝ≥0) (w : RadialPath) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * w t))

theorem meas_et (q : ℝ) (t : ℝ≥0) : Measurable (et q t) := (((meas_eval t).const_mul (-q)).exp).ennreal_ofReal

/-- One step of the semigroup, against a function of the past. -/
theorem step {δ : ℝ} {P : Measure RadialPath} (h : IsSquaredBessel δ P) {s t : ℝ≥0} (hst : s ≤ t) {q : ℝ} (hq : 0 ≤ q)
    {G : RadialPath → ℝ≥0∞} (hG : Measurable[radialPast s] G) :
    ∫⁻ w, G w * et q t w ∂P = ENNReal.ofReal ((1 + 2 * q * ((t : ℝ) - s)) ^ (-δ / 2)) *
      ∫⁻ w, G w * et (q / (1 + 2 * q * ((t : ℝ) - s))) s w ∂P := by
  have := h.1
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
  have hb : 0 < 1 + 2 * q * ((t : ℝ) - s) := by positivity
  set b := 1 + 2 * q * ((t : ℝ) - s) with hbd
  have hle := past_le s
  have key : (P.withDensity (et q t)).trim hle = (P.withDensity fun w => ENNReal.ofReal (b ^ (-δ / 2)) * et (q / b) s w).trim hle := by
    refine @Measure.ext _ (radialPast s) _ _ fun A hA => ?_
    have hA' : MeasurableSet A := hle A hA
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, withDensity_apply _ hA', withDensity_apply _ hA']
    have pos : ∀ᵐ w ∂P.restrict A, ∀ u, 0 ≤ w u := ae_restrict_of_ae (h.2.1.mono fun w hw => hw.2)
    have b1 : ∀ (r : ℝ) (u : ℝ≥0), 0 ≤ r → Integrable (fun w : RadialPath => Real.exp (-r * w u)) (P.restrict A) := fun r u hr => by
      refine Integrable.of_bound (((meas_eval u).const_mul (-r)).exp).aestronglyMeasurable 1 (pos.mono fun w hw => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [hw u, mul_nonneg hr (hw u)])
    have e1 := h.2.2 s t hst A hA q hq
    have e2 : ∀ w : RadialPath, ENNReal.ofReal (b ^ (-δ / 2)) * et (q / b) s w =
        ENNReal.ofReal (b ^ (-δ / 2) * Real.exp (-q * w s / b)) := fun w => by
      unfold et
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      congr 3
      ring
    simp_rw [e2]
    unfold et
    rw [← ofReal_integral_eq_lintegral_ofReal (b1 q t hq) (ae_of_all _ fun w => (Real.exp_pos _).le), e1,
      ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun w => mul_nonneg (Real.rpow_nonneg hb.le _) (Real.exp_pos _).le)]
    refine ((b1 (q / b) s (div_nonneg hq hb.le)).const_mul (b ^ (-δ / 2))).congr (ae_of_all _ fun w => ?_)
    simp only
    congr 2
    ring
  have hG' : Measurable G := hG.mono hle le_rfl
  have l1 : ∫⁻ w, G w * et q t w ∂P = ∫⁻ w, G w ∂(P.withDensity (et q t)).trim hle := by
    rw [lintegral_trim hle hG, lintegral_withDensity_eq_lintegral_mul _ (meas_et q t) hG']
    exact lintegral_congr fun w => mul_comm _ _
  have mc : Measurable fun w => ENNReal.ofReal (b ^ (-δ / 2)) * et (q / b) s w := (meas_et _ s).const_mul _
  rw [l1, key, lintegral_trim hle hG, lintegral_withDensity_eq_lintegral_mul _ mc hG']
  refine Eq.trans (lintegral_congr fun w => ?_)
    (lintegral_const_mul (ENNReal.ofReal (b ^ (-δ / 2))) (f := fun w => G w * et (q / b) s w) (hG'.mul (meas_et _ s)))
  simp only [Pi.mul_apply]
  ring

/-- The product of exponential tests along a list of times, the latest first. -/
def tests : List (ℝ × ℝ≥0) → RadialPath → ℝ≥0∞
  | [], _ => 1
  | p :: L, w => tests L w * et p.1 p.2 w

theorem tests_past : ∀ (L : List (ℝ × ℝ≥0)) (s : ℝ≥0), (∀ p ∈ L, p.2 ≤ s) → Measurable[radialPast s] (tests L)
  | [], _, _ => measurable_const
  | p :: L, s, h => by
    have h1 := tests_past L s fun p' hp => h p' (List.mem_cons_of_mem _ hp)
    have h2 : Measurable[radialPast s] (et p.1 p.2) :=
      (((past_eval (h p List.mem_cons_self)).const_mul (-p.1)).exp).ennreal_ofReal
    exact h1.mul h2

theorem tests_law {δ : ℝ} {P P' : Measure RadialPath} (h : IsSquaredBessel δ P) (h' : IsSquaredBessel δ P') :
    ∀ (n : ℕ) (L : List (ℝ × ℝ≥0)), L.length = n → L.Pairwise (fun a b => b.2 ≤ a.2) → (∀ p ∈ L, 0 ≤ p.1) →
      ∫⁻ w, tests L w ∂P = ∫⁻ w, tests L w ∂P' := by
  have := h.1
  have := h'.1
  intro n
  induction n with
  | zero =>
    intro L hL _ _
    rw [List.length_eq_zero_iff.1 hL]
    simp [tests]
  | succ n ih =>
    intro L hL hs hq
    match L, hL with
    | [p], _ =>
      have e : ∀ (Q : Measure RadialPath), IsSquaredBessel δ Q →
          ∫⁻ w, tests [p] w ∂Q = ENNReal.ofReal ((1 + 2 * p.1 * ((p.2 : ℝ) - (0 : ℝ≥0))) ^ (-δ / 2)) := fun Q hQ => by
        have := hQ.1
        have h1 := step hQ (s := 0) (t := p.2) zero_le (hq p List.mem_cons_self) (G := fun _ => 1) measurable_const
        have h2 : ∫⁻ w, (1 : ℝ≥0∞) * et (p.1 / (1 + 2 * p.1 * ((p.2 : ℝ) - (0 : ℝ≥0)))) 0 w ∂Q = 1 := by
          rw [lintegral_congr_ae (g := fun _ => 1) (hQ.2.1.mono fun w hw => by simp [et, hw.1])]
          simp
        rw [h2, mul_one] at h1
        exact h1
      rw [e P h, e P' h']
    | p :: r :: L, hL =>
      have hpr : r.2 ≤ p.2 := (List.pairwise_cons.1 hs).1 r List.mem_cons_self
      have hs2 := (List.pairwise_cons.1 hs).2
      have hG : Measurable[radialPast r.2] (tests (r :: L)) := tests_past _ _ fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact (List.pairwise_cons.1 hs2).1 x hx
      have hp : 0 ≤ p.1 := hq p List.mem_cons_self
      set b := 1 + 2 * p.1 * ((p.2 : ℝ) - r.2) with hb
      have hb0 : 0 ≤ p.1 / b := div_nonneg hp (by
        have : 0 ≤ (p.2 : ℝ) - r.2 := sub_nonneg.2 hpr
        positivity)
      have e : ∀ w, tests (r :: L) w * et (p.1 / b) r.2 w = tests ((r.1 + p.1 / b, r.2) :: L) w := fun w => by
        simp only [tests, mul_assoc]
        congr 1
        unfold et
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      have key := ih ((r.1 + p.1 / b, r.2) :: L) (by simpa using hL) (by
          rw [List.pairwise_cons] at hs2 ⊢
          exact hs2) fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact add_nonneg (hq r (by simp)) hb0
        · exact hq x (by simp [hx])
      show ∫⁻ w, tests (r :: L) w * et p.1 p.2 w ∂P = ∫⁻ w, tests (r :: L) w * et p.1 p.2 w ∂P'
      rw [step h hpr hp hG, step h' hpr hp hG]
      simp_rw [← hb, e]
      rw [key]

end CriticalFK.P105
