import CriticalFK.P1399Sum
import CriticalFK.P1399Space
import CriticalFK.P1399Ratio
import CriticalFK.P1399Lift

/-! P1399: `CriticalFK.P577.Gap3`. Adding the complete main contents and the seams to the
primitive words and offsets costs a bounded relative entropy, averaged over the levels. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical BigOperators Topology
namespace CriticalFK.P1399
open I01 F14 S08

abbrev seg (T : SegmentTrace) : SegmentTrace := cells T.perimeter T.steps

/-- The product bound for the actual segment, with one base time fixed. -/
theorem actual_gain : ∃ (C₀ C₁ : ℝ≥0∞) (p₀ : ℕ), C₀ < ∞ ∧ 1 ≤ C₁ ∧ C₁ < ∞ ∧
    ∀ (e : PassageCase) (r P : ℤ → ℝ), (e.kind = .positive → e.half.forward = false) →
    (0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior) →
    ∀ (J : Finset ℤ) (F : ℤ → P577.MainContents → ℝ≥0∞),
    (∀ i ∈ J, ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F i s ∂ref e (r i) (P i) ≤
      ref e (r i) (P i) (coarse ⁻¹' {c})) →
    (∀ i ∈ J, ∀ s, ref e (r i) (P i) (coarse ⁻¹' {coarse s}) = 0 → F i s = 0) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Sep e r P i j ∨ Sep e r P j i) →
    (∀ i ∈ J, 1 ≤ seamNear e (P i) ∧ seamNear e (P i) ≤ seamFar e (P i)) →
    ∀ (d p : ℕ), p₀ ≤ p → ∀ t : ℕ,
      ∫⁻ x, gain e r P J F (seg x.trace) t ∂helperLaw d p ≤ C₀ * C₁ ^ J.card := by
  obtain ⟨C₀, p₀, hC₀, h0⟩ := actual_le
  obtain ⟨C₁, h1, hC₁, h2⟩ := core
  refine ⟨C₀, C₁, p₀, hC₀, h1, hC₁, fun e r P hf hD J F hF hF0 hs hn d p hp t => ?_⟩
  have e1 : ∫⁻ x, gain e r P J F (seg x.trace) t ∂helperLaw d p =
      ∫⁻ z, gain e r P J F (seg (balancedTrace z.code)) t ∂finiteBalancedLaw p := by
    rw [← P574.helper_marginal d p,
      lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  have e2 : ∫⁻ z, gain e r P J F (seg (balancedTrace z.code)) t ∂finiteBalancedLaw p =
      ∫⁻ z, gain e r P J F (cells p (balancedTrace z.code).steps) t ∂finiteBalancedLaw p :=
    lintegral_congr_ae ((P574.finite_perimeter p).mono fun z hz => by
      simp only [seg, P574.main_perimeter, hz])
  rw [e1, e2]
  exact h0 p hp (fun l => gain e r P J F (cells p l) t) _ fun v hv =>
    h2 e r P hf hD J F hF hF0 hs hn p t (fun j => v[j]) hv

theorem pow_bound {C₁ : ℝ≥0∞} (h1 : 1 ≤ C₁) (hC : C₁ < ∞) {β N : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ β * N) :
    (2 * C₁) ^ k ≤ ENNReal.ofReal (Real.exp (β * Real.log (2 * C₁.toReal) * N)) := by
  have h2 : 1 ≤ C₁.toReal := by
    have := ENNReal.toReal_mono hC.ne h1; simpa using this
  have h3 : (2 * C₁) = ENNReal.ofReal (2 * C₁.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hC.ne]; simp
  rw [h3, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 0 ≤ Real.log (2 * C₁.toReal) := Real.log_nonneg (by linarith)
  rw [← Real.exp_log (pow_pos (by positivity : 0 < 2 * C₁.toReal) k), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- The averaged logarithmic cost, for ratios with fibre means at most one. -/
theorem average_cost (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) (e : PassageCase) (a : Fin c.moment)
    (he : e.Valid c.moment) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
    ((S20.logLevels c (s n)).card : ℝ≥0∞)⁻¹ * ∑ i ∈ S20.logLevels c (s n),
      ∫⁻ z, lg (tilt e (levelTime c (s n)) (levelPerimeter c (s n))
          (rat c buffers s interval e a n) (seg z.1.trace) (z.2 a).toNat i)
        ∂S20.liftedLaw c (helperExperiment c buffers s interval) n ≤ C := by
  obtain ⟨hreg, -, -, -, hpos', -⟩ := he
  have hpos : e.kind = .positive → e.half.forward = false := fun h => hpos' (Or.inl h)
  have hD : 0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior := by
    obtain ⟨-, -, -, -, h3, h4, h5, -⟩ := hreg
    exact ⟨by linarith, h5⟩
  obtain ⟨C₀, C₁, p₀, hC₀, h1, hC₁, hgain⟩ := actual_gain
  obtain ⟨A, hA, hlift⟩ := lift_integral c buffers s interval hs hf
  obtain ⟨m₀, hm₀, hspace⟩ := spacing hs e hreg
  obtain ⟨α, β, hα, hβ, hcount⟩ := level_count hs
  have hlog : 0 ≤ Real.log (2 * C₁.toReal) := by
    have := ENNReal.toReal_mono hC₁.ne h1
    rw [ENNReal.toReal_one] at this
    exact Real.log_nonneg (by linarith)
  set A' : ℝ := A + β * Real.log (2 * C₁.toReal)
  have hA' : 0 ≤ A' := by positivity
  refine ⟨m₀ * (3 * (ENNReal.ofReal (A' / α) + C₀)), ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hC₀⟩)), ?_⟩
  filter_upwards [hlift, hspace, hcount, hs.2.2.1.eventually_ge_atTop p₀] with n hlift hsp hcnt hp
  obtain ⟨hnum, hsep⟩ := hsp
  obtain ⟨hN, hlow, hup⟩ := hcnt
  set L := S20.logLevels c (s n)
  set r := levelTime c (s n)
  set P := levelPerimeter c (s n)
  set F := rat c buffers s interval e a n
  set Q := S20.liftedLaw c (helperExperiment c buffers s interval) n
  have hQ : IsProbabilityMeasure Q := P577.actual_lift_probability hf n
  have hNr : (1 : ℝ) ≤ (s n).N := by exact_mod_cast hN
  set K : ℝ := A' * (s n).N
  have hK : 0 ≤ K := by positivity
  -- one residue class
  have hclass : ∀ k : ℤ, ∑ i ∈ L.filter (fun i => i % m₀ = k),
      ∫⁻ z, lg (tilt e r P F (seg z.1.trace) (z.2 a).toNat i) ∂Q ≤
        3 * (ENNReal.ofReal K + C₀) := by
    intro k
    set S := L.filter (fun i => i % m₀ = k)
    have hSL : S ⊆ L := Finset.filter_subset _ _
    have hsS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Sep e r P i j ∨ Sep e r P j i := fun i hi j hj hij =>
      hsep i (hSL hi) j (hSL hj) hij
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    rw [← lintegral_finsetSum _ fun i _ => measurable_of_countable _]
    refine (lintegral_mono fun z => level_sum e r P hpos hD S F hsS hK _ _).trans ?_
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    refine mul_le_mul_right ?_ _
    rw [lintegral_add_left (measurable_of_countable _), lintegral_const, measure_univ, mul_one]
    refine add_le_add le_rfl ?_
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lintegral_finsetSum _ fun i _ => measurable_of_countable _]
    have hJ : ∀ J ∈ S.powerset, ∫⁻ z, gain e r P J F (seg z.1.trace) (z.2 a).toNat ∂Q ≤
        ENNReal.ofReal (Real.exp (A * (s n).N)) * (C₀ * C₁ ^ L.card) := by
      intro J hJ
      have hJS := Finset.mem_powerset.1 hJ
      have hJL := hJS.trans hSL
      refine hlift _ _ fun t => ?_
      refine (hgain e r P hpos hD J F (fun i hi => (rat_facts hf e a n (hJL hi)).1)
        (fun i hi => (rat_facts hf e a n (hJL hi)).2)
        (fun i hi j hj => hsS i (hJS hi) j (hJS hj)) (fun i hi => (hnum i (hJL hi)).2)
        c.moment (s n).p hp (t a).toNat).trans ?_
      exact mul_le_mul_right (pow_le_pow_right₀ h1 (Finset.card_le_card hJL)) _
    refine (mul_le_mul_right (Finset.sum_le_sum hJ) _).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    have h2 : ((2 ^ S.card : ℕ) : ℝ≥0∞) * C₁ ^ L.card ≤
        ENNReal.ofReal (Real.exp (β * Real.log (2 * C₁.toReal) * (s n).N)) := by
      refine le_trans ?_ (pow_bound h1 hC₁ hup)
      rw [mul_pow]
      push_cast
      exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hSL)) _
    calc _ = (ENNReal.ofReal (Real.exp (-K)) * ENNReal.ofReal (Real.exp (A * (s n).N)) *
          (((2 ^ S.card : ℕ) : ℝ≥0∞) * C₁ ^ L.card)) * C₀ := by ring
      _ ≤ (ENNReal.ofReal (Real.exp (-K)) * ENNReal.ofReal (Real.exp (A * (s n).N)) *
          ENNReal.ofReal (Real.exp (β * Real.log (2 * C₁.toReal) * (s n).N))) * C₀ :=
          mul_le_mul_left (mul_le_mul_right h2 _) _
      _ = C₀ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
            ← Real.exp_add, ← Real.exp_add,
            show -K + A * (s n).N + β * Real.log (2 * C₁.toReal) * (s n).N = 0 by
              simp only [K, A']; ring]
          simp
  have hm : ∀ i ∈ L, i % (m₀ : ℤ) ∈ Finset.Ico (0 : ℤ) m₀ := fun i _ =>
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hclass k) _).trans ?_
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, sub_zero, Int.toNat_natCast]
  have hLpos : (0 : ℝ) < L.card := lt_of_lt_of_le (by positivity) hlow
  have hL0 : L.card ≠ 0 := by exact_mod_cast hLpos.ne'
  have k1 : (L.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal K ≤ ENNReal.ofReal (A' / α) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hLpos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ hLpos hα]
    simp only [K]
    nlinarith
  have k2 : (L.card : ℝ≥0∞)⁻¹ * C₀ ≤ C₀ := by
    refine mul_le_of_le_one_left' (ENNReal.inv_le_one.2 ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0
  calc _ = (m₀ : ℝ≥0∞) * (3 * ((L.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal K + (L.card : ℝ≥0∞)⁻¹ * C₀)) := by ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right (add_le_add k1 k2) _) _

theorem Gap3_of : CriticalFK.P577.Gap3 := by
  intro c buffers s interval _ hs hf e a he
  obtain ⟨C, hC, h⟩ := average_cost c buffers s interval hs hf e a he
  obtain ⟨m₀, -, hspace⟩ := spacing hs e he.1
  refine ⟨C + 1, ENNReal.add_lt_top.2 ⟨hC, ENNReal.one_lt_top⟩, ?_⟩
  filter_upwards [h, hspace] with n hn hsp
  refine stage_ext hf e a n hC (le_trans (mul_le_mul_right (Finset.sum_le_sum fun i hi => ?_) _) hn)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := he.1
  have hb : (0 : ℚ) < e.regime.outerBefore := h1.trans (h2.trans_le (min_le_left _ _))
  have ha : (0 : ℚ) < e.regime.outerAfter := h1.trans (h2.trans_le (min_le_right _ _))
  rw [← lintegral_indicator (.of_discrete), liftedRecords,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    ← lintegral_indicator (.of_discrete)]
  refine lintegral_mono fun z => ?_
  rw [indicator_apply]
  split_ifs with hB
  · rw [indicator_apply]
    split_ifs with hR
    · refine le_of_eq (congrArg lg ?_)
      have hg := good_of e _ _ a _ z (hsp.1 i hi).1 ⟨hb.le, ha.le⟩ ⟨by linarith, h9.le⟩ hB hR
      exact (ite_eq_left hg).symm
    · exact zero_le
  · exact zero_le

end CriticalFK.P1399
