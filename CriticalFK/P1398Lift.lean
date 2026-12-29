import CriticalFK.P1398Read
import CriticalFK.P1398Entropy

/-! Seen from random bad times: the sum over one spaced list of the logarithms of the
normalized densities is at most linear in `N` plus a constant for each level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1398
open I01 S08 P574 P577

lemma lg_sum {I : Type*} (T : Finset I) (x : I → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) {A : ℝ} (hA : 1 ≤ A) :
    ∑ i ∈ T, lg (x i) ≤ (∏ i ∈ T, (1 + x i)) / ENNReal.ofReal A + ENNReal.ofReal (Real.log A) := by
  have hA0 : 0 < A := by linarith
  have h1 : ∀ i, 0 < 1 + (x i).toReal := fun i => by
    linarith [(ENNReal.toReal_nonneg : 0 ≤ (x i).toReal)]
  set p := ∏ i ∈ T, (1 + (x i).toReal) with hp
  have hp0 : 0 < p := Finset.prod_pos fun i _ => h1 i
  have h2 : ∏ i ∈ T, (1 + x i) = ENNReal.ofReal p := by
    rw [hp, ENNReal.ofReal_prod_of_nonneg fun i _ => (h1 i).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (hx i)]
  have h3 : ∑ i ∈ T, lg (x i) = ENNReal.ofReal (Real.log p) := by
    unfold lg
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.log_nonneg (by
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (x i).toReal)]), hp,
      Real.log_prod fun i _ => (h1 i).ne']
  rw [h2, h3, ← ENNReal.ofReal_div_of_pos hA0, ← ENNReal.ofReal_add (by positivity)
    (Real.log_nonneg hA)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.log_le_sub_one_of_pos (div_pos hp0 hA0)
  rw [Real.log_div hp0.ne' hA0.ne'] at this
  linarith

lemma factor_range {t q ob oa m : ℕ} (hqb : q ≤ ob) (hqa : q ≤ oa) (hbt : ob ≤ t) (ha : t + oa ≤ m)
    (f : Words → Offsets → ℝ≥0∞) :
    Reads (Finset.range m : Finset ℕ)
      fun y => 1 + f (wordsAt t q ob oa y) (offsetsAt t q y) := by
  intro x y h
  have hh : ∀ i, i < m → x i = y i := fun i h1 => h i (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
  have e1 : wordsAt t q ob oa x = wordsAt t q ob oa y := by
    refine Prod.ext (List.map_congr_left fun i hi => hh _ ?_)
      (List.map_congr_left fun i hi => hh _ ?_) <;>
    · have := List.mem_range.mp hi; omega
  have e3 : inc x (t-q) t = inc y (t-q) t := inc_reads _ _ x y fun i hi => hh i
    (by have := Finset.mem_Ico.mp hi; omega)
  have e4 : inc x t (t+q) = inc y t (t+q) := inc_reads _ _ x y fun i hi => hh i
    (by have := Finset.mem_Ico.mp hi; omega)
  simp only [e1, offsetsAt, e3, e4]

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- Mass bound for a function of the main letters and one base, under the lift. -/
theorem lift_bound (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (n : ℕ) (hT : 0 < (s n).T) (a : Fin c.moment) {C : ℝ} (hC : 1 ≤ C)
    (hdom : ∀ F : (ℕ → RawMove) → ℝ≥0∞, Reads (Finset.range (F14.segmentBudget (s n).p) : Finset ℕ) F →
      ∫⁻ z, F (letters (F14.segmentBudget (s n).p) z) ∂finiteBalancedLaw (s n).p ≤
        ENNReal.ofReal C * ∫⁻ y, F y ∂raw)
    (Φ : ℕ → (ℕ → RawMove) → ℝ≥0∞)
    (hΦ : ∀ t, Reads (Finset.range (F14.segmentBudget (s n).p) : Finset ℕ) (Φ t))
    {E : ℝ} (hE : 0 ≤ E) (hb : ∀ t, ∫⁻ y, Φ t y ∂raw ≤ ENNReal.ofReal E) :
    ∫⁻ x, Φ (x.2 a).toNat (letters (F14.segmentBudget (s n).p) x.1.main)
      ∂S20.liftedLaw c (helperExperiment c buffers s interval) n ≤
      ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N) *
        (3 * Real.exp ((c.exponents.b - 1) * (s n).N)) ^ c.moment * C * E) := by
  have hv := hs.1
  have he := P398.valid_facts hv
  have he' := hv.1
  unfold S19.Exponents.Admissible at he'
  have hN : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have hb1 : 1 ≤ c.exponents.b := by linarith [he.2.1]
  have hτ : 0 ≤ c.exponents.tau := by linarith [he'.1]
  set m := F14.segmentBudget (s n).p
  set lift := S20.liftedLaw c (helperExperiment c buffers s interval) n with hlift
  set cand := mainCandidates c (s n) (interval n)
  let T : Finset (Fin c.moment → ℤ) := Fintype.piFinset fun _ => cand
  let W : HelperSample × (Fin c.moment → ℤ) → ℝ≥0∞ := fun x =>
    if x.2 ∈ T then Φ (x.2 a).toNat (letters m x.1.main) else 0
  have hle := (P572.helper_lift c buffers s interval hs hf n).2
  have hpos : helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 := by
    rw [P572.event_mass]
    exact ne_of_gt ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hf n))
  have hsup : ∀ᵐ x ∂lift, x.2 ∈ T := by
    have h := P395.lift_support (P := helperLaw c.moment (s n).p)
      (bad := (helperExperiment c buffers s interval).bad n) (d := c.moment)
      (.of_discrete) (fun _ => .of_discrete) hpos
    filter_upwards [h] with x hx
    exact Fintype.mem_piFinset.2 fun i => mainBad_candidates _ _ _ _ x.1.main (hx.2 i)
  have hone : ∀ t : Fin c.moment → ℤ, ∫⁻ z, Φ (t a).toNat (letters m z.main)
      ∂helperLaw c.moment (s n).p ≤ ENNReal.ofReal (C * E) := fun t => by
    have h1 : ∫⁻ z, Φ (t a).toNat (letters m z.main) ∂helperLaw c.moment (s n).p =
        ∫⁻ z, Φ (t a).toNat (letters m z) ∂finiteBalancedLaw (s n).p := by
      rw [← P574.helper_marginal c.moment (s n).p,
        lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rw [h1, ENNReal.ofReal_mul (by linarith)]
    exact (hdom _ (hΦ _)).trans (mul_le_mul_right (hb _) _)
  have hprod : ∫⁻ x, W x ∂(helperLaw c.moment (s n).p).prod Measure.count ≤
      (T.card : ℝ≥0∞) * ENNReal.ofReal (C * E) := by
    rw [lintegral_prod_symm' _ (measurable_of_countable W), lintegral_count,
      tsum_eq_sum (s := T) fun t ht => by simp [W, ht], ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    simp only [W, ht, ite_true]
    exact hone t
  have hcard : (T.card : ℝ) ≤ (3 * Real.exp ((c.exponents.b - 1) * (s n).N)) ^ c.moment := by
    rw [Fintype.card_piFinset_const]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (P574.candidates_card c (s n) (interval n) hb1 hT) _
  calc ∫⁻ x, Φ (x.2 a).toNat (letters m x.1.main) ∂lift = ∫⁻ x, W x ∂lift := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsup] with x hx
        simp only [W, hx, ite_true]
    _ ≤ _ := lintegral_mono' hle le_rfl
    _ ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) *
        ((T.card : ℝ≥0∞) * ENNReal.ofReal (C * E)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hprod
        have : 0 ≤ (c.moment : ℝ) * (c.exponents.tau * (c.exponents.b - 1) * (s n).N) := by
          have : 0 ≤ c.exponents.b - 1 := by linarith
          positivity
        linarith
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, mul_assoc]
        gcongr

/-- Law of the retained regular records at one level, as in `P577.Q`. -/
abbrev levelLaw (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (n : ℕ) (i : ℤ) : Measure PassageRecord :=
  (liftedRecords c buffers s interval e a n i).restrict
    {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R}

/-- Extension cost of one level. -/
def levelCost (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (n : ℕ) (i : ℤ) : ℝ≥0∞ :=
  ∫⁻ R, lg (dens (levelLaw c buffers s interval e a n i) (lvlBox c (s n) e i)
    (wordCode R) R.mainOffsets) ∂levelLaw c buffers s interval e a n i

lemma lifted_perimeter (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (n : ℕ) : ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1.main.1 = (s n).p := by
  have h1 : ∀ᵐ z ∂helperLaw c.moment (s n).p, z.main.1 = (s n).p := by
    apply (ae_map_iff (measurable_of_countable HelperSample.main).aemeasurable
      (show MeasurableSet {z : FiniteBalancedSample | z.1 = (s n).p} from .of_discrete)).1
    rw [P574.helper_marginal]
    exact P574.finite_perimeter _
  exact (Measure.absolutelyContinuous_of_le_smul (P572.helper_lift c buffers s interval hs hf n).2).ae_le
    (Measure.quasiMeasurePreserving_fst.ae h1)

theorem class_cost (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    {e : PassageCase} (he : e.regime.Valid) (hb : 0 < e.bound) (a : Fin c.moment) :
    ∃ (m : ℕ) (D C : ℝ), 0 < m ∧ 0 ≤ D ∧ 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ S : Finset ℤ,
      S ⊆ S20.logLevels c (s n) → (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      ∑ i ∈ S, levelCost c buffers s interval e a n i ≤ 1 + ENNReal.ofReal (Real.log
        (Real.exp (c.failureExponent * (s n).N) *
          (3 * Real.exp ((c.exponents.b - 1) * (s n).N)) ^ c.moment * C * (1+D)^S.card)) := by
  obtain ⟨m,D,hm,hD,hclass⟩ := class_bound hs he hb
  obtain ⟨C,p₀,hC,hdom⟩ := letters_domination
  refine ⟨m,D,C,hm,hD,hC,?_⟩
  filter_upwards [hclass, units_large hs 1, hs.2.2.1.eventually_ge_atTop p₀] with n h1 h2 h3 S hSL hS
  obtain ⟨hT,h2⟩ := h2
  have hb1 : 1 ≤ c.exponents.b := by linarith [(P398.valid_facts hs.1).2.1]
  have hr : ∀ i ∈ S, 0 < levelTime c (s n) i := fun i hi => one_pos.trans_le (h2 i (hSL hi))
  set M := F14.segmentBudget (s n).p with hM
  let f : ℤ → Words → Offsets → ℝ≥0∞ := fun i w o =>
    dens (levelLaw c buffers s interval e a n i) (lvlBox c (s n) e i)
      (codeWords e (levelTime c (s n) i) w) o
  have hfin : ∀ i w o, f i w o ≠ ∞ := fun i w o =>
    ((dens_le _ _ _ _).trans_lt (by finiteness)).ne
  let St : ℕ → Finset ℤ := fun t => S.filter fun i =>
    lvlOut c (s n) e false i ≤ t ∧ t + lvlOut c (s n) e true i ≤ M
  let g : ℤ → ℕ → (ℕ → RawMove) → ℝ≥0∞ := fun i t y =>
    f i (wordsAt t (lvlCut c (s n) e i) (lvlOut c (s n) e false i) (lvlOut c (s n) e true i) y)
      (offsetsAt t (lvlCut c (s n) e i) y)
  let Φ : ℕ → (ℕ → RawMove) → ℝ≥0∞ := fun t y => ∏ i ∈ St t, (1 + g i t y)
  set A : ℝ := Real.exp (c.failureExponent * (s n).N) *
    (3 * Real.exp ((c.exponents.b - 1) * (s n).N)) ^ c.moment * C * (1+D)^S.card with hAdef
  have hB : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hN : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have hA : 1 ≤ A := by
    have a1 : 1 ≤ Real.exp (c.failureExponent * (s n).N) := Real.one_le_exp (by positivity)
    have a2 : 1 ≤ 3 * Real.exp ((c.exponents.b - 1) * (s n).N) := by
      have := Real.one_le_exp (mul_nonneg (sub_nonneg.2 hb1) hN)
      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ a2)) hC) (one_le_pow₀ (by linarith))
  have hΦr : ∀ t, Reads (Finset.range M : Finset ℕ) (Φ t) := fun t x y h =>
    Finset.prod_congr rfl fun i hi => by
      obtain ⟨hiS,hi1,hi2⟩ := Finset.mem_filter.1 hi
      exact factor_range (cut_le he (hr i hiS) false) (cut_le he (hr i hiS) true) hi1 hi2 (f i) x y h
  have hΦb : ∀ t, ∫⁻ y, Φ t y ∂raw ≤ ENNReal.ofReal ((1+D)^S.card) := fun t => by
    have hsub : St t ⊆ S := Finset.filter_subset _ _
    refine (h1 (St t) t (hsub.trans hSL) (fun i hi j hj => hS i (hsub hi) j (hsub hj))
      (fun i hi => (Finset.mem_filter.1 hi).2.1) f fun i _ w => dens_sum _ _ _).trans ?_
    rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hD, ENNReal.ofReal_one]
    exact pow_le_pow_right₀ le_self_add (Finset.card_le_card hsub)
  have hlift := lift_bound hs hf n hT a hC (hdom _ h3) Φ hΦr (by positivity) hΦb
  set lift := S20.liftedLaw c (helperExperiment c buffers s interval) n with hl
  have hprob : IsProbabilityMeasure lift := actual_lift_probability hf n
  have hstep : ∀ i ∈ S, levelCost c buffers s interval e a n i ≤
      ∫⁻ x, (if i ∈ St (x.2 a).toNat then lg (g i (x.2 a).toNat (letters M x.1.main)) else 0) ∂lift := by
    intro i hi
    unfold levelCost
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    unfold liftedRecords
    simp only
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      ← lintegral_indicator .of_discrete]
    refine lintegral_mono_ae ?_
    filter_upwards [lifted_perimeter hs hf n] with x hx
    refine indicator_apply_le' (fun hxB => ?_) (fun _ => zero_le)
    obtain ⟨b1,b2,b3,b4⟩ := buffered_read he a x hxB
    rw [hx] at b2 b3 b4
    have hmem : i ∈ St (x.2 a).toNat := Finset.mem_filter.2 ⟨hi,b1,b2⟩
    rw [ite_eq_left hmem]
    refine le_of_eq (congrArg lg ?_)
    simp only [wordCode]
    rw [b3, b4]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← lintegral_finsetSum _ fun i _ => measurable_of_countable _]
  calc _ ≤ ∫⁻ x, (Φ (x.2 a).toNat (letters M x.1.main) / ENNReal.ofReal A +
        ENNReal.ofReal (Real.log A)) ∂lift := by
        refine lintegral_mono fun x => ?_
        rw [← Finset.sum_filter]
        have hset : S.filter (fun i => i ∈ St (x.2 a).toNat) = St (x.2 a).toNat := by
          ext i; simp only [St, Finset.mem_filter]; tauto
        rw [hset]
        exact lg_sum _ _ (fun i => hfin _ _ _) hA
    _ = (∫⁻ x, Φ (x.2 a).toNat (letters M x.1.main) ∂lift) / ENNReal.ofReal A +
        ENNReal.ofReal (Real.log A) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ (measurable_of_countable _)]
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        exact (ENNReal.div_le_div_right hlift _).trans ENNReal.div_self_le_one

end CriticalFK.P1398
