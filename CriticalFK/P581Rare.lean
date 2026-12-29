import CriticalFK.P581RingMass
import CriticalFK.P574Facts
import CriticalFK.P581Levels

/-! P581: two families of rare events for the typical law: ring steps with a long short block, and
two bases whose distance is comparable to the unit of time (pp. 184, 197). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P581
open I01 F14 S08 S19

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem rare_limit {δ C c₀ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => x n ^ c₀ * (C * (x n * (C * ((⌈x n ^ (2*c₀+4)⌉₊ : ℝ)+1)^4 *
      Real.exp (-(1/192) * ⌊x n ^ δ⌋₊) + C * ((⌈x n ^ (2*c₀+4)⌉₊:ℝ)+1) ^ (-(1/2) : ℝ))))) atTop (𝓝 0) := by
  set q := 2*c₀+4 with hq
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((c₀+1+4*q)/δ) (1/192) (by norm_num)).comp
    ((tendsto_rpow_atTop hδ).comp hx)).const_mul (C*C*81*Real.exp (1/192))
  have h2 := ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp hx).const_mul (C*C)
  have h3 := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hx.eventually_ge_atTop 1] with n hn
    have : 0 ≤ x n := by linarith
    positivity
  · filter_upwards [hx.eventually_ge_atTop 1] with n hn
    set y := x n
    have hy : 0 < y := by linarith
    have hyq : 1 ≤ y ^ q := Real.one_le_rpow hn (by linarith)
    have hK1 : ((⌈y^q⌉₊:ℝ)+1) ≤ 3 * y^q := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ y^q); linarith
    have hK2 : y^q ≤ (⌈y^q⌉₊:ℝ)+1 := (Nat.le_ceil _).trans (by linarith)
    have hf := Nat.lt_floor_add_one (y^δ)
    have e1 : Real.exp (-(1/192) * ⌊y^δ⌋₊) ≤ Real.exp (1/192) * Real.exp (-(1/192) * y^δ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : ((⌈y^q⌉₊:ℝ)+1)^4 ≤ 81 * y^(4*q) := by
      calc ((⌈y^q⌉₊:ℝ)+1)^4 ≤ (3 * y^q)^4 := by gcongr
        _ = 81 * y^(4*q) := by
          rw [mul_pow, ← Real.rpow_natCast (y^q) 4, ← Real.rpow_mul hy.le]; norm_num [mul_comm]
    have e3 : ((⌈y^q⌉₊:ℝ)+1) ^ (-(1/2) : ℝ) ≤ y ^ (-(c₀+2)) := by
      calc _ ≤ (y^q) ^ (-(1/2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hK2 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hy.le]; congr 1; rw [hq]; ring
    have e4 : (y^δ) ^ ((c₀+1+4*q)/δ) = y^c₀ * y * y^(4*q) := by
      rw [← Real.rpow_mul hy.le, mul_div_cancel₀ _ hδ.ne', Real.rpow_add hy, Real.rpow_add hy,
        Real.rpow_one]
    have e5 : y^c₀ * y * y ^ (-(c₀+2)) = y ^ (-1 : ℝ) := by
      nth_rw 2 [← Real.rpow_one y]
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    simp only [Function.comp_apply]
    rw [e4]
    calc y^c₀ * (C * (y * (C * ((⌈y^q⌉₊:ℝ)+1)^4 * Real.exp (-(1/192) * ⌊y^δ⌋₊) +
          C * ((⌈y^q⌉₊:ℝ)+1) ^ (-(1/2) : ℝ))))
        ≤ y^c₀ * (C * (y * (C * (81 * y^(4*q)) * (Real.exp (1/192) * Real.exp (-(1/192) * y^δ)) +
          C * y ^ (-(c₀+2))))) := by gcongr
      _ = C*C*81*Real.exp (1/192) * (y^c₀ * y * y^(4*q) * Real.exp (-(1/192) * y^δ)) +
          C*C * (y^c₀ * y * y ^ (-(c₀+2))) := by ring
      _ = _ := by rw [e5]

/-- A property of the lifted sample alone. -/
theorem typical_fst (n : ℕ) [IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n)]
    (A : Set (HelperSample × (Fin c.moment → ℤ))) :
    S20.typicalLaw c (helperExperiment c buffers s interval) n {z | z.1 ∈ A} ≤
      S20.liftedLaw c (helperExperiment c buffers s interval) n A := by
  rw [P574.typical_apply _ n .of_discrete]
  change _ * ∑ i ∈ _, S20.liftedLaw c (helperExperiment c buffers s interval) n A ≤ _
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)

/-- Samples with a ring step which has a short block of at least `l` runs. -/
def RingBad (l : ℕ) : Set (HelperSample × (Fin c.moment → ℤ)) :=
  {x | ∃ a ∈ x.1.main.word, ShortStep l a}

theorem ring_rare (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    ∃ l : ℕ → ℕ, (∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), (l n : ℝ) ≤ levelPerimeter c (s n) i) ∧
      Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
        {z | z.1 ∈ RingBad (c := c) (l n)}) atTop (𝓝 0) := by
  obtain ⟨c₀,hc₀,hL⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  obtain ⟨C₁,hC₁,p₀,hW⟩ := word_union
  obtain ⟨C₂,hC₂,N,hM⟩ := mass_bound
  have hδ := (P398.valid_facts hs.1).1
  set δ := c.exponents.delta/2 with hδd
  have hδ0 : 0 < δ := by linarith
  set C := max C₁ C₂
  have hP := hs.2.1
  refine ⟨fun n => ⌊(s n).pStar ^ δ⌋₊, ?_, ?_⟩
  · filter_upwards [P398.units hs 0, P398.logs_large hs 0 5, hP.eventually_gt_atTop 1] with n h1 h2 h3 i hi
    have hy := interval_sub hs.1 (s n) (level_interval hs.1 hi)
    obtain ⟨h4,h5⟩ := h2 _ hy
    have h6 := (h1 _ hy.1 hy.2).2.1
    have h0 : 0 < (s n).pStar := by linarith
    have h7 : (s n).pStar ^ δ ≤ S20.tangentTime (s n) (Real.log c.shellRatio * i) := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) h4, Real.log_rpow h0]
      exact h6
    refine (Nat.floor_le (Real.rpow_nonneg h0.le _)).trans (h7.trans ?_)
    have hpi := P398.pi_sq_bounds
    change _ ≤ 2 / Real.pi ^ 2 * S20.tangentTime (s n) (Real.log c.shellRatio * i) *
      Real.log (S20.tangentTime (s n) (Real.log c.shellRatio * i))
    have h8 : (1:ℝ)/5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc S20.tangentTime (s n) (Real.log c.shellRatio * i)
        = 1/5 * S20.tangentTime (s n) (Real.log c.shellRatio * i) * 5 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h8 h4.le) h5 (by norm_num) (by positivity)
  · have hlim := ENNReal.tendsto_ofReal (rare_limit hδ0 (C := C) (hC₁.le.trans (le_max_left _ _)) hc₀ hP)
    rw [ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    have hK : Tendsto (fun n => ⌈(s n).pStar ^ (2*c₀+4)⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp hP)
    have hlog : ∀ᶠ n in atTop, 6 ≤ Real.log (s n).p :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.2.2.1)).eventually_ge_atTop 6
    filter_upwards [hL, hs.2.2.1.eventually_ge_atTop p₀, hK.eventually_ge_atTop N,
      hP.eventually_ge_atTop 1, hs.2.2.2.2, hlog, P398.units hs 0] with n ⟨_,h2,h3⟩ hp hK h1 hr hl hu
    set y := (s n).pStar with hy
    have hy0 : 0 < y := by linarith
    have hNl : ((s n).N : ℝ) ≤ Real.log y := by
      have h4 := hr.2.2.2
      have h5 : (0:ℝ) ≤ (s n).k := Nat.cast_nonneg _
      have h6 : 0 ≤ Real.log y := Real.log_nonneg h1
      nlinarith
    have hpy : ((s n).p : ℝ) ≤ y := by
      have hv := P398.valid_facts hs.1
      have h4 := (hu 0 le_rfl (by
        have : 0 ≤ c.exponents.b * (s n).N := mul_nonneg (by linarith [hv.2.1]) (Nat.cast_nonneg _)
        linarith)).2.2.2.1
      have h5 : (0:ℝ) ≤ (s n).k := Nat.cast_nonneg _
      have hp0 : (0:ℝ) < (s n).p := by
        rcases Nat.eq_zero_or_pos (s n).p with h | h
        · rw [h] at hl; norm_num at hl
        · exact_mod_cast h
      exact (Real.log_le_log_iff hp0 hy0).1 (by linarith)
    have hbud : (segmentBudget (s n).p : ℝ) ≤ y := by
      refine (P398.budget_bounds hl).2.trans (le_trans ?_ hpy)
      rw [mul_div_assoc', div_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hl0 : 0 < ⌊y^δ⌋₊ := Nat.floor_pos.2 (Real.one_le_rpow h1 hδ0.le)
    refine (typical_fst n _).trans ((h3 _ (ENNReal.ofReal C * (ENNReal.ofReal y * ENNReal.ofReal
        (C * ((⌈y ^ (2*c₀+4)⌉₊ : ℝ)+1)^4 * Real.exp (-(1/192) * ⌊y ^ δ⌋₊) +
          C * ((⌈y ^ (2*c₀+4)⌉₊:ℝ)+1) ^ (-(1/2) : ℝ)))) fun t => ?_).trans ?_)
    · have e : helperLaw c.moment (s n).p {x | (x,t) ∈ RingBad (c := c) ⌊y^δ⌋₊} =
          finiteBalancedLaw (s n).p {z | ∃ a ∈ z.word, ShortStep ⌊y^δ⌋₊ a} := by
        rw [← P574.helper_marginal c.moment (s n).p, Measure.map_apply (measurable_of_countable _) .of_discrete]
        rfl
      rw [e]
      refine (hW _ hp _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (mul_le_mul' ?_ ((hM _ hK _ hl0).trans (ENNReal.ofReal_le_ofReal ?_))))
      · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hbud
      · have : C₂ ≤ C := le_max_right _ _
        gcongr
    · have hC0 : 0 ≤ C := hC₁.le.trans (le_max_left _ _)
      rw [← ENNReal.ofReal_mul hy0.le, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [Real.rpow_def_of_pos hy0, mul_comm]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hNl hc₀)

/-! ### Distances of bases comparable to the unit -/

/-- Levels at which two bases are farther than one unit but not farther than `A` units. -/
def CloseBases (c : S20.ScaleParameters) (S : S20.LargeParameters) (A : ℝ) :
    Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  {z | ∃ a b, levelTime c S z.2 < |(z.1.2 a : ℝ) - z.1.2 b| ∧
    |(z.1.2 a : ℝ) - z.1.2 b| ≤ A * levelTime c S z.2}

theorem close_count {g : ℝ} (hg : 0 < g) {T A D : ℝ} (S : Finset ℤ) {M : ℕ} (hM : Real.log A ≤ M * g)
    (hA : 0 < A) (hT : 0 < T) :
    (S.filter fun i : ℤ => T * Real.exp (-(g*i)) < D ∧ D ≤ A * (T * Real.exp (-(g*i)))).card ≤ M := by
  set F := S.filter fun i : ℤ => T * Real.exp (-(g*i)) < D ∧ D ≤ A * (T * Real.exp (-(g*i)))
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  set m := F.min' h
  have hm := (Finset.mem_filter.1 (F.min'_mem h)).2
  have hsub : F ⊆ Finset.Ico m (m+M) := by
    intro i hi
    have h1 := (Finset.mem_filter.1 hi).2
    refine Finset.mem_Ico.2 ⟨F.min'_le i hi, ?_⟩
    have h2 : Real.exp (-(g*m)) < A * Real.exp (-(g*i)) := by
      have : T * Real.exp (-(g*m)) < T * (A * Real.exp (-(g*i))) := by
        calc _ < D := hm.1
          _ ≤ A * (T * Real.exp (-(g*i))) := h1.2
          _ = _ := by ring
      exact lt_of_mul_lt_mul_left this hT.le
    rw [← Real.exp_log hA, ← Real.exp_add, Real.exp_lt_exp] at h2
    have h3 : g * ((i:ℝ) - m) < g * M := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 hg.le
    have h5 : (i:ℝ) < ((m + M : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  exact (Finset.card_le_card hsub).trans (by simp)

theorem close_rare (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    {A : ℝ} (hA : 0 < A) : Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
      (CloseBases c (s n) A)) atTop (𝓝 0) := by
  obtain ⟨c₀,-,hL⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  have hR : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hs.1.2.2.2.2.2.2.2
  have hg : 0 < Real.log c.shellRatio := Real.log_pos (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_ge (Real.log A / Real.log c.shellRatio)
  rw [div_le_iff₀ hg] at hM
  have h1 := ENNReal.tendsto_ofReal ((P511.logLevels_card_inv_tendsto hs).mul_const
    ((c.moment*c.moment*M : ℕ) : ℝ))
  rw [zero_mul, ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hL, P398.units hs 0, P511.logLevels_eventually_nonempty hs] with n ⟨_,h2,_⟩ hu hne
  have hT : 0 < (s n).T := (hu 0 le_rfl (by
    have hv := P398.valid_facts hs.1
    have : 0 ≤ c.exponents.b * (s n).N := mul_nonneg (by linarith [hv.2.1]) (Nat.cast_nonneg _)
    linarith)).1
  have hcard : (0:ℝ) < ((S20.logLevels c (s n)).card : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
  rw [P574.typical_apply _ n .of_discrete, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine mul_le_mul_right ?_ _
  change ∑ i ∈ S20.logLevels c (s n), _ ≤ _
  calc ∑ i ∈ S20.logLevels c (s n), S20.liftedLaw c (helperExperiment c buffers s interval) n
          {x | (x,i) ∈ CloseBases c (s n) A}
      = ∫⁻ x, ∑ i ∈ S20.logLevels c (s n), {x | (x,i) ∈ CloseBases c (s n) A}.indicator 1 x
          ∂S20.liftedLaw c (helperExperiment c buffers s interval) n := by
        rw [lintegral_finsetSum _ fun _ _ => measurable_of_countable _]
        exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one .of_discrete).symm
    _ ≤ ∫⁻ _, ((c.moment*c.moment*M : ℕ) : ℝ≥0∞)
          ∂S20.liftedLaw c (helperExperiment c buffers s interval) n := by
        refine lintegral_mono fun x => ?_
        let F : Fin c.moment × Fin c.moment → Finset ℤ := fun ab => (S20.logLevels c (s n)).filter
          fun i : ℤ => (s n).T * Real.exp (-(Real.log c.shellRatio*i)) < |(x.2 ab.1 : ℝ) - x.2 ab.2| ∧
            |(x.2 ab.1 : ℝ) - x.2 ab.2| ≤ A * ((s n).T * Real.exp (-(Real.log c.shellRatio*i)))
        have h3 : ∑ i ∈ S20.logLevels c (s n),
            {x | (x,i) ∈ CloseBases c (s n) A}.indicator
              (1 : HelperSample × (Fin c.moment → ℤ) → ℝ≥0∞) x =
            (((S20.logLevels c (s n)).filter fun i => (x,i) ∈ CloseBases c (s n) A).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : (x,i) ∈ CloseBases c (s n) A <;> simp [indicator, h]
        have h4 : (S20.logLevels c (s n)).filter (fun i => (x,i) ∈ CloseBases c (s n) A) ⊆
            Finset.univ.biUnion F := by
          intro i hi
          obtain ⟨hi,a,b,h5⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_biUnion.2 ⟨(a,b), Finset.mem_univ _, Finset.mem_filter.2 ⟨hi,h5⟩⟩
        rw [h3]
        refine Nat.cast_le.2 ((Finset.card_le_card h4).trans ((Finset.card_biUnion_le).trans ?_))
        refine (Finset.sum_le_card_nsmul _ _ M fun ab _ => close_count hg _ hM hA hT).trans ?_
        simp
    _ = _ := by simp

end CriticalFK.P581
