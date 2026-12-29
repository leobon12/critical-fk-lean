import CriticalFK.P580Budget

/-! P580: U10.5-failure (p. 196) for the true exponent: records without a universal witness at the true
budget have small reference mass at every level, and small lifted mass on average. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

theorem logLevels_nonempty {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) : ∀ᶠ n in atTop, (S20.logLevels c (s n)).Nonempty := by
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hR : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hs.1.2.2.2.2.2.2.2
  have hlog : 0 < Real.log c.shellRatio := Real.log_pos (by linarith)
  have hd : 0 < (c.bMinus - c.aPlus) / Real.log c.shellRatio :=
    div_pos (by linarith [hs.1.2.2.1]) hlog
  filter_upwards [(hN.const_mul_atTop hd).eventually_ge_atTop 1] with n hn
  refine ⟨⌈c.aPlus * (s n).N / Real.log c.shellRatio⌉, Finset.mem_Icc.2 ⟨le_rfl, Int.le_floor.2 ?_⟩⟩
  have h1 := Int.ceil_lt_add_one (c.aPlus * (s n).N / Real.log c.shellRatio)
  have h2 : (c.bMinus - c.aPlus) / Real.log c.shellRatio * (s n).N =
      c.bMinus * (s n).N / Real.log c.shellRatio - c.aPlus * (s n).N / Real.log c.shellRatio := by
    ring
  rw [h2] at hn
  linarith

/-- The set of p. 196 for one level. -/
def failureSet (N : IncidenceNames) (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment)
    (n : ℕ) (i : ℤ) : Set PassageRecord :=
  {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R ∧
    N.apply R ∈ S20.witnessFailure (passageModel N c buffers s interval e a fun _ => i) n
      (S20.goodBudget c (S18.scale A) (s n))}

/-- The reference masses along any choice of levels. -/
theorem reference_small (hg : I01.E9_13_actual) (h15 : I01.L10_15_actual) {N : IncidenceNames}
    (hN : CertificatesFor N) {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ} (hb : buffers.Admissible)
    (hs : S20.AdmissibleSequence c s) (hx : CriticalExponent c.xi) {e : PassageCase}
    (a : Fin c.moment) (he : e.Valid c.moment) {level : ℕ → ℤ}
    (hl : ∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) :
    Tendsto (fun n => referenceRecord e (levelTime c (s n) (level n))
      (levelPerimeter c (s n) (level n))
      (failureSet N c buffers s interval e a n (level n))) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, κ, r₀, hκ, hκ', h15⟩ := h15 c.moment e he
  let K : ℕ → ℝ := fun n => S20.goodBudget c (S18.scale A) (s n) /
    S18.scale A (levelPerimeter c (s n) (level n))
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [budget hg hs hx b, hl] with n h1 h2
    exact (le_div_iff₀ (scale_pos _)).2 (h1 _ h2)
  have h := hN c buffers s interval e a level δ K hb hs hx he hδ hl hK
  have h' : Tendsto (fun n => κ⁻¹ * targetedRecords e δ (levelTime c (s n) (level n))
      (levelPerimeter c (s n) (level n)) (failureSet N c buffers s interval e a n (level n)))
      atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 hκ.ne'))
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : K n * S18.scale A (levelPerimeter c (s n) (level n)) =
        S20.goodBudget c (S18.scale A) (s n) := div_mul_cancel₀ _ (scale_pos _).ne'
    dsimp only [passageModel]
    rw [h3]; rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [levelTime_large hs r₀, hl] with n hn hln
  obtain ⟨-, hdom⟩ := h15 _ (hn _ hln)
  have h4 := hdom (failureSet N c buffers s interval e a n (level n))
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSpace.measurableSet_top,
    inter_eq_left.2 (fun R hR => hR.1)] at h4
  calc _ = κ⁻¹ * (κ * referenceRecord e (levelTime c (s n) (level n))
        (levelPerimeter c (s n) (level n))
        (failureSet N c buffers s interval e a n (level n))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ.ne' hκ'.ne, one_mul]
    _ ≤ _ := mul_le_mul_right h4 _

/-- U10.5-failure, p. 196, for the true exponent. -/
theorem U10_5_failure_actual_of (hg : I01.E9_13_actual) (h14 : I01.L10_14_actual)
    (h15 : I01.L10_15_actual) : U10_5_failure_actual := by
  intro N hN c buffers s interval hb hs hp hx e a he F
  have h1 : Tendsto (fun n => ⨆ i ∈ S20.logLevels c (s n),
      referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (F n i)) atTop (𝓝 0) := by
    have hex : ∀ n, ∃ i : ℤ, (S20.logLevels c (s n)).Nonempty → i ∈ S20.logLevels c (s n) ∧
        ⨆ i ∈ S20.logLevels c (s n),
          referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (F n i) =
        referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (F n i) := by
      intro n
      by_cases h : (S20.logLevels c (s n)).Nonempty
      · obtain ⟨i, hi, h2⟩ := Finset.exists_mem_eq_sup' h fun i =>
          referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (F n i)
        exact ⟨i, fun _ => ⟨hi, by rw [← h2, Finset.sup'_eq_sup, Finset.sup_eq_iSup]⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose level hlevel using hex
    have hl : ∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n) := by
      filter_upwards [logLevels_nonempty hs] with n hn using (hlevel n hn).1
    refine (reference_small hg h15 hN (interval := interval) hb hs hx a he hl).congr' ?_
    filter_upwards [logLevels_nonempty hs] with n hn
    exact (hlevel n hn).2.symm
  exact ⟨h1, h14 c buffers s interval hb hs hp e a he F (fun n i R hR => hR.1) h1⟩

end CriticalFK.P580
