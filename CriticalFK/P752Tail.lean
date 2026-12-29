import CriticalFK.P471Plan

/-! A path which has small values before its end, and is approximated on compact
intervals by corner paths with uniform terminal control, tends to zero.
Only outer measures are used: no event below is claimed to be Borel. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P752
open P471 S07

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fatou's lemma for sets, with outer measures. -/
theorem exists_large_of_eventually {N : Set Ω} {E : ℕ → Set Ω} {q : ℝ≥0∞}
    (hN : ∀ᵐ w ∂μ, w ∈ N → ∀ᶠ m in atTop, w ∈ E m) (hq : q < μ N) (j : ℕ) :
    ∃ m, j ≤ m ∧ q < μ (E m) := by
  have hle : μ N ≤ μ (⋃ M, ⋂ m ≥ M, E m) := measure_mono_ae (hN.mono fun w hw hn => by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hw hn)
    exact mem_iUnion.2 ⟨M, mem_iInter₂.2 hM⟩)
  have hmono : Monotone fun M : ℕ => ⋂ m ≥ M, E m := fun M M' h =>
    biInter_mono (fun _ hm => le_trans h hm) fun _ _ => Subset.rfl
  rw [hmono.measure_iUnion] at hle
  obtain ⟨M, hM⟩ := lt_iSup_iff.1 (hq.trans_le hle)
  exact ⟨max M j, le_max_right _ _, hM.trans_le
    (measure_mono (biInter_subset_of_mem (le_max_left M j)))⟩

theorem small_of_not_bad {b : CornerPath} {ε δ : ℝ} (hb : b ∉ cornerTailBad ε δ)
    {t r : ℝ≥0} (ht : min (b.2.val t).1 (b.2.val t).2 ≤ δ) (hr : t ≤ r) :
    ‖b.2.val r‖ ≤ ε ∧ ‖Function.leftLim b.2.val r‖ ≤ ε := by
  constructor <;> by_contra h
  · exact hb ⟨t, ht, Or.inr ⟨r, hr, Or.inl (not_le.1 h)⟩⟩
  · exact hb ⟨t, ht, Or.inr ⟨r, hr, Or.inr (not_le.1 h)⟩⟩

theorem norm_shift {a : ℝ} (ha : 0 < a) : ‖((a, -a) : ℝ × ℝ)‖ = a := by
  simp [Prod.norm_def, abs_of_pos ha]

variable {b : ℕ → Ω → CornerPath} {L : Ω → ℝ≥0 → ℝ × ℝ} {τ : Ω → ℝ≥0∞} {a : ℕ → ℝ}

/-- The separation bounds give arbitrarily small values before the end. -/
theorem ae_small_value (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hsep : ∀ᵐ w ∂μ, ∀ n, ∃ t r : ℝ≥0, (r : ℝ≥0∞) < τ w ∧
      min ((b n w).2.val t).1 ((b n w).2.val t).2 ≤ a n ∧
      ‖L w r‖ ≤ ‖(b n w).2.val t‖ + ‖Function.leftLim (b n w).2.val t‖ + 2 * a n)
    (htail : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) →
      Tendsto δ atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {w | b (m n) w ∈ cornerTailBad ε (δ n)}) atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, ∀ η : ℝ, 0 < η → ∃ r : ℝ≥0, (r : ℝ≥0∞) < τ w ∧ ‖L w r‖ ≤ η := by
  have key : ∀ k : ℕ, ∀ᵐ w ∂μ, ∃ r : ℝ≥0, (r : ℝ≥0∞) < τ w ∧
      ‖L w r‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hη : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set η : ℝ := 1 / ((k : ℝ) + 1)
    refine ae_iff.2 (le_antisymm (ge_of_tendsto
      (htail id tendsto_id a ha0 ha (η / 4) (by positivity)) ?_) zero_le)
    filter_upwards [ha.eventually (gt_mem_nhds (show 0 < η / 4 by positivity))] with n hn
    refine measure_mono_ae (hsep.mono fun w hw hbad => ?_)
    by_contra hgood
    obtain ⟨t, r, hr, hmin, hle⟩ := hw n
    obtain ⟨h1, h2⟩ := small_of_not_bad hgood hmin le_rfl
    exact hbad ⟨r, hr, by simp only [id] at h1 h2; linarith⟩
  filter_upwards [ae_all_iff.2 key] with w hw η hη
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨r, hr, h⟩ := hw k
  exact ⟨r, hr, h.trans hk.le⟩

/-- A path cannot be small and later large: otherwise all nearby corner paths
from some index on would do the same. -/
theorem ae_stays_small [IsFiniteMeasure μ] (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hagree : ∀ᵐ w ∂μ, ∀ T : ℝ≥0, (T : ℝ≥0∞) < τ w → ∀ᶠ n in atTop, ∀ t ≤ T,
      (b n w).2.val t = L w t + (a n, -a n))
    (htail : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) →
      Tendsto δ atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {w | b (m n) w ∈ cornerTailBad ε (δ n)}) atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ≥0, r ≤ t →
      (t : ℝ≥0∞) < τ w → ‖L w r‖ ≤ δ → ‖L w t‖ ≤ ε := by
  have key : ∀ k : ℕ, ∀ᵐ w ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ≥0, r ≤ t →
      (t : ℝ≥0∞) < τ w → ‖L w r‖ ≤ δ → ‖L w t‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hδ : ∀ j, 0 < δ j := fun j => by positivity
    have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ae_iff]
    set N : Set Ω := {w | ¬∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ≥0, r ≤ t →
      (t : ℝ≥0∞) < τ w → ‖L w r‖ ≤ δ → ‖L w t‖ ≤ ε}
    by_contra hN
    have hlarge : ∀ j : ℕ, ∃ m, j ≤ m ∧
        μ N / 2 < μ {w | b m w ∈ cornerTailBad (ε / 2) (2 * δ j)} := by
      intro j
      refine exists_large_of_eventually (N := N) (hagree.mono fun w hw hn => ?_)
        (ENNReal.half_lt_self hN (measure_ne_top _ _)) j
      have hn' : ∃ r t : ℝ≥0, r ≤ t ∧ (t : ℝ≥0∞) < τ w ∧ ‖L w r‖ ≤ δ j ∧ ε < ‖L w t‖ := by
        by_contra hno
        refine hn ⟨δ j, hδ j, fun r t hrt ht hr => ?_⟩
        by_contra hlt
        exact hno ⟨r, t, hrt, ht, hr, not_le.1 hlt⟩
      obtain ⟨r, t, hrt, ht, hr, hlt⟩ := hn'
      filter_upwards [hw t ht, ha.eventually (gt_mem_nhds (hδ j)),
        ha.eventually (gt_mem_nhds (half_pos hε))] with n hn hnd hne
      refine ⟨r, ?_, Or.inr ⟨t, hrt, Or.inl ?_⟩⟩
      · refine (min_le_left _ _).trans ?_
        rw [hn r hrt]
        have h1 : (L w r).1 ≤ ‖L w r‖ := (Real.le_norm_self _).trans (norm_fst_le _)
        change (L w r).1 + a n ≤ _
        linarith
      · have h1 : ‖L w t‖ ≤ ‖(b n w).2.val t‖ + a n := by
          have h2 := norm_sub_le ((b n w).2.val t) (a n, -a n)
          rwa [norm_shift (ha0 n), hn t le_rfl, add_sub_cancel_right, ← hn t le_rfl] at h2
        linarith
    choose m hm hm' using hlarge
    have h0 := htail m (tendsto_atTop_mono hm tendsto_id) (fun j => 2 * δ j)
      (fun j => mul_pos two_pos (hδ j)) (by simpa using hδ0.const_mul 2) (ε / 2) (half_pos hε)
    have h1 := ge_of_tendsto h0 (Eventually.of_forall fun j => (hm' j).le)
    exact hN (by simpa using h1)
  filter_upwards [ae_all_iff.2 key] with w hw ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, h⟩ := hw k
  exact ⟨δ, hδ, fun r t hrt ht hr => (h r t hrt ht hr).trans hk.le⟩

theorem tendsto_end {f : ℝ≥0 → ℝ × ℝ} {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ r : ℝ≥0, (r : ℝ≥0∞) < T ∧ ‖f r‖ ≤ η)
    (hstay : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r t : ℝ≥0, r ≤ t →
      (t : ℝ≥0∞) < T → ‖f r‖ ≤ δ → ‖f t‖ ≤ ε) :
    Tendsto f (𝓝[<] T.toNNReal) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hstay (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hfr⟩ := hsmall δ hδ
  have hiff : ∀ x : ℝ≥0, x < T.toNNReal ↔ (x : ℝ≥0∞) < T := fun x => by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hT]
  have hlt : r < T.toNNReal := (hiff r).2 hr
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  rw [dist_zero_right]
  exact (h r t ht.1.le ((hiff t).1 ht.2) hfr).trans_lt
    (half_lt_self hε)

end CriticalFK.P752
