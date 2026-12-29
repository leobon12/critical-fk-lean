import CriticalFK.P230Count

/-! Recovery of the raw clock using only its dyadic windows. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open P230

private theorem dyadic_zero :
    Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem recov_eq_dyadic {l : ℕ → ℝ} {I : Set ℕ} {a : ℝ}
    (h : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m *
      cnt l I ((1 / 2 : ℝ) ^ m)) atTop (𝓝 a)) : recov l I = a := by
  refine Tendsto.limUnder_eq (h.congr fun m => ?_)
  rw [rate_two, div_inv_eq_mul, mul_comm]

theorem finite_of_dyadic_tendsto {l : ℕ → ℝ} {I : Set ℕ} {a : ℝ}
    (ha : 0 < a) (h : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m *
      cnt l I ((1 / 2 : ℝ) ^ m)) atTop (𝓝 a)) :
    ∀ᶠ m in atTop,
      {n | n ∈ I ∧ l n ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
  filter_upwards [h.eventually (lt_mem_nhds ha)] with m hm
  by_contra hn
  unfold cnt at hm
  rw [Set.Infinite.ncard hn] at hm
  simp at hm

variable {S : Set ℕ} {β q : ℕ → ℝ≥0} {l : ℕ → ℝ} {ζ : ℝ≥0∞}

/-- Every raw time has a convergent dyadic clock if the quantum-time counts
have that limit and births occur at arbitrarily late raw times. -/
theorem raw_dyadic_clock_of (hq : ∀ n ∈ S, q n = (recov l (born S β (β n))).toNNReal)
    (hq0 : ∀ n ∈ S, 0 < q n) (hqζ : ∀ n ∈ S, (q n : ℝ≥0∞) < ζ)
    (hfin : ∀ t, {n | n ∈ S ∧ q n = t}.Finite)
    (hG : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m *
        cnt l {n | n ∈ S ∧ q n ≤ t} ((1 / 2 : ℝ) ^ m)) atTop (𝓝 (t : ℝ)))
    (hU : ∀ s, ∃ n ∈ S, s < β n) (s : ℝ≥0) :
    Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m *
      cnt l (born S β s) ((1 / 2 : ℝ) ^ m)) atTop (𝓝 (recov l (born S β s))) := by
  -- windows below a surviving time are finite
  have hGf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ᶠ m in atTop,
      {n | n ∈ {n | n ∈ S ∧ q n ≤ t} ∧ l n ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | h0
    · refine Eventually.of_forall fun m => ?_
      convert Set.finite_empty
      refine eq_empty_of_forall_notMem fun n hn => ?_
      exact (hq0 n hn.1.1).not_ge hn.1.2
    · exact finite_of_dyadic_tendsto (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)) (hG t ht)
  let dy : ℝ≥0 → ℕ → ℝ := fun s m =>
    cnt l (born S β s) ((1 / 2 : ℝ) ^ m) / S05.countRate 2 ((1 / 2 : ℝ) ^ m)
  let C : Set ℝ≥0 := {s | ∃ x, Tendsto (dy s) atTop (𝓝 x)}
  have hdy : ∀ s ∈ C, Tendsto (dy s) atTop (𝓝 (recov l (born S β s))) := by
    rintro s ⟨x, hx⟩
    have : recov l (born S β s) = x := hx.limUnder_eq
    rwa [this]
  have hmono : ∀ s ∈ C, ∀ s' ∈ C, s ≤ s' → 0 < recov l (born S β s') →
      recov l (born S β s) ≤ recov l (born S β s') := by
    intro s hs s' hs' h h0
    refine le_of_tendsto_of_tendsto (hdy s hs) (hdy s' hs') ?_
    filter_upwards [(hdy s' hs').eventually (lt_mem_nhds h0)] with m hm
    have hf : {n | n ∈ born S β s' ∧ l n ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
      by_contra k
      have : cnt l (born S β s') ((1 / 2 : ℝ) ^ m) = 0 := by
        unfold cnt; rw [Set.Infinite.ncard k, Nat.cast_zero]
      simp only [dy, this, zero_div, lt_irrefl] at hm
    refine div_le_div_of_nonneg_right (cnt_le (born_mono h) hf) ?_
    rw [rate_two]; positivity
  -- births at raw times without a limit: they all have the same clock
  have hN : {n | n ∈ S ∧ β n ∉ C}.Finite := by
    rcases eq_empty_or_nonempty {n | n ∈ S ∧ β n ∉ C} with h0 | ⟨m, hm⟩
    · rw [h0]; exact finite_empty
    · refine (hfin (q m)).subset fun n hn => ⟨hn.1, ?_⟩
      rw [hq n hn.1, hq m hm.1]
      congr 1
      exact limUnder_junk hn.2 hm.2
  set N : Set ℕ := {n | n ∈ S ∧ β n ∉ C} with hNdef
  have hord : ∀ n ∈ S, ∀ m ∈ S, β n ∈ C → β m ∈ C → β n ≤ β m → q n ≤ q m := by
    intro n hn m hm h1 h2 h
    have h3 := hq0 m hm
    rw [hq m hm, Real.toNNReal_pos] at h3
    rw [hq n hn, hq m hm]
    exact Real.toNNReal_le_toNNReal (hmono _ h1 _ h2 h h3)
  -- a late birth with a limit
  obtain ⟨m₀, hm₀, hm₀C, hm₀s⟩ : ∃ m ∈ S, β m ∈ C ∧ s < β m := by
    obtain ⟨r, hr⟩ := (hN.image β).bddAbove
    obtain ⟨m, hm, h⟩ := hU (max s r)
    refine ⟨m, hm, ?_, (le_max_left _ _).trans_lt h⟩
    by_contra k
    exact ((le_max_right s r).trans_lt h).not_ge (hr ⟨m, ⟨hm, k⟩, rfl⟩)
  set t := q m₀ with htdef
  have ht : (t : ℝ≥0∞) < ζ := hqζ m₀ hm₀
  have hBt : ∀ n ∈ born S β s \ N, q n ≤ t := fun n hn => by
    have hnC : β n ∈ C := by by_contra k; exact hn.2 ⟨hn.1.1, k⟩
    exact hord n hn.1.1 m₀ hm₀ hnC hm₀C (hn.1.2.2.trans hm₀s.le)
  have hBf : ∀ᶠ m in atTop, {n | n ∈ born S β s ∧ l n ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
    refine (hGf t ht).mono fun m hε => (hε.union hN).subset fun n hn => ?_
    by_cases h : n ∈ N
    · exact .inr h
    · exact .inl ⟨⟨hn.1.1, hBt n ⟨hn.1, h⟩⟩, hn.2⟩
  set K : Set ℝ≥0 := q '' (born S β s \ N) with hK
  have hKb : BddAbove K := ⟨t, by rintro _ ⟨n, hn, rfl⟩; exact hBt n hn⟩
  set σ : ℝ≥0 := sSup K with hσ
  have hσt : σ ≤ t := csSup_le' (by rintro _ ⟨n, hn, rfl⟩; exact hBt n hn)
  have hσζ : (σ : ℝ≥0∞) < ζ := (ENNReal.coe_le_coe.2 hσt).trans_lt ht
  have hup : born S β s ⊆ {n | n ∈ S ∧ q n ≤ σ} ∪ N := by
    intro n hn
    by_cases h : n ∈ N
    · exact .inr h
    · exact .inl ⟨hn.1, le_csSup hKb ⟨n, ⟨hn, h⟩, rfl⟩⟩
  have hlow : ∀ t₁ < σ, {n | n ∈ S ∧ q n ≤ t₁} ⊆ born S β s ∪ N := by
    intro t₁ ht₁ n hn
    by_cases h : n ∈ N
    · exact .inr h
    have hnC : β n ∈ C := by by_contra k; exact h ⟨hn.1, k⟩
    have hne : K.Nonempty := by
      by_contra k
      rw [hσ, not_nonempty_iff_eq_empty.1 k, csSup_empty] at ht₁
      exact not_lt_bot ht₁
    obtain ⟨_, ⟨m, hm, rfl⟩, hmt⟩ := exists_lt_of_lt_csSup hne ht₁
    have hmC : β m ∈ C := by by_contra k; exact hm.2 ⟨hm.1.1, k⟩
    refine .inl ⟨hn.1, pos_iff_ne_zero.2 fun h0 => ?_, ?_⟩
    · have h1 : born S β (β n) = ∅ := by
        refine eq_empty_of_forall_notMem fun k hk => ?_
        rw [h0] at hk
        exact hk.2.1.not_ge hk.2.2
      have h2 : recov l (∅ : Set ℕ) = 0 := by
        refine recov_eq ?_
        simp [cnt]
      have := hq0 n hn.1
      rw [hq n hn.1, h1, h2] at this
      simp at this
    · by_contra k
      have h1 : q m ≤ q n := hord m hm.1.1 n hn.1 hmC hnC (hm.1.2.2.trans (not_le.1 k).le)
      exact (hmt.trans_le h1).not_ge hn.2
  have hsm : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m * (N.ncard : ℝ))
      atTop (𝓝 0) := by
    simpa using (dyadic_zero.const_mul 2).mul_const (N.ncard : ℝ)
  have main : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m *
      cnt l (born S β s) ((1 / 2 : ℝ) ^ m)) atTop (𝓝 (σ : ℝ)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h0 | h0
      · refine Eventually.of_forall fun m => ?_
        exact h0.trans_le (by unfold cnt; positivity)
      · lift a to ℝ≥0 using h0
        obtain ⟨t₁, h1, h2⟩ := exists_between (NNReal.coe_lt_coe.1 ha)
        have h3 := (hG t₁ ((ENNReal.coe_lt_coe.2 h2).trans hσζ)).sub hsm
        rw [sub_zero] at h3
        filter_upwards [h3.eventually (lt_mem_nhds (NNReal.coe_lt_coe.2 h1)), hBf]
          with m h4 h5
        have h7 := mul_le_mul_of_nonneg_left (cnt_le_add (hlow t₁ h2) hN h5)
          (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m)
        linarith
    · have h3 := (hG σ hσζ).add hsm
      rw [add_zero] at h3
      filter_upwards [h3.eventually (gt_mem_nhds ha), hGf σ hσζ] with m h4 h5
      have h7 := mul_le_mul_of_nonneg_left (cnt_le_add hup hN h5)
        (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m)
      linarith
  rwa [recov_eq_dyadic main]


end CriticalFK.P474
