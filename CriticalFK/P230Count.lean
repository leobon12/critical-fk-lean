import CriticalFK.S05Defs

/-! P230: a clock which is recovered from dyadic windows of the sizes, for births ordered by a
raw time. If the birth times in the recovered clock obey the law of large numbers of ALL small
sizes below the lifetime, then every raw time has it, with the same clock. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230

/-- Number of indices of `I` with size in `(ε, 2ε]`. -/
def cnt (l : ℕ → ℝ) (I : Set ℕ) (ε : ℝ) : ℝ := ({n | n ∈ I ∧ l n ∈ Ioc ε (2 * ε)}.ncard : ℝ)

/-- The recovered clock of the set `I`. -/
def recov (l : ℕ → ℝ) (I : Set ℕ) : ℝ :=
  limUnder atTop fun m : ℕ => cnt l I ((1 / 2 : ℝ) ^ m) / S05.countRate 2 ((1 / 2 : ℝ) ^ m)

theorem rate_two (ε : ℝ) : S05.countRate 2 ε = (2 * ε)⁻¹ := by
  have h1 : S05.index 2 = 1 := by norm_num [S05.index, S05.kappa]
  unfold S05.countRate
  rw [h1, mul_one, Real.cos_pi, Real.rpow_neg_one, Real.rpow_neg_one, mul_inv]
  norm_num

theorem dyad_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => c * (1 / 2 : ℝ) ^ m) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => by
    simp only [mem_Ioi]; positivity⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul c

theorem recov_eq {l : ℕ → ℝ} {I : Set ℕ} {a : ℝ}
    (h : Tendsto (fun ε => 2 * ε * cnt l I ε) (𝓝[>] 0) (𝓝 a)) : recov l I = a := by
  refine Tendsto.limUnder_eq ((h.comp (dyad_tendsto one_pos)).congr fun m => ?_)
  rw [rate_two, div_inv_eq_mul, Function.comp, one_mul, mul_comm]

/-- The same law with all sizes multiplied by `b`. -/
theorem scaled_tendsto {l : ℕ → ℝ} {I : Set ℕ} {a : ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun ε => 2 * ε * cnt l I ε) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun ε => 2 * ε * cnt (fun n => b * l n) I ε) (𝓝[>] 0) (𝓝 (b * a)) := by
  have h1 : Tendsto (fun ε : ℝ => ε / b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => ε / b) (𝓝 0) (𝓝 (0 / b)) := tendsto_id.div_const b
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hb
  refine ((h.comp h1).const_mul b).congr fun ε => ?_
  have e : cnt (fun n => b * l n) I ε = cnt l I (ε / b) := by
    unfold cnt
    congr 2
    ext n
    refine and_congr_right fun _ => ?_
    simp only [mem_Ioc]
    rw [div_lt_iff₀ hb, ← mul_div_assoc, le_div_iff₀ hb, mul_comm (l n)]
  rw [e, Function.comp]
  field_simp

theorem limUnder_junk {f g : ℕ → ℝ} (hf : ¬ ∃ x, Tendsto f atTop (𝓝 x))
    (hg : ¬ ∃ x, Tendsto g atTop (𝓝 x)) : limUnder atTop f = limUnder atTop g := by
  unfold limUnder lim
  congr 1
  funext x
  exact propext ⟨fun h => absurd ⟨x, h⟩ hf, fun h => absurd ⟨x, h⟩ hg⟩

variable {S : Set ℕ} {β q : ℕ → ℝ≥0} {l : ℕ → ℝ} {ζ : ℝ≥0∞}

/-- Births up to the raw time `s`. -/
def born (S : Set ℕ) (β : ℕ → ℝ≥0) (s : ℝ≥0) : Set ℕ := {n | n ∈ S ∧ β n ∈ Ioc 0 s}

theorem born_mono {s s' : ℝ≥0} (h : s ≤ s') : born S β s ⊆ born S β s' :=
  fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.trans h⟩

theorem cnt_le {I J : Set ℕ} {ε : ℝ} (h : I ⊆ J) (hf : {n | n ∈ J ∧ l n ∈ Ioc ε (2 * ε)}.Finite) :
    cnt l I ε ≤ cnt l J ε := by
  unfold cnt
  have h1 : {n | n ∈ I ∧ l n ∈ Ioc ε (2 * ε)} ⊆ {n | n ∈ J ∧ l n ∈ Ioc ε (2 * ε)} :=
    fun n hn => ⟨h hn.1, hn.2⟩
  exact_mod_cast ncard_le_ncard h1 hf

theorem cnt_le_add {I J N : Set ℕ} {ε : ℝ} (h : I ⊆ J ∪ N) (hN : N.Finite)
    (hf : {n | n ∈ J ∧ l n ∈ Ioc ε (2 * ε)}.Finite) : cnt l I ε ≤ cnt l J ε + N.ncard := by
  unfold cnt
  have h1 : {n | n ∈ I ∧ l n ∈ Ioc ε (2 * ε)} ⊆ {n | n ∈ J ∧ l n ∈ Ioc ε (2 * ε)} ∪ N := by
    rintro n ⟨hn, hl⟩
    exact (h hn).imp (fun hj => ⟨hj, hl⟩) id
  exact_mod_cast (ncard_le_ncard h1 (hf.union hN)).trans (ncard_union_le _ _)

/-- Windows are finite for small sizes as soon as the count has a positive limit. -/
theorem finite_of_tendsto {I : Set ℕ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun ε => 2 * ε * cnt l I ε) (𝓝[>] 0) (𝓝 a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {n | n ∈ I ∧ l n ∈ Ioc ε (2 * ε)}.Finite := by
  filter_upwards [h.eventually (lt_mem_nhds ha)] with ε hε
  by_contra hn
  unfold cnt at hε
  rw [Set.Infinite.ncard hn] at hε
  simp at hε

/-- **All raw times have the full law of large numbers**, if the births do not end at a finite
raw time. -/
theorem raw_clock_of (hq : ∀ n ∈ S, q n = (recov l (born S β (β n))).toNNReal)
    (hq0 : ∀ n ∈ S, 0 < q n) (hqζ : ∀ n ∈ S, (q n : ℝ≥0∞) < ζ)
    (hfin : ∀ t, {n | n ∈ S ∧ q n = t}.Finite)
    (hG : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      Tendsto (fun ε => 2 * ε * cnt l {n | n ∈ S ∧ q n ≤ t} ε) (𝓝[>] 0) (𝓝 (t : ℝ)))
    (hU : ∀ s, ∃ n ∈ S, s < β n) (s : ℝ≥0) :
    Tendsto (fun ε => 2 * ε * cnt l (born S β s) ε) (𝓝[>] 0) (𝓝 (recov l (born S β s))) := by
  -- windows below a surviving time are finite
  have hGf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      {n | n ∈ {n | n ∈ S ∧ q n ≤ t} ∧ l n ∈ Ioc ε (2 * ε)}.Finite := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | h0
    · refine Eventually.of_forall fun ε => ?_
      convert Set.finite_empty
      refine eq_empty_of_forall_notMem fun n hn => ?_
      exact (hq0 n hn.1.1).not_ge hn.1.2
    · exact finite_of_tendsto (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)) (hG t ht)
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
  have hBf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), {n | n ∈ born S β s ∧ l n ∈ Ioc ε (2 * ε)}.Finite := by
    refine (hGf t ht).mono fun ε hε => (hε.union hN).subset fun n hn => ?_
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
  have hsm : Tendsto (fun ε : ℝ => 2 * ε * (N.ncard : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * ε * (N.ncard : ℝ)) (𝓝 0) (𝓝 (2 * 0 * (N.ncard : ℝ))) :=
      (tendsto_id.const_mul 2).mul_const _
    rw [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have main : Tendsto (fun ε => 2 * ε * cnt l (born S β s) ε) (𝓝[>] 0) (𝓝 (σ : ℝ)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        exact h0.trans_le (by unfold cnt; positivity)
      · lift a to ℝ≥0 using h0
        obtain ⟨t₁, h1, h2⟩ := exists_between (NNReal.coe_lt_coe.1 ha)
        have h3 := (hG t₁ ((ENNReal.coe_lt_coe.2 h2).trans hσζ)).sub hsm
        rw [sub_zero] at h3
        filter_upwards [h3.eventually (lt_mem_nhds (NNReal.coe_lt_coe.2 h1)), hBf,
          self_mem_nhdsWithin] with ε h4 h5 h6
        have h6' : (0 : ℝ) < ε := h6
        have h7 := mul_le_mul_of_nonneg_left (cnt_le_add (hlow t₁ h2) hN h5)
          (by positivity : (0 : ℝ) ≤ 2 * ε)
        linarith
    · have h3 := (hG σ hσζ).add hsm
      rw [add_zero] at h3
      filter_upwards [h3.eventually (gt_mem_nhds ha), hGf σ hσζ, self_mem_nhdsWithin] with ε h4 h5 h6
      have h6' : (0 : ℝ) < ε := h6
      have h7 := mul_le_mul_of_nonneg_left (cnt_le_add hup hN h5)
        (by positivity : (0 : ℝ) ≤ 2 * ε)
      linarith
  rwa [recov_eq main]

end CriticalFK.P230
