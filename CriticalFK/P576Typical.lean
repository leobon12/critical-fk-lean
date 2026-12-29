import CriticalFK.P576Levels

/-! A conditionally rare event of the letters of a helper run is rare at a typical scale of
the biased sample (adaptive form of `P574SeenTypical`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- End of the letters which are read by window `j`, cut at `κ`. -/
def topAt (j κ : ℕ) (r : ℝ) : ℕ := lowAt j r + span r κ

lemma low_mono (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : lowAt (2*j+1) r ≤ lowAt j r := by
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hr)
  unfold S20.windowInner
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

lemma low_lt_top (j κ : ℕ) {r : ℝ} (hr : 1 ≤ r) : lowAt (2*j+1) r < topAt j κ r := by
  have h1 := low_mono j (zero_le_one.trans hr)
  have h2 : 1 ≤ span r κ := by
    refine Nat.le_floor ?_
    have : (0:ℝ) ≤ κ := Nat.cast_nonneg _
    push_cast; nlinarith
  unfold topAt; omega

lemma top_le (j κ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    topAt j κ r ≤ lowAt (2*j+1) r + span r (κ+1) := by
  have h1 : lowAt j r ≤ ⌊r⌋₊ := by
    refine Nat.floor_le_floor (mul_le_of_le_one_left hr ?_)
    unfold S20.windowInner
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have h2 : ⌊r⌋₊ + span r κ ≤ span r (κ+1) := by
    refine Nat.le_floor ?_
    have h3 : ((⌊r⌋₊ : ℕ) : ℝ) ≤ r := Nat.floor_le hr
    have h4 : ((span r κ : ℕ) : ℝ) ≤ ((κ:ℝ)+1) * r := Nat.floor_le (by positivity)
    push_cast; linarith
  unfold topAt; omega

/-- The mean number of scales at which a conditionally rare event of the run occurs is small. -/
theorem seen_typical_adaptive (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    {C : ℝ≥0∞} (hC : C < ∞) {p₀ : ℕ} (hF : Fresh C p₀)
    (a : Fin c.moment) (coordinate : Fin 2) (past : Bool) (k : Fin (2 * c.moment)) (h : ℤ)
    (j κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ V : ℕ → ℤ → Set (ℕ → RawMove), (∀ n i, MeasurableSet (V n i)) →
      (∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
        Dep (Iio (topAt j κ (unitAt c (s n) h i))) (V n i) ∧
        CondBound (lowAt (2*j+1) (unitAt c (s n) h i)) (V n i) β) →
      ∀ᶠ n in atTop, S20.typicalLaw c (helperExperiment c buffers s interval) n
        {x | x.1.1 ∈ Seen x.1.2 a coordinate past k (unitAt c (s n) h x.2) (V n x.2)} ≤
          ENNReal.ofReal ε := by
  obtain ⟨c₀,hc₀,hlift⟩ := lifted_bound hs hl
  have hf := P398.valid_facts hs.1
  obtain ⟨hR,hlog⟩ := log_ratio hs
  have hl0 : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  set c₁ := (c.bMinus - c.aPlus) / Real.log c.shellRatio with hc₁
  have hc₁0 : 0 < c₁ := div_pos (sub_pos.mpr hs.1.2.2.1) hl0
  set m := 2 * ((2*j+1)+1) * ((κ+1)+2) with hm
  have hm0 : 0 < m := by positivity
  have hm2 : 2 * ((2*j+1)+1) * ((κ+1)+2) ≤ 2^m := (Nat.lt_two_pow_self (n := m)).le
  set K := m * (2 * c₀ / c₁ + 2) / ε + 1 with hK
  have hK0 : 0 < K := by positivity
  have hC1 : C + 1 ≠ ∞ := by finiteness
  have hC0 : C + 1 ≠ 0 := by simp
  set β := ENNReal.ofReal (Real.exp (-K)) / (C+1) with hβ
  have hβ0 : 0 < β := ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hC1
  have hCβ : (C+1) * β = ENNReal.ofReal (Real.exp (-K)) := ENNReal.mul_div_cancel hC0 hC1
  refine ⟨β,hβ0,fun V hVm hLe => ?_⟩
  set b₀ := smallBudget p₀
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hM1 : (1:ℝ) ≤ 4 * ((j:ℝ)+1) * (b₀+1) + (κ+2) := by
    have h1 : (0:ℝ) ≤ 4 * ((j:ℝ)+1) * (b₀+1) := by positivity
    linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)]
  filter_upwards [hlift, hLe, units_large hs h hM1, hs.2.2.1.eventually_ge_atTop 1,
    hN.eventually_ge_atTop (4/c₁), hN.eventually_ge_atTop (1/(c₀+1))] with n h1 h2 h3 hp h4 h5
  set E := helperExperiment c buffers s interval with hE
  obtain ⟨hζ,hQ,hB⟩ := h1
  set Λ := S20.logLevels c (s n) with hΛ
  set r : ℤ → ℝ := fun i => unitAt c (s n) h i with hr
  set Q := S20.liftedLaw c E n with hQd
  have hN0 : 0 ≤ ((s n).N : ℝ) := Nat.cast_nonneg _
  -- facts on one unit
  have hj1 : (1:ℝ) ≤ (j:ℝ)+1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hb0 : (0:ℝ) ≤ b₀ := Nat.cast_nonneg _
  have hκ0 : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  have hrbig : ∀ i ∈ Λ, 4 * ((j:ℝ)+1) * (b₀+1) ≤ r i ∧ 4 * ((j:ℝ)+1) ≤ r i ∧ 0 < r i ∧
      ((κ:ℝ)+2) * r i ≤ (s n).T := by
    intro i hi
    have h6 := h3 i hi
    have h7 : 4 * ((j:ℝ)+1) * (b₀+1) ≤ r i := le_trans (by linarith) h6.1
    have h8 : 4 * ((j:ℝ)+1) ≤ 4 * ((j:ℝ)+1) * (b₀+1) := le_mul_of_one_le_right (by positivity) (by linarith)
    have h9 : 0 < r i := by linarith
    refine ⟨h7,h8.trans h7,h9,le_trans (mul_le_mul_of_nonneg_right ?_ h9.le) h6.2⟩
    have : (0:ℝ) ≤ 4 * ((j:ℝ)+1) * (b₀+1) := by positivity
    linarith
  have hw0 : 0 ≤ S20.windowInner j := by unfold S20.windowInner; positivity
  have hw1 : S20.windowInner j ≤ 1 := by
    unfold S20.windowInner; rw [div_le_one (by positivity)]; exact hj1
  have hlo : ∀ i ∈ Λ, b₀ ≤ lowAt (2*j+1) (r i) := by
    intro i hi
    refine Nat.le_floor ?_
    have h6 := (hrbig i hi).1
    have h7 : S20.windowInner (2*j+1) * r i = r i / (2 * ((j:ℝ)+1)) := by
      unfold S20.windowInner; push_cast; field_simp; ring
    rw [h7, le_div_iff₀ (by positivity)]
    nlinarith
  have hhi : ∀ i ∈ Λ, topAt j κ (r i) ≤ F14.segmentBudget (s n).p := by
    intro i hi
    obtain ⟨-,-,h7,h8⟩ := hrbig i hi
    have h9 : ((lowAt j (r i) : ℕ) : ℝ) ≤ S20.windowInner j * r i := Nat.floor_le (by positivity)
    have h10 : ((span (r i) κ : ℕ) : ℝ) ≤ ((κ:ℝ)+1) * r i := Nat.floor_le (by positivity)
    have h11 : ((topAt j κ (r i) : ℕ) : ℝ) ≤ (F14.segmentBudget (s n).p : ℕ) := by
      unfold topAt; push_cast
      have : (s n).T = (F14.segmentBudget (s n).p : ℝ) := rfl
      rw [← this]
      nlinarith
    exact_mod_cast h11
  let B : ℤ → Set (HelperSample × (Fin c.moment → ℤ)) := fun i =>
    {x | x.1 ∈ Seen x.2 a coordinate past k (r i) (V n i)}
  -- one residue class
  have hclass : ∀ v ∈ Finset.Ico (0:ℤ) m, ∑ i ∈ Λ.filter (fun i => i % (m:ℤ) = v), Q.real (B i) ≤
      (c₀ * (s n).N + Λ.card + 1) / K := by
    intro v _
    set S := Λ.filter (fun i => i % (m:ℤ) = v) with hS
    refine (count_events Q S B (fun _ => .of_discrete) (A := c₀ * (s n).N) hK0 ?_).trans ?_
    · intro S' hS'
      have hSΛ : ∀ i ∈ S', i ∈ Λ := fun i hi => (Finset.mem_filter.mp (hS' hi)).1
      refine hB _ _ fun t => ?_
      rw [← hCβ]
      by_cases hne : S'.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.notMem_empty, false_imp_iff, implies_true, Finset.card_empty, pow_zero]
        exact prob_le_one (μ := helperLaw c.moment (s n).p)
      obtain ⟨i₀,hi₀⟩ := hne
      have hbT : b₀ ≤ F14.segmentBudget (s n).p := by
        have h6 := hlo i₀ (hSΛ _ hi₀); have h7 := hhi i₀ (hSΛ _ hi₀)
        have h8 := low_lt_top j κ (r := r i₀) (by have := (hrbig i₀ (hSΛ _ hi₀)).2.1; linarith)
        omega
      have hapart : ∀ i ∈ S', ∀ i' ∈ S', i < i' →
          topAt j κ (r i') ≤ lowAt (2*j+1) (r i) := by
        intro i hi i' hi' hlt
        have e1 := (Finset.mem_filter.mp (hS' hi)).2
        have e2 := (Finset.mem_filter.mp (hS' hi')).2
        have hdvd : (m:ℤ) ∣ i' - i := 
          Int.ModEq.dvd (show i ≡ i' [ZMOD m] from e1.trans e2.symm)
        have hle : i + m ≤ i' := by
          have := Int.le_of_dvd (by omega) hdvd; omega
        refine (top_le j κ (hrbig i' (hSΛ i' hi')).2.2.1.le).trans
          (windows_apart (j := 2*j+1) (κ := κ+1) hm2 ?_ (hrbig i' (hSΛ i' hi')).2.2.1.le
            (unit_ratio hs n h hle))
        have := (hrbig i (hSΛ i hi)).2.1
        push_cast; linarith
      exact levels_bound_adaptive hF hp t a coordinate past k le_rfl hbT S' r
        (fun i => V n i) (fun i => lowAt (2*j+1) (r i)) (fun i => topAt j κ (r i))
        (fun i hi => low_lt_top j κ (by have := (hrbig i (hSΛ i hi)).2.1; linarith))
        (fun i _ => hVm n i) (fun i hi => (h2 i (hSΛ i hi)).1)
        (fun i hi => hlo i (hSΛ i hi)) (fun i hi => hhi i (hSΛ i hi))
        (fun i hi i' hi' hne => by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inr (hapart i hi i' hi' hlt)
          · exact Or.inl (hapart i' hi' i hi hlt))
        (fun i hi => (h2 i (hSΛ i hi)).2)
    · refine div_le_div_of_nonneg_right ?_ hK0.le
      have h6 : (S.card : ℝ) ≤ Λ.card := by exact_mod_cast Finset.card_filter_le _ _
      have h7 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h8 : (S.card : ℝ) * Real.log 2 ≤ S.card * 1 :=
        mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
      linarith
  have hsum : ∑ i ∈ Λ, Q.real (B i) ≤ m * ((c₀ * (s n).N + Λ.card + 1) / K) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Λ) (t := Finset.Ico (0:ℤ) m)
      (g := fun i => i % (m:ℤ)) (fun i _ => Finset.mem_Ico.mpr
        ⟨Int.emod_nonneg _ (by exact_mod_cast hm0.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hm0)⟩)]
    refine (Finset.sum_le_sum hclass).trans ?_
    simp
  -- the number of levels is of order `N`
  have hcard : c₁ * (s n).N / 2 ≤ (Λ.card : ℝ) ∧ (1:ℝ) ≤ Λ.card := by
    have h6 := levels_lower c (s n)
    rw [← hc₁, ← hΛ] at h6
    have h7 : 4 ≤ c₁ * (s n).N := by
      have := (div_le_iff₀ hc₁0).mp h4; linarith
    constructor <;> linarith
  have hcard0 : (0:ℝ) < Λ.card := by linarith [hcard.2]
  have hfinal : ∑ i ∈ Λ, Q.real (B i) ≤ ε * Λ.card := by
    refine hsum.trans ?_
    have h6 : c₀ * (s n).N + Λ.card + 1 ≤ (2 * c₀ / c₁ + 2) * Λ.card := by
      have : c₀ * (s n).N ≤ 2 * c₀ / c₁ * Λ.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0]
        nlinarith [hcard.1]
      linarith [hcard.2]
    have h7 : m * (2 * c₀ / c₁ + 2) ≤ ε * K := by
      have h9 : ε * K = m * (2 * c₀ / c₁ + 2) + ε := by
        rw [hK]; field_simp
      rw [h9]; linarith
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    calc _ ≤ m * ((2 * c₀ / c₁ + 2) * Λ.card) := by gcongr
      _ = m * (2 * c₀ / c₁ + 2) * Λ.card := by ring
      _ ≤ ε * K * Λ.card := by gcongr
      _ = _ := by ring
  rw [typical_apply E n .of_discrete]
  have h8 : ∑ i ∈ Λ, Q (B i) ≤ ENNReal.ofReal ε * Λ.card := by
    have : ∑ i ∈ Λ, Q (B i) = ENNReal.ofReal (∑ i ∈ Λ, Q.real (B i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ofReal_measureReal).symm
    rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hε.le]
    exact ENNReal.ofReal_le_ofReal hfinal
  have hc0 : (Λ.card : ℝ≥0∞) ≠ 0 := by
    have : 0 < Λ.card := by exact_mod_cast hcard0
    exact_mod_cast this.ne'
  calc _ ≤ (Λ.card : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ε * Λ.card) := mul_le_mul_right h8 _
    _ = ENNReal.ofReal ε * ((Λ.card : ℝ≥0∞)⁻¹ * Λ.card) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), mul_one]

end CriticalFK.P576
