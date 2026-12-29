import CriticalFK.P512Lift

/-! P512: an event of the letters on both sides of a base which is rare given the letters
nearer to the base is rare at a typical scale of the main experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

/-- Several scales at once, for one interior base. -/
lemma scales_bound {C : ℝ≥0∞} {p : ℕ}
    (hC : (finiteBalancedLaw p).map (fun z => fun i : Fin (F14.segmentBudget p) =>
      z.increment i) ≤ C • rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p))
    {m l : ℕ} (h1 : l ≤ m) (h2 : m + l ≤ F14.segmentBudget p) {I : Type*} (S : Finset I)
    (V : I → Set (ℕ → RawMove)) (lo hi : I → ℕ) (hlh : ∀ i ∈ S, lo i < hi i)
    (hV : ∀ i ∈ S, MeasurableSet (V i)) (hVd : ∀ i ∈ S, Dep (Iio (hi i)) (V i))
    (hhi : ∀ i ∈ S, hi i ≤ 2*l)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    {β : ℝ≥0∞} (hβ : ∀ i ∈ S, CondBound (lo i) (V i) β) :
    finiteBalancedLaw p {z | ∀ i ∈ S, tape z m ∈ V i} ≤ ((C+1) * β) ^ S.card := by
  have hPr : IsProbabilityMeasure (finiteBalancedLaw p) := P509.MainProbability_of _
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, pow_zero]; exact prob_le_one
  have hset : {z | ∀ i ∈ S, tape z m ∈ V i} = {z | tape z m ∈ ⋂ i ∈ S, V i} := by
    ext z; simp
  have hraw : raw (⋂ i ∈ S, V i) ≤ β ^ S.card := by
    have h := cond_prod S V lo hi hlh hV hVd hdis hβ [] (fun i _ => Nat.zero_le _)
    have he : splice [] ⁻¹' (⋂ i ∈ S, V i) = ⋂ i ∈ S, V i := by
      have : splice [] = id := by funext y i; simp [splice]
      rw [this, preimage_id]
    rwa [he] at h
  rw [hset]
  refine (tape_bound hC h1 h2 (Finset.measurableSet_biInter _ hV)
    (Dep.biInter fun i hi' => (hVd i hi').mono (Iio_subset_Iio (hhi i hi')))).trans ?_
  rw [mul_pow]
  exact mul_le_mul' (le_self_add.trans (le_self_pow₀ le_add_self (Finset.card_ne_zero.mpr hne))) hraw

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem main_typical (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (a : Fin c.moment) (h : ℤ) (j κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ V : ℕ → ℤ → Set (ℕ → RawMove), (∀ n i, MeasurableSet (V n i)) →
      (∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
        Dep (Iio (2 * topAt j κ (unitAt c (s n) h i))) (V n i) ∧
        CondBound (2 * lowAt (2*j+1) (unitAt c (s n) h i)) (V n i) β) →
      ∀ᶠ n in atTop, S20.typicalLaw c (mainExperiment c buffers s interval) n
        {x | tape x.1.1 (x.1.2 a).toNat ∈ V n x.2} ≤ ENNReal.ofReal ε := by
  obtain ⟨p₀,C,hC,hdom⟩ := P509.MainRawDomination_of
  obtain ⟨c₀,hc₀,hlift⟩ := lift_main hs hf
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
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hM1 : (1:ℝ) ≤ 4 * ((j:ℝ)+1) := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hM2 : (1:ℝ) ≤ (κ:ℝ)+2 := by linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)]
  filter_upwards [hlift, hLe, units_large hs h hM1, units_inner hs h hM2,
    hs.2.2.1.eventually_ge_atTop p₀, hN.eventually_ge_atTop (4/c₁)] with n h1 h2 h3 h3' hp h4
  set E := mainExperiment c buffers s interval with hE
  obtain ⟨hQ,hB⟩ := h1
  set Λ := S20.logLevels c (s n) with hΛ
  set r : ℤ → ℝ := fun i => unitAt c (s n) h i with hr
  set Q := S20.liftedLaw c E n with hQd
  have hN0 : 0 ≤ ((s n).N : ℝ) := Nat.cast_nonneg _
  have hj1 : (1:ℝ) ≤ (j:ℝ)+1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hrbig : ∀ i ∈ Λ, 4 * ((j:ℝ)+1) ≤ r i ∧ 1 ≤ r i := fun i hi =>
    ⟨(h3 i hi).1, hM1.trans (h3 i hi).1⟩
  have hw0 : 0 ≤ S20.windowInner j := by unfold S20.windowInner; positivity
  have hw1 : S20.windowInner j ≤ 1 := by
    unfold S20.windowInner; rw [div_le_one (by positivity)]; exact hj1
  set l := ⌊(s n).T * Real.exp (-c.exponents.a * (s n).N)⌋₊ with hl
  have hhi : ∀ i ∈ Λ, topAt j κ (r i) ≤ l := by
    intro i hi
    have h0 : 0 ≤ r i := by linarith [(hrbig i hi).2]
    have h9 : ((lowAt j (r i) : ℕ) : ℝ) ≤ S20.windowInner j * r i := Nat.floor_le (by positivity)
    have h10 : ((span (r i) κ : ℕ) : ℝ) ≤ ((κ:ℝ)+1) * r i := Nat.floor_le (by positivity)
    refine Nat.le_floor (le_trans ?_ (h3' i hi))
    unfold topAt; push_cast
    nlinarith
  let B : ℤ → Set (FiniteBalancedSample × (Fin c.moment → ℤ)) := fun i =>
    {x | tape x.1 (x.2 a).toNat ∈ V n i}
  have hclass : ∀ v ∈ Finset.Ico (0:ℤ) m, ∑ i ∈ Λ.filter (fun i => i % (m:ℤ) = v), Q.real (B i) ≤
      (c₀ * (s n).N + Λ.card + 1) / K := by
    intro v _
    set S := Λ.filter (fun i => i % (m:ℤ) = v) with hS
    refine (count_events Q S B (fun _ => .of_discrete) (A := c₀ * (s n).N) hK0 ?_).trans ?_
    · intro S' hS'
      have hSΛ : ∀ i ∈ S', i ∈ Λ := fun i hi => (Finset.mem_filter.mp (hS' hi)).1
      refine hB _ _ fun t ht => ?_
      rw [← hCβ]
      obtain ⟨u,hu,-,hu1,hu2,-⟩ := P509.candidate_iff c (s n) (interval n) (t a) (ht a)
      have hta : (t a).toNat = u := by omega
      have hx0 : 0 ≤ (s n).T * Real.exp (-c.exponents.a * (s n).N) :=
        mul_nonneg (P509.T_pos _).le (Real.exp_pos _).le
      have hlu : l ≤ u := by
        have : ((l:ℕ):ℝ) ≤ u := (Nat.floor_le hx0).trans hu1.le
        exact_mod_cast this
      have hul : u + l ≤ F14.segmentBudget (s n).p := by
        have h5 : ((u + l : ℕ) : ℝ) ≤ (F14.segmentBudget (s n).p : ℕ) := by
          have : (s n).T = (F14.segmentBudget (s n).p : ℝ) := rfl
          rw [← this]; push_cast
          have := Nat.floor_le hx0
          rw [mul_sub, mul_one] at hu2
          linarith
        exact_mod_cast h5
      have hapart : ∀ i ∈ S', ∀ i' ∈ S', i < i' →
          2 * topAt j κ (r i') ≤ 2 * lowAt (2*j+1) (r i) := by
        intro i hi i' hi' hlt
        have e1 := (Finset.mem_filter.mp (hS' hi)).2
        have e2 := (Finset.mem_filter.mp (hS' hi')).2
        have hdvd : (m:ℤ) ∣ i' - i :=
          Int.ModEq.dvd (show i ≡ i' [ZMOD m] from e1.trans e2.symm)
        have hle : i + m ≤ i' := by
          have := Int.le_of_dvd (by omega) hdvd; omega
        have hr' : 0 ≤ r i' := by linarith [(hrbig i' (hSΛ i' hi')).2]
        refine Nat.mul_le_mul_left 2 ((top_le j κ hr').trans
          (windows_apart (j := 2*j+1) (κ := κ+1) hm2 ?_ hr' (unit_ratio hs n h hle)))
        have := (hrbig i (hSΛ i hi)).1
        push_cast; linarith
      have hfin := scales_bound (hdom (s n).p hp) hlu hul S'
        (fun i => V n i) (fun i => 2 * lowAt (2*j+1) (r i)) (fun i => 2 * topAt j κ (r i))
        (fun i hi => Nat.mul_lt_mul_of_pos_left (low_lt_top j κ (hrbig i (hSΛ i hi)).2) two_pos)
        (fun i _ => hVm n i) (fun i hi => (h2 i (hSΛ i hi)).1)
        (fun i hi => Nat.mul_le_mul_left 2 (hhi i (hSΛ i hi)))
        (fun i hi i' hi' hne => by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inr (hapart i hi i' hi' hlt)
          · exact Or.inl (hapart i' hi' i hi hlt))
        (fun i hi => (h2 i (hSΛ i hi)).2)
      rw [← hta] at hfin
      exact hfin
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

end CriticalFK.P512
