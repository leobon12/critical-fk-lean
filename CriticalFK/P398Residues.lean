import CriticalFK.S20StatementsScales
import CriticalFK.P412Scales
import Mathlib.Data.Int.CardIntervalMod

/-! P398: E11.2, p.197 (no hypotheses). -/
noncomputable section
open Filter Set
open scoped Topology
namespace CriticalFK.P398

lemma phase_average (m : ℕ) (lo hi : ℤ) (bad : Finset ℤ) (hm : 0 < m) :
    (∑ phase : Fin m,
      ((Finset.Icc lo hi).filter fun i => i ∈ bad ∧ i % (m : ℤ) = phase.val).card) =
      ((Finset.Icc lo hi) ∩ bad).card := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fun i : ℤ => (⟨(i % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos i hm'; have := Int.emod_nonneg i hm'.ne'; omega⟩ : Fin m))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun φ _ => congrArg Finset.card ?_
  ext i
  have := Int.emod_nonneg i hm'.ne'
  simp only [Finset.mem_filter, Finset.mem_inter, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩

lemma residue_count (m phase : ℕ) (lo hi : ℤ) (hm : 0 < m) (hφ : phase < m) :
    |((m * ((Finset.Icc lo hi).filter
        (fun i => i % (m : ℤ) = phase)).card : ℕ) : ℝ) -
      ((Finset.Icc lo hi).card : ℝ)| ≤ 2 * m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hf : (Finset.Icc lo hi).filter (fun i => i % (m : ℤ) = phase) =
      (Finset.Ioc (lo - 1) hi).filter (fun i => i ≡ phase [ZMOD m]) := by
    ext i
    have : (phase : ℤ) % m = phase := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Int.ModEq, this]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
  have hc := Int.Ioc_filter_modEq_card (lo - 1) hi hm' phase
  rw [← hf] at hc
  have hmq : (0 : ℚ) < ((m : ℤ) : ℚ) := by exact_mod_cast hm'
  have key : ∀ x : ℤ, ∃ q : ℤ, ⌊((x : ℚ) - ((phase : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌋ = q ∧
      m * q ≤ x - phase ∧ x - phase < m * q + m := by
    intro x
    refine ⟨_, rfl, ?_, ?_⟩
    · have := Int.floor_le (((x : ℚ) - ((phase : ℤ) : ℚ)) / ((m : ℤ) : ℚ))
      rw [le_div_iff₀ hmq] at this
      have h : ⌊((x : ℚ) - ((phase : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌋ * (m : ℤ) ≤ x - (phase : ℤ) := by
        exact_mod_cast this
      linarith
    · have := Int.lt_floor_add_one (((x : ℚ) - ((phase : ℤ) : ℚ)) / ((m : ℤ) : ℚ))
      rw [div_lt_iff₀ hmq] at this
      have h : x - (phase : ℤ) <
          (⌊((x : ℚ) - ((phase : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌋ + 1) * (m : ℤ) := by
        exact_mod_cast this
      linarith
  obtain ⟨A, hA, hA1, hA2⟩ := key hi
  obtain ⟨B, hB, hB1, hB2⟩ := key (lo - 1)
  rw [hA, hB] at hc
  have hI : ((Finset.Icc lo hi).card : ℤ) = max (hi + 1 - lo) 0 := by
    rw [Int.card_Icc, Int.toNat_eq_max]
  generalize ((Finset.Icc lo hi).filter (fun i => i % (m : ℤ) = phase)).card = q at hc ⊢
  generalize (Finset.Icc lo hi).card = I at hI ⊢
  have hz : |((m * q : ℕ) : ℤ) - (I : ℤ)| ≤ 2 * m := by
    push_cast
    rw [hc, hI, abs_le]
    rcases le_total 0 (A - B) with h | h
    · rw [max_eq_left h]
      have hmul : (m : ℤ) * (A - B) = m * A - m * B := by ring
      rw [hmul]
      rcases max_cases (hi + 1 - lo) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
        constructor <;> nlinarith
    · rw [max_eq_right h]
      have hmul : (m : ℤ) * A ≤ m * B := mul_le_mul_of_nonneg_left (by linarith) hm'.le
      rcases max_cases (hi + 1 - lo) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
        constructor <;> linarith
  exact_mod_cast hz

lemma slow_stride (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (k : ℕ)
    (error : Fin k → ℕ → ℝ) (hs : S20.AdmissibleSequence c s)
    (he : ∀ i, Tendsto (error i) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, S20.SlowStride c s m ∧
      ∀ i, Tendsto (fun n => (m n : ℝ) * error i n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  set e : ℕ → ℝ := fun n => 1 / ((s n).N + 1 : ℝ) + ∑ i, |error i n| with hedef
  have hsum : ∀ n, 0 ≤ ∑ i, |error i n| := fun n => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hinv : ∀ n, 0 < 1 / ((s n).N + 1 : ℝ) := fun n => by positivity
  have hpos : ∀ n, 0 < e n := fun n => add_pos_of_pos_of_nonneg (hinv n) (hsum n)
  have h0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 1 / ((s n).N + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hN)
    have h2 : Tendsto (fun n => ∑ i, |error i n|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => (he i).abs
    simpa only [hedef, add_zero] using h1.add h2
  have hsq : Tendsto (fun n => √(e n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
  let m : ℕ → ℕ := fun n => ⌊1 / √(e n)⌋₊ + 1
  have hme : Tendsto (fun n => (m n : ℝ) * e n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (hpos n).le) (fun n => ?_)
      (by simpa using hsq.add h0)
    have hs0 := Real.sqrt_pos.2 (hpos n)
    have hfl : (m n : ℝ) ≤ 1 / √(e n) + 1 := by
      have := Nat.floor_le (a := 1 / √(e n)) (by positivity)
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    calc (m n : ℝ) * e n ≤ (1 / √(e n) + 1) * e n := mul_le_mul_of_nonneg_right hfl (hpos n).le
      _ = √(e n) + e n := by
        rw [add_mul, one_mul, one_div, inv_mul_eq_div, Real.div_sqrt]
  have hinvtop : Tendsto (fun n => 1 / √(e n)) atTop atTop := by
    simp only [one_div]
    exact (tendsto_nhdsWithin_iff.2 ⟨hsq, Eventually.of_forall fun n =>
      Real.sqrt_pos.2 (hpos n)⟩).inv_tendsto_nhdsGT_zero
  refine ⟨m, ⟨fun n => Nat.succ_pos _, ?_, ?_⟩, fun i => ?_⟩
  · exact (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hinvtop)
  · have hlim : Tendsto (fun n => 2 * |Real.log c.shellRatio| * ((m n : ℝ) * e n)) atTop (𝓝 0) := by
      simpa using hme.const_mul (2 * |Real.log c.shellRatio|)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hN0 : (0 : ℝ) < (s n).N := by linarith
    have h1 : 1 / ((s n).N : ℝ) ≤ 2 * e n := by
      have : 1 / ((s n).N : ℝ) ≤ 2 * (1 / ((s n).N + 1 : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hN0 (by positivity)]; linarith
      have := hsum n
      simp only [hedef]; linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc |Real.log c.shellRatio| * (m n : ℝ) / (s n).N
        = |Real.log c.shellRatio| * (m n : ℝ) * (1 / (s n).N) := by ring
      _ ≤ |Real.log c.shellRatio| * (m n : ℝ) * (2 * e n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · refine squeeze_zero_norm (fun n => ?_) hme
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := Finset.single_le_sum (f := fun i => |error i n|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := (hinv n).le
    simp only [hedef]; linarith

/-- E11.2, p.197. -/
theorem E11_2_of : CriticalFK.S20.E11_2 := by
  refine ⟨fun m phase omission lo hi i k hm hφ hi' hk hne => ?_, phase_average,
    residue_count, slow_stride⟩
  exact (P412.E11_2_of m omission phase hm hφ lo hi (hi'.1.trans hi'.2.1)).1 i k hi' hk hne

end CriticalFK.P398
