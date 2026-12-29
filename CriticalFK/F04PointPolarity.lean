import CriticalFK.F04EntranceLaw
import CriticalFK.F04CauchyPotential

/-! # Points are polar for the symmetric Cauchy process.

The estimate excludes a point from the closure of the path on each compact
time interval. In particular it excludes both values and left limits.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Polarity
open MoT.Lev Potential

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma closure_contact_before_entrance {a r : ℝ} (hr : 0 < r) (M : ℝ≥0) :
    {ω | a ∈ closure ((fun t => X t ω) '' Icc 0 M)} ⊆
      {ω | hittingBtwn X (Ioo (a - r) (a + r)) 0 (M + 1) ω < M + 1} := by
  intro ω hω
  obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hω r hr
  have hyt : X t ω ∈ Ioo (a - r) (a + r) := by
    rw [Real.dist_eq] at hy
    have hh := abs_lt.mp hy
    constructor <;> linarith [hh.1, hh.2]
  exact (hittingBtwn_le_of_mem ht.1 (ht.2.trans (by simp)) hyt).trans_lt
    (ht.2.trans_lt (lt_add_one M))

lemma cauchy_occupation_inequality (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (cauchyTimeScale t)) P)
    (a r L : ℝ) (M : ℝ≥0) :
    P {ω | hittingBtwn X (Ioo (a - r) (a + r)) 0 M ω < M} * potential 0 r L ≤
      potential a (2 * r) ((M : ℝ) + L) := by
  have he : ∀ a r L, (∫⁻ t in Icc 0 L,
      P {ω | X t.toNNReal ω ∈ Ioo (a - r) (a + r)}) = potential a r L := by
    intro a r L
    apply lintegral_congr
    intro t
    exact (hLaw t.toNNReal).measure_eq measurableSet_Ioo
  have h := EntranceLaw.occupation_inequality hX hJ hc a r L M
  dsimp only at h
  have he0 := he 0 r L
  simp only [zero_sub, zero_add] at he0
  rwa [he0, he a (2 * r) ((M : ℝ) + L)] at h

lemma contact_estimate (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (cauchyTimeScale t)) P)
    {a δ r : ℝ} (ha : a ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 < r) (hrδ : r ≤ δ) (hra : r ≤ |a| / 4) (M : ℝ≥0) :
    P {ω | a ∈ closure ((fun t => X t ω) '' Icc 0 M)} *
      ENNReal.ofReal (r / (1 + (Real.pi / 2) ^ 2) * Real.log (1 / δ)) ≤
        ENNReal.ofReal (8 * r * ((M : ℝ) + 2) ^ 2 / a ^ 2) := by
  calc
    _ ≤ P {ω | hittingBtwn X (Ioo (a - r) (a + r)) 0 (M + 1) ω < M + 1} *
        potential 0 r 1 := mul_le_mul'
      (measure_mono (closure_contact_before_entrance hr M))
      (Potential.centered_lower hδ hδ1 hr hrδ)
    _ ≤ potential a (2 * r) (((M + 1 : ℝ≥0) : ℝ) + 1) :=
      cauchy_occupation_inequality hX hJ hc hLaw a r 1 (M + 1)
    _ ≤ _ := by
      have h := Potential.away_upper ha (show 0 ≤ 2 * r by positivity)
        (show 2 * r ≤ |a| / 2 by linarith)
        (show 0 ≤ (((M + 1 : ℝ≥0) : ℝ) + 1) by positivity)
      convert h using 1 <;> push_cast <;> ring

/-- A nonzero point is absent even from the closed range on a compact time interval. -/
theorem compact_range_avoids (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (cauchyTimeScale t)) P)
    {a : ℝ} (ha : a ≠ 0) (M : ℝ≥0) :
    P {ω | a ∈ closure ((fun t => X t ω) '' Icc 0 M)} = 0 := by
  let A := {ω | a ∈ closure ((fun t => X t ω) '' Icc 0 M)}
  let p : ℝ := (P A).toReal
  let c : ℝ := 1 + (Real.pi / 2) ^ 2
  let K : ℝ := 8 * c * ((M : ℝ) + 2) ^ 2 / a ^ 2
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hmass : P A = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
  have hbound : ∀ n : ℕ, p * (n : ℝ) ≤ K := by
    intro n
    let δ := Real.exp (-(n : ℝ))
    let r := min δ (|a| / 4)
    have hδ : 0 < δ := Real.exp_pos _
    have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hr : 0 < r := lt_min hδ (div_pos (abs_pos.mpr ha) (by norm_num))
    have hlog : Real.log (1 / δ) = (n : ℝ) := by
      dsimp [δ]
      rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have h := contact_estimate hX hJ hc hLaw ha hδ hδ1 hr
      (min_le_left _ _) (min_le_right _ _) M
    change P A * ENNReal.ofReal (r / c * Real.log (1 / δ)) ≤
      ENNReal.ofReal (8 * r * ((M : ℝ) + 2) ^ 2 / a ^ 2) at h
    rw [hmass, hlog, ← ENNReal.ofReal_mul hp] at h
    have hreal : p * (r / c * (n : ℝ)) ≤ 8 * r * ((M : ℝ) + 2) ^ 2 / a ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    have hscaled : (r / c) * (p * (n : ℝ)) ≤ (r / c) * K := by
      calc
        _ = p * (r / c * (n : ℝ)) := by ring
        _ ≤ 8 * r * ((M : ℝ) + 2) ^ 2 / a ^ 2 := hreal
        _ = (r / c) * K := by
          dsimp [K]
          field_simp
          <;> ring
    exact (mul_le_mul_iff_right₀ (div_pos hr hc0)).mp hscaled
  have hp0 : p = 0 := by
    by_contra hne
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (K / p)
    have hn' := (div_lt_iff₀ hp').mp hn
    have hh := hbound n
    nlinarith
  change P A = 0
  rw [hmass, hp0, ENNReal.ofReal_zero]

#print axioms contact_estimate
#print axioms compact_range_avoids

end CriticalFK.F04.Polarity
