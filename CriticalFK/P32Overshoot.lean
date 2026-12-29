import CriticalFK.P32Definitions
import CriticalFK.F04LevyTransfer

/-! # The closed half-stable range: measurable interval bounds at every scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32
namespace RangeBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℝ≥0 → Ω → ℝ}

/-- Only countably many evaluations are needed to read a compact-interval hit. -/
lemma nullMeasurable_hit (hT : MoT.Lev.IsLevy T P) (a b : ℝ) :
    NullMeasurableSet {ω | (closure (range fun t => T t ω) ∩ Icc a b).Nonempty} P := by
  let A : Set Ω := ⋂ n : ℕ, ⋃ p : ℕ × ℕ,
    {ω | T (MoT.Pf.S02_B3b.dd p) ω ∈ Ioo (a - 1 / (n + 1)) (b + 1 / (n + 1))}
  have hA : NullMeasurableSet A P := by
    apply NullMeasurableSet.iInter
    intro n
    apply NullMeasurableSet.iUnion
    intro p
    exact (hT.meas _).nullMeasurable measurableSet_Ioo
  apply hA.congr
  filter_upwards [hT.cadlag] with ω hω
  apply propext
  have he : ω ∈ A ↔ (fun t => T t ω) ∈ MoT.Pf.S22_C2.meets a b := by
    simp [A, MoT.Pf.S22_C2.meets]
  rw [he]
  exact MoT.Pf.S22_C2.mem_meets_iff
    (fun t => continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous t)) a b

lemma scaled_stable {β c x : ℝ} (hx : 0 < x)
    (hT : MoT.Lev.IsStableSub β c T P) :
    MoT.Lev.IsStableSub β (c * (x⁻¹) ^ β) (fun t ω => T t ω / x) P := by
  have hL := F04.Transfer.levy_scale hT.toIsLevy x⁻¹
  refine { toIsLevy := ?_, mono := ?_, laplace := ?_ }
  · simpa only [div_eq_mul_inv, mul_comm] using hL
  · filter_upwards [hT.mono] with ω hω s t hst
    exact div_le_div_of_nonneg_right (hω hst) hx.le
  · intro t q hq
    have he : (fun ω => Real.exp (-q * (T t ω / x))) =
        fun ω => Real.exp (-(q * x⁻¹) * T t ω) := by
      funext ω
      congr 1
      ring
    rw [he, hT.laplace t (q * x⁻¹) (mul_nonneg hq (inv_nonneg.mpr hx.le)),
      Real.mul_rpow hq (inv_nonneg.mpr hx.le)]
    congr 1
    ring

lemma hit_scaled (f : ℝ≥0 → ℝ) {x ε : ℝ} (hx : 0 < x) :
    (closure (range f) ∩ Icc x (x + ε)).Nonempty ↔
      (closure (range fun t => f t / x) ∩ Icc 1 (1 + ε / x)).Nonempty := by
  have he := MoT.Pf.S22_C2.range_scaled f (k := 1) (by norm_num) hx
  simp only [one_mul] at he
  rw [he]
  constructor
  · rintro ⟨z, hz, hl, hu⟩
    refine ⟨z * x⁻¹, ⟨z, hz, rfl⟩, ?_, ?_⟩
    · rw [← div_eq_mul_inv, le_div_iff₀ hx, one_mul]
      exact hl
    · rw [← div_eq_mul_inv, div_le_iff₀ hx]
      simpa only [add_mul, one_mul, div_mul_cancel₀ ε hx.ne'] using hu
  · rintro ⟨_, ⟨z, hz, rfl⟩, hl, hu⟩
    refine ⟨z, hz, ?_, ?_⟩
    · have h : (1 : ℝ) ≤ z / x := by simpa only [div_eq_mul_inv] using hl
      simpa only [one_mul] using (le_div_iff₀ hx).mp h
    · have h : z / x ≤ 1 + ε / x := by simpa only [div_eq_mul_inv] using hu
      have hh := (div_le_iff₀ hx).mp h
      rwa [add_mul, one_mul, div_mul_cancel₀ ε hx.ne'] at hh

end RangeBounds

/-- The constant is independent of the clock speed and the base level. -/
theorem half_overshoot :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ)
      (T : ℝ≥0 → Ω → ℝ), 0 < c → MoT.Lev.IsStableSub (1 / 2) c T P →
      ∀ x ε : ℝ, 0 < x → 0 < ε → ε < x / 2 →
        NullMeasurableSet {ω | (closure (range fun t => T t ω) ∩ Icc x (x + ε)).Nonempty} P ∧
        P.real {ω | (closure (range fun t => T t ω) ∩ Icc x (x + ε)).Nonempty} ≤
          K * Real.sqrt (ε / x) := by
  obtain ⟨k, K, hk, hkK, h⟩ := MoT.Pf.S22_C2.overshoot (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  refine ⟨K, hk.trans hkK, ?_⟩
  intro Ω _ P _ c T hc hT x ε hx hε hεx
  refine ⟨RangeBounds.nullMeasurable_hit hT.toIsLevy _ _, ?_⟩
  have hscale := RangeBounds.scaled_stable hx hT
  have hcs : 0 < c * (x⁻¹) ^ (1 / 2 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (inv_pos.mpr hx) _)
  have hb := (h P _ _ hcs hscale (ε / x) (div_pos hε hx) ?_).2
  · have he : {ω | (closure (range fun t => T t ω) ∩ Icc x (x + ε)).Nonempty} =
        {ω | (closure (range fun t => T t ω / x) ∩ Icc 1 (1 + ε / x)).Nonempty} := by
      ext ω
      exact RangeBounds.hit_scaled _ hx
    rw [he]
    convert hb using 1
    rw [Real.sqrt_eq_rpow]
    norm_num
  · apply (div_lt_iff₀ hx).mpr
    linarith

#print axioms half_overshoot
end CriticalFK.P32
