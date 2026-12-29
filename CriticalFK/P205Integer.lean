import CriticalFK.P205Shift
import CriticalFK.P205Pair

/-! P205: the integer in a real lift is measurable when its characters are. -/
noncomputable section
open MeasureTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
namespace CriticalFK.P205

theorem period_eq : commonPeriod = 2 * Real.pi := by unfold commonPeriod heightGap; ring

theorem cis_eq_iff {a b : ℝ} : cis a = cis b ↔ ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ((a : ℂ) - b - n * (2 * Real.pi)) * Complex.I = 0 := by linear_combination h
    have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
    have h3 : ((a - b - n * (2 * Real.pi) : ℝ) : ℂ) = 0 := by push_cast; exact h2
    have h4 := Complex.ofReal_eq_zero.1 h3
    linarith
  · rw [h]; push_cast; ring

/-- An integer is determined by its characters at the fractions of the period. -/
theorem int_eq {a b : ℤ} (h : ∀ N : ℕ, cis (1 / ((N : ℝ) + 1) * (a * commonPeriod)) =
    cis (1 / ((N : ℝ) + 1) * (b * commonPeriod))) : a = b := by
  obtain ⟨n, hn⟩ := cis_eq_iff.1 (h (a - b).natAbs)
  set N := (a - b).natAbs with hN
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [period_eq] at hn
  have h1 : (a : ℝ) - b = n * ((N : ℝ) + 1) := by
    field_simp at hn
    linarith
  have h2 : a - b = n * ((N : ℤ) + 1) := by exact_mod_cast h1
  have h3 : ((a - b).natAbs) < ((N : ℤ) + 1).natAbs := by omega
  have h4 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ) + 1) ⟨n, by rw [h2]; ring⟩ (by
    rw [Int.abs_eq_natAbs]; omega)
  omega

theorem aem_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → ℤ}
    (h : ∀ t : ℝ, AEMeasurable (fun x => cis (t * (K x * commonPeriod))) μ) : AEMeasurable K μ := by
  have h1 : ∀ m : ℤ, NullMeasurableSet (K ⁻¹' {m}) μ := by
    intro m
    have e : K ⁻¹' {m} = ⋂ N : ℕ, (fun x => cis (1 / ((N : ℝ) + 1) * (K x * commonPeriod))) ⁻¹'
        {cis (1 / ((N : ℝ) + 1) * (m * commonPeriod))} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      exact ⟨fun h N => by rw [h], int_eq⟩
    rw [e]
    exact NullMeasurableSet.iInter fun N => (h _).nullMeasurable (measurableSet_singleton _)
  refine NullMeasurable.aemeasurable fun A _ => ?_
  have e : K ⁻¹' A = ⋃ m ∈ A, K ⁻¹' {m} := by ext x; simp
  rw [e]
  exact NullMeasurableSet.biUnion (to_countable A) fun m _ => h1 m

/-- A real lift is the canonical one plus a whole number of periods. -/
theorem lift_eq {J : AuxiliaryField} {h : PlaneField} (hh : IsRealLift J h) :
    ∃ k : ℤ, h = shift J.rep (k * commonPeriod) := by
  have h1 : reduceField commonPeriod J.rep = reduceField commonPeriod h := by
    rw [N21_2.reduce_rep commonPeriod_pos]; exact hh.symm
  obtain ⟨k, hk⟩ := N21_2.reduce_eq_iff.1 h1
  exact ⟨k, hk⟩

end CriticalFK.P205
