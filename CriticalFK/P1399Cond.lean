import CriticalFK.P1399Law

/-! P1399: one cell given its raw move, and the reduction of the actual segment to
independent cells with prescribed raw moves. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08 S19

def fib (a : RawMove) : Set Cell := {x | rawOf x = a}

theorem cell_fst (ψ : Step → ℝ≥0∞) : ∫⁻ x : Cell, ψ x.1 ∂cellLaw = ∑' a, rawAtom a * ψ a := by
  rw [cellLaw, S20.markedContentLaw, lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  have := P397.disk_probability a.child
  rw [lintegral_smul_measure, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  simp [S20.markedMass]

theorem fib_mass (a : RawMove) : cellLaw (fib a) = P509.mv a := by
  rw [← P509.marks_sum, ← lintegral_indicator_one (.of_discrete)]
  have := cell_fst fun s => if forgetStep s = a then 1 else 0
  calc _ = ∫⁻ x : Cell, (if forgetStep x.1 = a then 1 else 0) ∂cellLaw :=
        lintegral_congr fun x => by simp [indicator_apply, fib, rawOf]
    _ = _ := by rw [this]; exact tsum_congr fun s => by split_ifs <;> simp

theorem mv_ne_top (a : RawMove) : P509.mv a ≠ ∞ := ENNReal.ofReal_ne_top

/-- One marked cell with prescribed raw move. -/
def condCell (a : RawMove) : Measure Cell := (P509.mv a)⁻¹ • cellLaw.restrict (fib a)

theorem cond_prob {a : RawMove} (h : P509.mv a ≠ 0) : IsProbabilityMeasure (condCell a) := by
  constructor
  rw [condCell, Measure.smul_apply, Measure.restrict_apply_univ, fib_mass, smul_eq_mul,
    ENNReal.inv_mul_cancel h (mv_ne_top a)]

theorem cond_atom {a : RawMove} (h : P509.mv a ≠ 0) (x : Cell) :
    P509.mv a * condCell a {x} = if rawOf x = a then cellLaw {x} else 0 := by
  rw [condCell, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h (mv_ne_top a), one_mul, Measure.restrict_apply (.of_discrete)]
  split_ifs with hx
  · congr 1; ext y; simp only [mem_inter_iff, mem_singleton_iff, fib, mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx⟩⟩
  · convert measure_empty (μ := cellLaw)
    ext y; simp only [mem_inter_iff, mem_singleton_iff, fib, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩; exact hx h

/-- The integral against independent conditioned cells, atom by atom. -/
theorem pi_cond {n : ℕ} (v : Fin n → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0)
    (Φ : (Fin n → Cell) → ℝ≥0∞) :
    (∏ j, P509.mv (v j)) * ∫⁻ x, Φ x ∂(Measure.pi fun j => condCell (v j)) =
      ∑' x : Fin n → Cell, (if ∀ j, rawOf (x j) = v j then ∏ j, cellLaw {x j} else 0) * Φ x := by
  have := fun j => cond_prob (hv j)
  rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Measure.pi_singleton, mul_comm (Φ x), ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  simp only [cond_atom (hv _)]
  split_ifs with h
  · exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (h j)]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem cond_sum (v : List RawMove) (Φ : List Cell → ℝ≥0∞) (M : ℝ≥0∞)
    (h : (∀ j : Fin v.length, P509.mv v[j] ≠ 0) →
      ∫⁻ x, Φ (List.ofFn x) ∂(Measure.pi fun j : Fin v.length => condCell v[j]) ≤ M) :
    (∑' l, if raws l = v then (l.map fun x => cellLaw {x}).prod * Φ l else 0) ≤
      M * (v.map P509.mv).prod := by
  have e : (∑' l, if raws l = v then (l.map fun x => cellLaw {x}).prod * Φ l else 0) =
      ∑' x : Fin v.length → Cell,
        (if ∀ j, rawOf (x j) = v[j] then ∏ j, cellLaw {x j} else 0) * Φ (List.ofFn x) := by
    rw [← (List.ofFn_injective (α := Cell) (n := v.length)).tsum_eq]
    · refine tsum_congr fun x => ?_
      have : raws (List.ofFn x) = v ↔ ∀ j, rawOf (x j) = v[j] := by
        rw [raws, List.map_ofFn]
        exact (Iff.of_eq (congrArg (fun l => List.ofFn (rawOf ∘ x) = l)
          (List.ofFn_getElem (xs := v)).symm)).trans (List.ofFn_injective.eq_iff.trans funext_iff)
      simp only [this, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      split_ifs <;> simp
    · intro l hl
      rw [Function.mem_support] at hl
      have hr : raws l = v := by by_contra hr; exact hl (ite_eq_right hr)
      have hlen : v.length = l.length := by rw [← hr, raws, List.length_map]
      exact ⟨fun j => l[j.val]'(by omega), by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2; simp⟩
  have hp : (v.map P509.mv).prod = ∏ j : Fin v.length, P509.mv v[j] := by
    refine (congrArg (fun l => (l.map P509.mv).prod) (List.ofFn_getElem (xs := v)).symm).trans ?_
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  rw [e, hp]
  by_cases hv : ∀ j : Fin v.length, P509.mv v[j] ≠ 0
  · rw [← pi_cond (fun j : Fin v.length => v[j]) hv fun x => Φ (List.ofFn x), mul_comm]
    exact mul_le_mul_left (h hv) _
  · push Not at hv
    obtain ⟨j, hj⟩ := hv
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun x => ?_) zero_le
    split_ifs with hx
    · have : cellLaw {x j} = 0 := by
        refine le_antisymm ((measure_mono ?_).trans ((fib_mass v[j]).trans hj).le) zero_le
        exact singleton_subset_iff.2 (hx j)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) this, zero_mul]
    · rw [zero_mul]

/-- The bound for the actual segment which has to be shown for each raw word. -/
theorem actual_le : ∃ (C : ℝ≥0∞) (p₀ : ℕ), C < ∞ ∧ ∀ p ≥ p₀, ∀ (Φ : List Cell → ℝ≥0∞) (M : ℝ≥0∞),
    (∀ v : List RawMove, (∀ j : Fin v.length, P509.mv v[j] ≠ 0) →
      ∫⁻ x, Φ (List.ofFn x) ∂(Measure.pi fun j : Fin v.length => condCell v[j]) ≤ M) →
    ∫⁻ z, Φ (balancedTrace z.code).steps ∂finiteBalancedLaw p ≤ C * M := by
  obtain ⟨C, p₀, hC, h⟩ := steps_le
  refine ⟨C, p₀, hC, fun p hp Φ M hM => (h p hp Φ).trans (mul_le_mul_right ?_ C)⟩
  exact raws_le p Φ M fun v => cond_sum v Φ M (hM v)

end CriticalFK.P1399
