import CriticalFK.P405Graph
import CriticalFK.P666ScaleCore

noncomputable section
open scoped BigOperators Classical
open Real
namespace CriticalFK.P666
open S21

lemma singleton_bound {n m : ℕ} (D : EqualityData n m) {s : Scales}
    (hD : D.Valid s.J) (hR : 2 ≤ s.R) (hT : 0 < s.T) {j : ℕ} (hj : j ≤ s.J) :
    D.u (s.r j) j ≤ D.bases.card := by
  have hr : 0 < s.r j := by rw [r_exp _ hR]; positivity
  have hh := (P405.D11_2_Graph_of n m s.J D hD (s.r j) j hr hj).2.1
  omega

lemma coverage_all_or_none {n m : ℕ} (D : EqualityData n m) {s : Scales}
    (hD : D.Valid s.J) (j : ℕ) (q : Bool) :
    (coveredSingletons D s j (fun _ => q)).card =
      if q = true then D.u (s.r j) j else 0 := by
  cases q with
  | false => simp [coveredSingletons]
  | true =>
    simp only [ite_true]
    change ((D.singletons (s.r j) j).filter _).card = _
    congr 1
    apply Finset.filter_eq_self.2
    intro v hv
    obtain ⟨e, he, hev⟩ := P405.component_has_base D hD (s.r j) j v (Finset.mem_filter.1 hv).1
    exact ⟨e, he, rfl, hev⟩

/-- The coarse bound counts a single full-leaf block, regardless of d. -/
lemma coarse_singleton_bound {n m : ℕ} (D : EqualityData n m) {s : Scales}
    (hD : D.Valid s.J) (hR : 2 ≤ s.R) (hT : 0 < s.T) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbase : ∀ e ∈ D.bases, ∀ f ∈ D.bases,
      |(D.leaves.time e : ℝ) - D.leaves.time f| ≤ C₀ * s.T * exp (-s.N))
    {j : ℕ} (hj : s.g * j ≤ s.N - log (C₀ + 1)) : D.u (s.r j) j ≤ 1 := by
  have hr : 0 < s.r j := by rw [r_exp _ hR]; positivity
  have hwidth : C₀ * s.T * exp (-s.N) ≤ 8 * s.r j := by
    have ht : C₀ * s.T * exp (-s.N) ≤ s.r j := by
      calc C₀ * s.T * exp (-s.N) ≤ (C₀ + 1) * s.T * exp (-s.N) := by
            gcongr; linarith
        _ = s.T * exp (log (C₀ + 1) - s.N) := by
            rw [sub_eq_add_neg, exp_add, exp_log (by linarith)]; ring
        _ ≤ s.r j := by
            rw [r_exp _ hR]
            apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hT.le
            nlinarith
    linarith
  apply Finset.card_le_one.2
  intro v hv w hw
  obtain ⟨e, he, hev⟩ := P405.component_has_base D hD (s.r j) j v (Finset.mem_filter.1 hv).1
  obtain ⟨f, hf, hfw⟩ := P405.component_has_base D hD (s.r j) j w (Finset.mem_filter.1 hw).1
  have hnode : D.leaves.node (s.r j) e = D.leaves.node (s.r j) f :=
    P405.node_eq_of_sameBlock D.leaves _ (.rel _ _ ((hbase e he f hf).trans hwidth))
  rw [← hev, ← hfw, hnode]

#print axioms coarse_singleton_bound
end CriticalFK.P666
