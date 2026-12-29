import CriticalFK.P1050Cells

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1050
open S49 ST3 P719 P890

def oddSquare (j : Side × List ℕ) (x : S44.Duo) : ℝ≥0∞ :=
  if Even j.2.length then 0 else
    (S44.cell j.1 x j.2).elim 0 (fun v => wholeLen v.duo ^ 2)

theorem one_cell {R : Reader} {P : PField → Loop → Prop}
    (law : RoundLaw R) (prop : Propagates R P) (ext : FailureLaws R P)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ih : ∀ m < n, Vanishes P m a b) (C : ℝ≥0∞) (hB : Bound P n a b C)
    (s : Side) (σ : List ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in At s σ, f (total p.1.1) *
      (failure P n a b).indicator (fun _ => 1) (view R p) ∂markedLaw) ≤
    ∫⁻ x, C * (f (total x.1) * oddSquare (s, σ) x) ∂S44.duoLaw := by
  by_cases hσ : σ = []
  · subst σ
    simp [at_nil]
  have hAt := ae_restrict_mem₀ (law.mcell s σ hσ).1
  have hdesc := ae_restrict_of_ae (s := At s σ) (failure_descends prop n a b)
  by_cases he : Even σ.length
  · simp only [oddSquare, he, ite_true, mul_zero, lintegral_zero]
    cases n with
    | zero =>
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hAt, hdesc] with p hp hd
      have hn : view R p ∉ failure P 0 a b := by
        intro hb
        obtain ⟨m, hm, _⟩ := (hd s σ hp hb).2 he
        omega
      simp [Set.indicator_of_notMem hn]
    | succ m =>
      have hb : Bound P m a b 0 := by
        filter_upwards [ih m (Nat.lt_succ_self m)] with l hl
        simp only [hl, zero_mul, le_refl]
      have hcell := cell_failure_bound law ext m ha hab 0 hb s σ hσ f hf
      simp only [zero_mul, lintegral_zero] at hcell
      refine le_trans ?_ hcell
      apply lintegral_mono_ae
      filter_upwards [hAt, hdesc] with p hp hd
      apply mul_le_mul' le_rfl
      by_cases hroot : view R p ∈ failure P (m + 1) a b
      · obtain ⟨k, hk, hchild⟩ := (hd s σ hp hroot).2 he
        have hkm : k = m := by omega
        subst k
        simp [Set.indicator_of_mem hroot, Set.indicator_of_mem hchild]
      · simp [Set.indicator_of_notMem hroot]
  · simp only [oddSquare, he, ite_false]
    refine le_trans ?_ (cell_failure_bound law ext n ha hab C hB s σ hσ f hf)
    apply lintegral_mono_ae
    filter_upwards [hAt, hdesc] with p hp hd
    apply mul_le_mul' le_rfl
    by_cases hroot : view R p ∈ failure P n a b
    · have hchild := (hd s σ hp hroot).1
      simp [Set.indicator_of_mem hroot, Set.indicator_of_mem hchild]
    · simp [Set.indicator_of_notMem hroot]

theorem cellEstimate_of : CellEstimate := by
  intro reach R P law prop ext n a b ha hab ih C hC hB f hf
  calc _ ≤ ∑' j : Side × List ℕ, ∫⁻ p in At j.1 j.2,
        f (total p.1.1) * (failure P n a b).indicator (fun _ => 1) (view R p)
          ∂markedLaw := root_split reach _
    _ ≤ ∑' j : Side × List ℕ, ∫⁻ x,
        C * (f (total x.1) * oddSquare j x) ∂S44.duoLaw :=
      ENNReal.tsum_le_tsum fun j => one_cell law prop ext n ha hab ih C hB j.1 j.2 f hf
    _ ≤ ∫⁻ x, ∑' j : Side × List ℕ,
        C * (f (total x.1) * oddSquare j x) ∂S44.duoLaw :=
      P890.tsum_lintegral_le _ _
    _ = C * ∫⁻ x, f (total x.1) * zeroSquares x ∂S44.duoLaw := by
      simp only [ENNReal.tsum_mul_left]
      exact lintegral_const_mul' C _ hC

end CriticalFK.P1050
#print axioms CriticalFK.P1050.cellEstimate_of
