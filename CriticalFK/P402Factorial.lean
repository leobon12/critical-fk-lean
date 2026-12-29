import CriticalFK.S21StatementsErasure
import CriticalFK.F10FiniteMass

/-! P402: exact splitting of a finite product sum into fixed and free coordinates. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402
open CriticalFK.S21

variable {α : Type*} {n : ℕ}

def glue (I : Finset (Fin n)) (u : {i : Fin n // i ∈ I} → α) (v : {i : Fin n // i ∉ I} → α) :
    Fin n → α := fun i => if h : i ∈ I then u ⟨i, h⟩ else v ⟨i, h⟩

/-- Tonelli over the fixed and the free coordinates. -/
theorem tsum_split (I : Finset (Fin n)) (q : Fin n → α → ℝ≥0∞) (F : (Fin n → α) → ℝ≥0∞) :
    ∑' w : Fin n → α, (∏ i, q i (w i)) * F w =
      ∑' u : {i : Fin n // i ∈ I} → α, (∏ i, q i.1 (u i)) *
        ∑' v : {i : Fin n // i ∉ I} → α, (∏ i, q i.1 (v i)) * F (glue I u v) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ : Fin n => α)).symm.tsum_eq,
    ENNReal.tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hg : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ : Fin n => α)).symm (u, v) =
      glue I u v := rfl
  rw [hg, ← mul_assoc]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
  congr 1
  · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
    simp [glue, i.2]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [glue, i.2]

theorem ForcedFactorization_of : ForcedFactorization := by
  intro n I F
  unfold rawIntegral forcedIntegral
  rw [tsum_split I (fun _ a => (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2) F]
  refine tsum_congr fun u => ?_
  congr 1
  refine tsum_congr fun v => ?_
  congr 2
  funext i
  by_cases h : i ∈ I <;> simp [glue, h]

/-- One specification: the mass of the forced values times the residual integral. -/
theorem forced_term (I : Finset (Fin n)) (z : Fin n → α) (q : Fin n → α → ℝ≥0∞)
    (F : (Fin n → α) → ℝ≥0∞) (hF : ∀ w, ¬(∀ i ∈ I, w i = z i) → F w = 0) :
    ∑' w : Fin n → α, (∏ i, q i (w i)) * F w = (∏ i ∈ I, q i (z i)) *
      ∑' v : {i : Fin n // i ∉ I} → α, (∏ i, q i.1 (v i)) *
        F (fun i => if h : i ∈ I then z i else v ⟨i, h⟩) := by
  rw [tsum_split I, tsum_eq_single (fun i => z i.1)]
  · congr 1
    exact Finset.prod_coe_sort I (fun i => q i (z i))
  · intro u hu
    have h0 : ∀ v, F (glue I u v) = 0 := fun v => hF _ fun h => hu <| by
      funext i
      have := h i.1 i.2
      simpa [glue, i.2] using this
    simp [h0]

theorem FactorialUnionBound_of : FactorialUnionBound := by
  intro n q I z E
  have h1 : rawIntegral n (fun w => if ∃ a, (∀ i ∈ I a, w i = z a i) ∧ E a w then 1 else 0) ≤
      ∑ a, rawIntegral n (fun w => if (∀ i ∈ I a, w i = z a i) ∧ E a w then 1 else 0) := by
    unfold rawIntegral
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    by_cases h : ∃ a, (∀ i ∈ I a, w i = z a i) ∧ E a w
    · simp only [h, ite_true]
      obtain ⟨a, ha⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
      exact (ite_eq_left (c := (∀ i ∈ I a, w i = z a i) ∧ E a w) ha).ge
    · simp only [h, ite_false]
      exact zero_le
  refine h1.trans (Finset.sum_le_sum fun a _ => le_of_eq ?_)
  unfold rawIntegral forcedIntegral
  rw [forced_term (I a) (z a) (fun _ x => (1 / 2 : ℝ≥0∞) * F10.rawWeight x.2)]
  · congr 1
    refine tsum_congr fun v => ?_
    congr 1
    have : ∀ i ∈ I a, (if h : i ∈ I a then z a i else v ⟨i, h⟩) = z a i := fun i hi => by simp [hi]
    exact if_congr (and_iff_right this) rfl rfl
  · intro w hw
    exact ite_eq_right fun h => hw h.1

theorem U11_2_Factorial_of : U11_2_Factorial := ⟨ForcedFactorization_of, FactorialUnionBound_of⟩

/-- The residual integral as a full product sum: forced coordinates get a point mass. -/
theorem forcedIntegral_eq (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ)
    (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    forcedIntegral I z F = ∑' w : Fin n → Fin 2 × ℤ,
      (∏ i, if i ∈ I then (if w i = z i then 1 else 0)
        else (1 / 2 : ℝ≥0∞) * F10.rawWeight (w i).2) * F w := by
  rw [tsum_split I (fun i a => if i ∈ I then (if a = z i then 1 else 0)
        else (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2), tsum_eq_single (fun i => z i.1)]
  · simp only [Finset.coe_mem, ite_true, Finset.prod_const_one, one_mul]
    unfold forcedIntegral
    refine tsum_congr fun v => ?_
    congr 1
    exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.2).symm
  · intro u hu
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp [i.2, hi]

#print axioms U11_2_Factorial_of
end CriticalFK.P402
