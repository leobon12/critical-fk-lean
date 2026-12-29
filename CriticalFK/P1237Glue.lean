import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! P1237: two approximations by recorded choices, one after the other. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1237

variable {Ω : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem sq_split {ι : Type} (t : Finset ι) (x : ℝ) (y : ι → ℝ) :
    (x + ∑ i ∈ t, y i) ^ 2 ≤ 2 * x ^ 2 + 2 * t.card * ∑ i ∈ t, y i ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := t) (f := y)
  nlinarith [sq_nonneg (x - ∑ i ∈ t, y i)]

/-- The variables `Z i` are read as `Z' i` up to a recorded shift, and approximated again. -/
theorem two_step (hJ : J ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[J] E) {ι : Type} [Fintype ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] {X S Y₁ : Ω → ℝ} {Z Z' Y₂ : ι → Ω → ℝ}
    {C : ι → Set Ω} {D : ∀ i, κ i → Set Ω} {Q Q' : ∀ i, κ i → Ω → ℝ} {a : ι → ℝ}
    {b : ∀ i, κ i → ℝ} (hX : MemLp X 2 P) (hS : Measurable[J] S)
    (hY₁ : Measurable[J] Y₁) (hY₁2 : MemLp Y₁ 2 P)
    (hY₂ : ∀ i, Measurable[J] (Y₂ i)) (hY₂2 : ∀ i, MemLp (Y₂ i) 2 P)
    (hC : ∀ i, MeasurableSet[J] (C i)) (hD : ∀ i j, MeasurableSet[J] (D i j))
    (hZ : ∀ i, MemLp (Z i) 2 P) (hZ' : ∀ i, MemLp (Z' i) 2 P)
    (hQ : ∀ i j, MemLp (Q i j) 2 P) (hQ' : ∀ i j, MemLp (Q' i j) 2 P)
    (h1 : ∀ i, ∀ᵐ ω ∂P, ω ∈ E → ω ∈ C i → Z' i ω = Z i ω + S ω * a i)
    (h2 : ∀ i j, ∀ᵐ ω ∂P, ω ∈ E → ω ∈ C i → ω ∈ D i j → Q' i j ω = Q i j ω + S ω * b i j)
    {ε : ℝ}
    (e1 : ∫ ω in E, (X ω - ((∑ i, (C i).indicator (Z i) ω) + Y₁ ω)) ^ 2 ∂P ≤ ε / 4)
    (e2 : ∀ i, 4 * (Fintype.card ι : ℝ) ^ 2 *
      ∫ ω in E, (Z' i ω - ((∑ j, (D i j).indicator (Q' i j) ω) + Y₂ i ω)) ^ 2 ∂P ≤ ε) :
    ∃ Y : Ω → ℝ, Measurable[J] Y ∧ MemLp Y 2 P ∧
      ∫ ω in E, (X ω - ((∑ p : (i : ι) × κ i,
        (E ∩ C p.1 ∩ D p.1 p.2).indicator (Q p.1 p.2) ω) + Y ω)) ^ 2 ∂P ≤ ε := by
  have hEC : ∀ i, MeasurableSet[J] (E ∩ C i) := fun i => hE.inter (hC i)
  have hED : ∀ i j, MeasurableSet[J] (E ∩ C i ∩ D i j) := fun i j => (hEC i).inter (hD i j)
  have m1 : ∀ i, MemLp ((E ∩ C i).indicator fun ω => S ω * a i) 2 P := fun i => by
    refine (((hZ' i).sub (hZ i)).indicator (hJ _ (hEC i))).ae_eq ?_
    filter_upwards [h1 i] with ω h
    by_cases k : ω ∈ E ∩ C i
    · rw [indicator_of_mem k, indicator_of_mem k, Pi.sub_apply, h k.1 k.2]; ring
    · rw [indicator_of_notMem k, indicator_of_notMem k]
  have m2 : ∀ i j, MemLp ((E ∩ C i ∩ D i j).indicator fun ω => S ω * b i j) 2 P := fun i j => by
    refine (((hQ' i j).sub (hQ i j)).indicator (hJ _ (hED i j))).ae_eq ?_
    filter_upwards [h2 i j] with ω h
    by_cases k : ω ∈ E ∩ C i ∩ D i j
    · rw [indicator_of_mem k, indicator_of_mem k, Pi.sub_apply, h k.1.1 k.1.2 k.2]; ring
    · rw [indicator_of_notMem k, indicator_of_notMem k]
  set Y : Ω → ℝ := fun ω => Y₁ ω + ∑ i, ((E ∩ C i).indicator (Y₂ i) ω -
    (E ∩ C i).indicator (fun ω => S ω * a i) ω +
    ∑ j, (E ∩ C i ∩ D i j).indicator (fun ω => S ω * b i j) ω) with hY
  set A : Ω → ℝ := fun ω => X ω - ((∑ i, (C i).indicator (Z i) ω) + Y₁ ω) with hA
  set B : ι → Ω → ℝ := fun i ω =>
    Z' i ω - ((∑ j, (D i j).indicator (Q' i j) ω) + Y₂ i ω) with hB
  have hA2 : MemLp A 2 P := hX.sub ((memLp_finsetSum _ fun i _ =>
    (hZ i).indicator (hJ _ (hC i))).add hY₁2)
  have hB2 : ∀ i, MemLp (B i) 2 P := fun i => (hZ' i).sub ((memLp_finsetSum _ fun j _ =>
    (hQ' i j).indicator (hJ _ (hD i j))).add (hY₂2 i))
  refine ⟨Y, ?_, ?_, ?_⟩
  · refine hY₁.add (Finset.measurable_fun_sum _ fun i _ => ?_)
    refine (((hY₂ i).indicator (hEC i)).sub ((hS.mul_const _).indicator (hEC i))).add
      (Finset.measurable_fun_sum _ fun j _ => (hS.mul_const _).indicator (hED i j))
  · exact hY₁2.add (memLp_finsetSum _ fun i _ => (((hY₂2 i).indicator (hJ _ (hEC i))).sub
      (m1 i)).add (memLp_finsetSum _ fun j _ => m2 i j))
  have hEm := hJ _ hE
  have key : ∀ᵐ ω ∂P, ω ∈ E → X ω - ((∑ p : (i : ι) × κ i,
      (E ∩ C p.1 ∩ D p.1 p.2).indicator (Q p.1 p.2) ω) + Y ω) =
      A ω + ∑ i, (C i).indicator (B i) ω := by
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun i => ae_all_iff.2 (h2 i)] with ω h1 h2 hω
    rw [Fintype.sum_sigma]
    simp only [hA, hY]
    have e : ∀ i, (C i).indicator (B i) ω = (C i).indicator (Z i) ω -
        (∑ j, (E ∩ C i ∩ D i j).indicator (Q i j) ω) - ((E ∩ C i).indicator (Y₂ i) ω -
        (E ∩ C i).indicator (fun ω => S ω * a i) ω +
        ∑ j, (E ∩ C i ∩ D i j).indicator (fun ω => S ω * b i j) ω) := fun i => by
      by_cases k : ω ∈ C i
      · have e3 : ∀ j, (D i j).indicator (Q' i j) ω = (E ∩ C i ∩ D i j).indicator (Q i j) ω +
            (E ∩ C i ∩ D i j).indicator (fun ω => S ω * b i j) ω := fun j => by
          by_cases l : ω ∈ D i j
          · have l' : ω ∈ E ∩ C i ∩ D i j := ⟨⟨hω, k⟩, l⟩
            rw [indicator_of_mem l, indicator_of_mem l', indicator_of_mem l', h2 i j hω k l]
          · have l' : ω ∉ E ∩ C i ∩ D i j := fun h => l h.2
            rw [indicator_of_notMem l, indicator_of_notMem l', indicator_of_notMem l', add_zero]
        have k' : ω ∈ E ∩ C i := ⟨hω, k⟩
        rw [indicator_of_mem k, indicator_of_mem k, indicator_of_mem k', indicator_of_mem k']
        simp only [hB, e3, Finset.sum_add_distrib, h1 i hω k]
        ring
      · have k' : ω ∉ E ∩ C i := fun h => k h.2
        have k3 : ∀ j, ω ∉ E ∩ C i ∩ D i j := fun j h => k h.1.2
        simp only [indicator_of_notMem k, indicator_of_notMem k', indicator_of_notMem (k3 _),
          Finset.sum_const_zero]
        ring
    simp only [e, Finset.sum_sub_distrib]
    ring
  rw [setIntegral_congr_ae hEm (key.mono fun ω h k => congrArg (· ^ 2) (h k))]
  have iA : Integrable (fun ω => A ω ^ 2) (P.restrict E) := hA2.integrable_sq.restrict
  have iB : ∀ i, Integrable (fun ω => B i ω ^ 2) (P.restrict E) := fun i =>
    (hB2 i).integrable_sq.restrict
  have hsB : MemLp (fun ω => A ω + ∑ i, (C i).indicator (B i) ω) 2 P :=
    hA2.add (memLp_finsetSum _ fun i _ => (hB2 i).indicator (hJ _ (hC i)))
  have iS : Integrable (fun ω => ∑ i, B i ω ^ 2) (P.restrict E) :=
    integrable_finsetSum _ fun i _ => iB i
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  calc _ ≤ ∫ ω in E, (2 * A ω ^ 2 + 2 * n * ∑ i, B i ω ^ 2) ∂P := by
        refine integral_mono hsB.integrable_sq.restrict
          ((iA.const_mul 2).add (iS.const_mul _)) fun ω => ?_
        refine (sq_split Finset.univ (A ω) fun i => (C i).indicator (B i) ω).trans ?_
        rw [Finset.card_univ]
        have h3 : ∑ i, (C i).indicator (B i) ω ^ 2 ≤ ∑ i, B i ω ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            by_cases k : ω ∈ C i
            · rw [indicator_of_mem k]
            · rw [indicator_of_notMem k, zero_pow two_ne_zero]; exact sq_nonneg _
        have h4 : 0 ≤ 2 * n := by positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 h4)
    _ = 2 * (∫ ω in E, A ω ^ 2 ∂P) + 2 * n * ∑ i, ∫ ω in E, B i ω ^ 2 ∂P := by
        rw [integral_add (iA.const_mul 2) (iS.const_mul _), integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun i _ => iB i]
    _ ≤ ε := by
        have h0 : 0 ≤ ∫ ω in E, A ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
        have hs : n * (4 * n * ∑ i, ∫ ω in E, B i ω ^ 2 ∂P) ≤ n * ε := by
          have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e2 i
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
          linarith [h3]
        have hs' : 4 * n * ∑ i, ∫ ω in E, B i ω ^ 2 ∂P ≤ ε := by
          rcases hn0.eq_or_lt with h | h
          · rw [← h]; linarith
          · exact le_of_mul_le_mul_left hs h
        linarith

end CriticalFK.P1237
