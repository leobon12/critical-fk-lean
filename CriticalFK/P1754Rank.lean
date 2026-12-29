import CriticalFK.P1402Main
import CriticalFK.P1431Fibre
import CriticalFK.P1298Scaled

/-! P1754: the ranks of a separable chart add up, and the numerator of a nuisance atom is the Gaussian of
its discrepancies times a function of the scales times its explicit weight. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298

variable (c : FiniteChartCode)

theorem rank_range (hc : c.Separable) :
    Module.finrank ℤ (LinearMap.range (compiledProgram c).compile.M) =
      ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b) := by
  let p := (compiledProgram c).compile
  let f : LinearMap.range p.M →ₗ[ℤ] ((b : Fin c.blocks) → p.lattice b) :=
    LinearMap.pi fun b => LinearMap.codRestrict (p.lattice b)
      ((LinearMap.proj b).comp (LinearMap.range p.M).subtype) (by
        rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩)
  have h1 : Function.Injective f := fun x y hxy =>
    Subtype.ext (funext fun b => congrArg Subtype.val (congrFun hxy b))
  have h2 : Function.Surjective f := by
    intro v
    have hv : (fun b => (v b).1) ∈ LinearMap.range p.M := by
      rw [hc.2.1]; exact fun b _ => (v b).2
    exact ⟨⟨_, hv⟩, funext fun b => Subtype.ext rfl⟩
  rw [← Module.finrank_pi_fintype]
  exact (LinearEquiv.ofBijective f ⟨h1, h2⟩).finrank_eq

theorem rank_eq (hc : c.Separable) : c.firsts = completionRank c +
    ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b) := by
  let p := (compiledProgram c).compile
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker p.M)
  rw [Module.finrank_fin_fun, p.M.quotKerEquivRange.finrank_eq, rank_range c hc] at h1
  change c.key.schema.first.length = Module.finrank ℤ (LinearMap.ker p.M) + _
  omega

/-- Gaussian weight of the first integers and of the nuisance durations, read from the scales. -/
def heat (s : ChartScales) : ℝ :=
  Real.exp (-(∑ i : Fin c.firsts, s.1 i.val ^ 2) / 2) *
    ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else
      Real.exp (-(s.2.1 i.val - 1) ^ 2 / 2)

theorem heat_pos (s) : 0 < heat c s :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => by split_ifs <;> [exact one_pos; exact Real.exp_pos _])

theorem heat_continuous : Continuous (heat c) := by
  have h1 : ∀ i : ℕ, Continuous fun s : ChartScales => s.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have h2 : ∀ i : ℕ, Continuous fun s : ChartScales => s.2.1 i := fun i =>
    (continuous_apply i).comp continuous_snd.fst
  unfold heat
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · exact continuous_const
  · have := h2 i.val; fun_prop

theorem scale_eq (hc : c.Separable) {P : ℝ} (hP : 1 < P) :
    completionScale c P = ENNReal.ofReal (P1300.nuisanceScale P1300.At.now c P) := by
  have hP0 : 0 < P := by linarith
  have hT := P1298.peelingTime_pos hP
  have hS := Real.sqrt_pos.2 hP0
  have hr := rank_eq c hc
  have e1 : (∑ b, (P1300.blockRank P1300.At.now c b : ℤ)) =
      ((∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b) : ℕ) : ℤ) := by
    push_cast; rfl
  have e2 : P1300.freeSweeps c = Fintype.card {i : Fin c.key.schema.sweeps // ¬ c.sweepRetained i.val} :=
    (Fintype.card_subtype _).symm
  have e3 : P1300.freeChunks c = Fintype.card {j : Fin c.key.schema.chunks // ¬ c.chunkRetained j} :=
    (Fintype.card_subtype _).symm
  unfold completionScale P1300.nuisanceScale
  rw [e1, ← e2, ← e3]
  congr 1
  set R := ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b)
  have e4 : 2 * (P1300.freeSweeps c : ℤ) + (R : ℤ) - c.firsts =
      ((2 * P1300.freeSweeps c : ℕ) : ℤ) + -(completionRank c : ℤ) := by
    push_cast; omega
  rw [e4, zpow_add₀ hP0.ne', zpow_natCast, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    zpow_natCast, div_pow, pow_mul]
  field_simp

theorem word_length (k : RawChartKey c) (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) :
    keyWord c k i.val = k.2.2.2 i := by
  have h : (List.finRange c.blocks).findSome? (fun b =>
      if h : (compiledLayout c b).sweeps.idxOf i.val < (compiledLayout c b).sweeps.length then
        some (List.ofFn fun q => ((k.1 b).1.1.1.2 ⟨_,h⟩ q).1) else none) = none := by
    refine List.findSome?_eq_none_iff.2 fun b _ => dite_eq_right fun h => hi ⟨b, ?_⟩
    exact List.idxOf_lt_length_iff.1 h
  unfold keyWord
  rw [h]
  exact dite_eq_left i.isLt

/-- **The numerator.** -/
theorem numerator {P : ℝ} (hP : 1 < P) (k : RawChartKey c) (h : nuisanceMass c P k.1 k.2 ≠ 0) :
    (nuisanceMass c P k.1 k.2).toReal = P1299.std (P1299.keyPair c P k).2 *
      heat c (keyScales c P k) * (P1300.nuisanceWords k.2).toReal := by
  have hP0 : 0 < P := by linarith
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h3 := right_ne_zero_of_mul h
  have hf : k.2.2.1 ∈ completionFiber c k.1 k.2.1 := by
    by_contra hn; exact h2 (by simp [S13.fiberMass, hn])
  have g1 : (∏ j, if c.chunkRetained j then (if k.2.1 j = 0 then 1 else 0) else
      ENNReal.ofReal (Real.exp (-(k.2.1 j : ℝ) ^ 2 / (2 * P)))).toReal =
      P1299.std (P1299.keyPair c P k).2 := by
    rw [ENNReal.toReal_prod, ← Fintype.prod_subtype_mul_prod_subtype (fun j => ¬ c.chunkRetained j)]
    have q1 : ∏ j : {j : Fin c.key.schema.chunks // ¬ ¬ c.chunkRetained j},
        ENNReal.toReal (if c.chunkRetained j.1 then (if k.2.1 j.1 = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(k.2.1 j.1 : ℝ) ^ 2 / (2 * P)))) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have q := Finset.prod_ne_zero_iff.1 h1 j.1 (Finset.mem_univ _)
      rw [ite_eq_left (not_not.1 j.2)] at q ⊢
      have q0 : k.2.1 j.1 = 0 := by by_contra hn; exact q (ite_eq_right hn)
      rw [ite_eq_left q0, ENNReal.toReal_one]
    rw [q1, mul_one, P1299.std, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have q2 : (P1299.keyPair c P k).2 j = (k.2.1 j.1 : ℝ) / Real.sqrt P := by
      simp only [P1299.keyPair, keyNuisance, j.1.2, ↓reduceDIte]
    rw [ite_eq_right j.2, ENNReal.toReal_ofReal (Real.exp_pos _).le, q2, div_pow, Real.sq_sqrt hP0.le]
    congr 1; field_simp
  have g2 : (S13.fiberMass (completionFiber c k.1 k.2.1) P 1 0 k.2.2.1).toReal =
      Real.exp (-(∑ i : Fin c.firsts, (keyScales c P k).1 i.val ^ 2) / 2) := by
    have q : ∀ i : Fin c.firsts, (keyScales c P k).1 i.val = (k.2.2.1 i : ℝ) / P := fun i => by
      simp only [keyScales, i.isLt, dite_true, Fin.eta]
    simp only [S13.fiberMass, hf, ite_true, S13.gaussianWeight, q, Pi.zero_apply, sub_zero, one_pow,
      mul_one]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have g3 : (∏ i, if c.sweepRetained i.val then (if k.2.2.2 i = [] then 1 else 0) else
      if wordEndpoint (k.2.2.2 i) = (firstValue c k.2.2.1 (.sweepLeft i),
        firstValue c k.2.2.1 (.sweepRight i))
      then S13.positiveCountMass (F05.peelingTime P) (k.2.2.2 i).length *
        ((k.2.2.2 i).map fun z =>
          ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod else 0).toReal =
      (∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else
        Real.exp (-((keyScales c P k).2.1 i.val - 1) ^ 2 / 2)) * (P1300.nuisanceWords k.2).toReal := by
    rw [P1300.nuisanceWords, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have q := Finset.prod_ne_zero_iff.1 h3 i (Finset.mem_univ _)
    by_cases hi : c.sweepRetained i.val
    · rw [ite_eq_left hi] at q
      have q0 : k.2.2.2 i = [] := by by_contra hn; exact q (ite_eq_right hn)
      simp only [hi, ite_true, q0, ENNReal.toReal_one, mul_one]
    · rw [ite_eq_right hi] at q
      have q0 : wordEndpoint (k.2.2.2 i) = (firstValue c k.2.2.1 (.sweepLeft i),
          firstValue c k.2.2.1 (.sweepRight i)) := by by_contra hn; exact q (ite_eq_right hn)
      rw [ite_eq_left q0] at q
      have q1 : (k.2.2.2 i).length ≠ 0 := by
        intro hn; rw [hn, S13.positiveCountMass_zero, zero_mul] at q; exact q rfl
      have q2 : (keyScales c P k).2.1 i.val = ((k.2.2.2 i).length : ℝ) / F05.peelingTime P := by
        simp only [keyScales, i.isLt, ite_true, word_length c k i hi]
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, ite_eq_left q0, ENNReal.toReal_mul, q2,
        S13.positiveCountMass, ite_eq_right q1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rfl
  unfold nuisanceMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, g1, g2, g3, heat]
  ring

end CriticalFK.P1754
