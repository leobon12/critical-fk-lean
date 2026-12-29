import CriticalFK.P1754Total
import CriticalFK.P1754Rows
import CriticalFK.P1754Rank
import CriticalFK.P1754Count
import CriticalFK.P1406
import CriticalFK.P1298Support

/-! P1754: hyperplanes for the base point carry no mass at weak limits of the scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

/-- An integer linear reading is bounded by the size of its argument. -/
theorem reading_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) →+ ℝ) (e : ι → ℤ) (S : ℝ)
    (h : ∀ j, |(e j : ℝ)| ≤ S) : |f e| ≤ (∑ j, |f (Pi.single j 1)|) * S := by
  have h1 : f e = ∑ j, (e j : ℝ) * f (Pi.single j 1) := by
    have h2 : e = ∑ a, e a • (Pi.single a 1 : ι → ℤ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
  rw [h1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

variable (c : FiniteChartCode)

/-- Size of the discrepancy and constant part of all rows. -/
def baseConst : ℝ := ∑ i : Fin (rowCount c),
  ((∑ l, |((compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.discrepancy (Pi.single l 1) : ℝ)|) +
    |((compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.constant : ℝ)|)

theorem baseConst_nonneg : 0 ≤ baseConst c := by unfold baseConst; positivity

theorem base_bound {P B : ℝ} (hP : 1 < P) (a : BlockAtoms c) (h1 : ∀ b i, |rowsOf c P a b i| ≤ B)
    (h2 : discrepancySize c P a ≤ 1) (i) : |(base c a i : ℝ)| ≤ (B + baseConst c) * P := by
  have hP0 : 0 < P := by linarith
  let r := (compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile
  have e : base c a i = (a (slot c i).1).1.2 (slot c i).2 -
      (r.discrepancy (disc c a) + r.constant) := rfl
  have q1 : |((a (slot c i).1).1.2 (slot c i).2 : ℝ)| ≤ B * P := by
    have := h1 (slot c i).1 (slot c i).2
    rwa [rowsOf, abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at this
  have q2 : |(r.discrepancy (disc c a) : ℝ)| ≤ (∑ l, |(r.discrepancy (Pi.single l 1) : ℝ)|) * P :=
    reading_bound ((Int.castAddHom ℝ).comp r.discrepancy.toAddMonoidHom) (disc c a) P fun j => by
      have := (disc_le c hP0 a j).trans h2
      rwa [div_le_one hP0] at this
  have q3 : |(r.constant : ℝ)| ≤ |(r.constant : ℝ)| * P := le_mul_of_one_le_right (abs_nonneg _) hP.le
  have q4 : (∑ l, |(r.discrepancy (Pi.single l 1) : ℝ)|) + |(r.constant : ℝ)| ≤ baseConst c :=
    Finset.single_le_sum (f := fun i : Fin (rowCount c) =>
      (∑ l, |((compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.discrepancy
        (Pi.single l 1) : ℝ)|) +
      |((compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.constant : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  rw [e]
  push_cast
  calc _ ≤ B * P + ((∑ l, |(r.discrepancy (Pi.single l 1) : ℝ)|) * P + |(r.constant : ℝ)| * P) :=
        (abs_sub _ _).trans (add_le_add q1 ((abs_add_le _ _).trans (add_le_add q2 q3)))
    _ = B * P + ((∑ l, |(r.discrepancy (Pi.single l 1) : ℝ)|) + |(r.constant : ℝ)|) * P := by ring
    _ ≤ B * P + baseConst c * P := by gcongr
    _ = _ := by ring

theorem rowMap_rank (hc : c.Separable) : Module.finrank ℤ (LinearMap.range (rowMap c)) =
    ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (rowMap c))
  rw [Module.finrank_fin_fun, (rowMap c).quotKerEquivRange.finrank_eq, finrank_ker] at h1
  have h2 := rank_eq c hc
  omega

/-- The reading of the base point by one functional, as a function of the scales. -/
def form (A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)) (w : Fin c.firsts → ℝ)
    (s : ChartScales) : ℝ := ∑ k, w k * A (flatReal c (rowsAt c (headOf c s))) k

theorem form_continuous (A) (w) : Continuous (form c A w) := by
  have h : Continuous fun s => A (flatReal c (rowsAt c (headOf c s))) :=
    A.continuous_of_finiteDimensional.comp ((flatReal_continuous c).comp
      ((rowsAt_continuous c).comp (headOf_continuous c)))
  exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp h)

theorem reference_fst (hc : c.Separable) {P : ℝ} (hP : 1 < P) (S : Set (BlockAtoms c)) :
    completedReferenceLaw c P {k | k.1 ∈ S} = (Measure.pi fun b => referenceBlockLaw c b P) S := by
  rw [← (P562.CompletedReferenceProbability_of c hc P hP).2,
    Measure.map_apply measurable_fst (Set.to_countable _).measurableSet]
  rfl

theorem block_product (r : Fin c.blocks → ℕ) (C : ℝ) {P : ℝ} (hP : 0 < P) :
    ∏ b, ENNReal.ofReal (C * (P ^ r b)⁻¹) ≤
      ENNReal.ofReal (|C| ^ c.blocks * (P ^ ∑ b, r b)⁻¹) := by
  calc _ ≤ ∏ b, ENNReal.ofReal (|C| * (P ^ r b)⁻¹) := Finset.prod_le_prod fun b _ =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun b _ => by positivity, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib,
          Finset.prod_pow_eq_pow_sum]

/-- Blocks whose base point is bounded and close to the hyperplane. -/
theorem slab_mass (hc : c.Separable) (l : (Fin (rowCount c) → ℝ) →ₗ[ℝ] ℝ)
    (h0 : ∃ z ∈ LinearMap.range (rowMap c), l (ic z) ≠ 0) (δ D : ℝ) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ M P₀ : ℝ, 0 ≤ M ∧ ∀ P ≥ P₀, 1 < P → ∀ η, 0 ≤ η →
      (Measure.pi fun b => referenceBlockLaw c b P) {a | a ∈ P1431.longBlocks c δ P ∧
        a ∈ supported c ∧ (∀ i, |(base c a i : ℝ)| ≤ D * P) ∧ |l (ic (base c a))| ≤ η * P} ≤
          ENNReal.ofReal (M * (η + 1 / P)) := by
  obtain ⟨C, P₀, hC⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  obtain ⟨hr, C₂, hC₂, hS⟩ := slab_count (LinearMap.range (rowMap c)) l h0 D hD
  refine ⟨C₂ * |C| ^ c.blocks, P₀, by positivity, fun P hP hP1 η hη => ?_⟩
  have hP0 : 0 < P := by linarith
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set N := LinearMap.range (rowMap c)
  set q := ENNReal.ofReal (|C| ^ c.blocks * (P ^ Module.finrank ℤ N)⁻¹)
  have hz : ∀ z : N, μ {a | a ∈ P1431.longBlocks c δ P ∧ base c a = z.1} ≤ q := by
    rintro ⟨z, Y, hY⟩
    refine le_trans (measure_mono ?_) ((P1431.fibre_mass c hc δ C P hP1 (hC P hP hP1)
      (extend c 0) Y).trans ((block_product c _ C hP0).trans ?_))
    · rintro a ⟨h1, h2⟩
      exact ⟨h1, (fibre_iff c a 0 Y).2 (by rw [map_zero, add_zero, hY]; exact h2.symm)⟩
    · rw [← rowMap_rank c hc]
  have hsub : {a | a ∈ P1431.longBlocks c δ P ∧
        a ∈ supported c ∧ (∀ i, |(base c a i : ℝ)| ≤ D * P) ∧ |l (ic (base c a))| ≤ η * P} ⊆
      ⋃ z : N, {a | ((∀ i, |(z.1 i : ℝ)| ≤ D * P) ∧ |l (ic z.1)| ≤ η * P) ∧
        a ∈ P1431.longBlocks c δ P ∧ base c a = z.1} := by
    rintro a ⟨h1, h2, h3⟩
    exact mem_iUnion.2 ⟨⟨base c a, base_range c hc a h2⟩, h3, h1, rfl⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hone : ∀ z : N, μ {a | ((∀ i, |(z.1 i : ℝ)| ≤ D * P) ∧ |l (ic z.1)| ≤ η * P) ∧
        a ∈ P1431.longBlocks c δ P ∧ base c a = z.1} ≤
      (if (∀ i, |(z.1 i : ℝ)| ≤ D * P) ∧ |l (ic z.1)| ≤ η * P then (1 : ℝ≥0∞) else 0) * q := by
    intro z
    by_cases h : (∀ i, |(z.1 i : ℝ)| ≤ D * P) ∧ |l (ic z.1)| ≤ η * P
    · rw [ite_eq_left h, one_mul]
      exact (measure_mono fun a ha => ha.2).trans (hz z)
    · rw [ite_eq_right h, zero_mul]
      refine le_of_eq (measure_mono_null (fun a ha => h ha.1) measure_empty)
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (hS P η hP1.le hη) q).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  obtain ⟨r, hr'⟩ : ∃ r, Module.finrank ℤ N = r + 1 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
  rw [hr', Nat.add_sub_cancel, pow_succ]
  field_simp

end CriticalFK.P1754
