import CriticalFK.S15StatementsAdapters
import CriticalFK.S15StatementsBirth
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.CompProdEqIff

/-! P325: finite positive weights, positive extended lower scales, and
uniqueness of the conditional kernel under a joint reroot identity. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace CriticalFK.P325

/-- A positive NNReal-valued integrable function supplies an everywhere finite
weight. Nonzero source mass makes its integral strictly positive. -/
theorem D8_3_prototype_weight_of : CriticalFK.S15.D8_3_prototype_weight := by
  intro Ω _ μ _ hμ
  obtain ⟨g, hgpos, hgmeas, hgint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  refine ⟨fun ω => (g ω : ℝ≥0∞), hgmeas.coe_nnreal_ennreal,
    fun ω => ⟨ENNReal.coe_pos.mpr (hgpos ω), ENNReal.coe_lt_top⟩,
    ?_, hgint.trans ENNReal.one_lt_top⟩
  rw [lintegral_pos_iff_support hgmeas.coe_nnreal_ennreal]
  have hs : Function.support (fun ω => (g ω : ℝ≥0∞)) = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact ENNReal.coe_ne_zero.mpr (hgpos ω).ne'
  rw [hs]
  exact (Measure.measure_univ_pos.mpr hμ)

/-- The bound may be chosen below an infinite liminf as well as a finite one;
no sign condition is needed on the original real sequence. -/
theorem U8_5_scale_equivalence_of : CriticalFK.S15.U8_5_scale_equivalence := by
  intro b
  constructor
  · rintro ⟨c, hc, hcb⟩
    apply (ENNReal.ofReal_pos.mpr hc).trans_le
    exact le_liminf_of_le (by isBoundedDefault)
      (hcb.mono fun j hj => ENNReal.ofReal_le_ofReal hj)
  · intro h
    obtain ⟨c, hc, hcl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    refine ⟨(c : ℝ), by exact_mod_cast hc, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hcl] with j hj
    have hj' : ENNReal.ofReal (c : ℝ) < ENNReal.ofReal (b j) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hj
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.coe_nonneg).mp hj').le

/-- Equality of the full marked laws identifies the two kernels on the common
observation marginal, by finite-kernel uniqueness on a standard Borel payload. -/
theorem U8_4_birth_disintegration_of : CriticalFK.S15.U8_4_birth_disintegration := by
  intro L V _ _ _ P _ G r κ κr _ _ _ _ hj hκ hκr
  exact Kernel.ae_eq_of_compProd_eq (hκ.symm.trans (hj.symm.trans hκr))

end CriticalFK.P325

#print axioms CriticalFK.P325.D8_3_prototype_weight_of
#print axioms CriticalFK.P325.U8_5_scale_equivalence_of
#print axioms CriticalFK.P325.U8_4_birth_disintegration_of
