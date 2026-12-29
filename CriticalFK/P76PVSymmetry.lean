import CriticalFK.F03Symmetrization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76

def deletedCauchy (μ : Measure ℝ) (ρ : ℝ → ℝ) (y ε : ℝ) : ℝ :=
  ∫ w, if ε < |y-w| then ρ w/(y-w) else 0 ∂μ

def cauchyPair (φ ρ : ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  φ z.1*ρ z.1*(if ε < |z.1-z.2| then ρ z.2/(z.1-z.2) else 0)

/-- Symmetric deletion makes the singular terms cancel before taking a limit. -/
theorem deletedCauchy_symmetrize (μ : Measure ℝ) [SFinite μ]
    (φ ρ : ℝ → ℝ) (ε : ℝ)
    (hi : Integrable (cauchyPair φ ρ ε) (μ.prod μ)) :
    2*(∫ y, φ y*ρ y*deletedCauchy μ ρ y ε ∂μ) =
      ∫ y, ∫ w, if ε < |y-w| then
        ((φ y-φ w)/(y-w))*ρ y*ρ w else 0 ∂μ ∂μ := by
  have hpoint (y w : ℝ) : cauchyPair φ ρ ε (y,w) + cauchyPair φ ρ ε (w,y) =
      if ε < |y-w| then ((φ y-φ w)/(y-w))*ρ y*ρ w else 0 := by
    dsimp [cauchyPair]
    rw [abs_sub_comm w y]
    split_ifs
    · rw [show w-y= -(y-w) by ring, div_neg]
      ring
    · ring
  have he : (∫ y, φ y*ρ y*deletedCauchy μ ρ y ε ∂μ) =
      ∫ y, ∫ w, cauchyPair φ ρ ε (y,w) ∂μ ∂μ := by
    unfold deletedCauchy cauchyPair
    simp_rw [integral_const_mul]
  rw [he]
  calc
    _ = (∫ y, ∫ w, cauchyPair φ ρ ε (y,w) ∂μ ∂μ) +
        ∫ y, ∫ w, cauchyPair φ ρ ε (w,y) ∂μ ∂μ := by
      rw [← integral_integral_swap (f := fun y w => cauchyPair φ ρ ε (y,w)) hi]
      ring
    _ = ∫ y, ∫ w, cauchyPair φ ρ ε (y,w)+cauchyPair φ ρ ε (w,y) ∂μ ∂μ :=
      (integral_integral_add hi hi.swap).symm
    _ = _ := by simp_rw [hpoint]

def powerDifference (p : ℕ) (y w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, y^i*w^(p-1-i)

lemma powerDifference_eq {y w : ℝ} (h : y ≠ w) (p : ℕ) :
    powerDifference p y w = (y^p-w^p)/(y-w) := by
  exact (eq_div_iff (sub_ne_zero.mpr h)).mpr (geom_sum₂_mul y w p)

lemma ae_pair_ne (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
  filter_upwards with y
  exact (μ.ae_ne y).mono (fun w hw => Ne.symm hw)

/-- The symmetrized kernel has an ordinary dominated limit. -/
theorem deleted_polynomial_integral_tendsto (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (ρ : ℝ → ℝ) (p : ℕ)
    (hi : Integrable (fun z : ℝ × ℝ => powerDifference p z.1 z.2*ρ z.1*ρ z.2)
      (μ.prod μ)) :
    Tendsto (fun ε : ℝ => ∫ z : ℝ × ℝ,
      if ε < |z.1-z.2| then ((z.1^p-z.2^p)/(z.1-z.2))*ρ z.1*ρ z.2 else 0 ∂μ.prod μ)
      (𝓝[>] 0) (𝓝 (∫ z : ℝ × ℝ, powerDifference p z.1 z.2*ρ z.1*ρ z.2 ∂μ.prod μ)) := by
  let K := fun z : ℝ × ℝ => powerDifference p z.1 z.2*ρ z.1*ρ z.2
  have hset (ε : ℝ) : MeasurableSet {z : ℝ × ℝ | ε < |z.1-z.2|} := by
    exact isOpen_lt continuous_const ((continuous_fst.sub continuous_snd).abs) |>.measurableSet
  have hcongr (ε : ℝ) :
      (fun z : ℝ × ℝ => if ε < |z.1-z.2| then
        ((z.1^p-z.2^p)/(z.1-z.2))*ρ z.1*ρ z.2 else 0) =ᵐ[μ.prod μ]
        {z : ℝ × ℝ | ε < |z.1-z.2|}.indicator K := by
    filter_upwards [ae_pair_ne μ] with z hz
    simp only [Set.indicator_apply, mem_ofPred_eq, K, powerDifference_eq hz]
  have hl : Tendsto (fun ε : ℝ => ∫ z, {z : ℝ × ℝ | ε < |z.1-z.2|}.indicator K z ∂μ.prod μ)
      (𝓝[>] 0) (𝓝 (∫ z, K z ∂μ.prod μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖K z‖)
    · exact Eventually.of_forall (fun ε => hi.aestronglyMeasurable.indicator (hset ε))
    · exact Eventually.of_forall (fun ε => Eventually.of_forall (fun z => by
        simp only [Set.indicator_apply]
        split_ifs <;> simp))
    · exact hi.norm
    · filter_upwards [ae_pair_ne μ] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr hz))).filter_mono
        nhdsWithin_le_nhds] with ε hε
      simp [hε]
  apply hl.congr'
  exact Eventually.of_forall (fun ε => (integral_congr_ae (hcongr ε)).symm)

end CriticalFK.P76
