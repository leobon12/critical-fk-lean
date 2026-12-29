import CriticalFK.P451Kernel
import MoT.POIAA

/-!
# P451: Laplace transforms determine a density on the quadrant

From `MoT.POIA.ext_pi` (finite measures on `[0,∞]^ι`), by the map `(a,b) ↦ (ofReal a, ofReal b)`, which has an inverse on the quadrant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P451

def emb (p : ℝ × ℝ) : Fin 2 → ℝ≥0∞ := ![ENNReal.ofReal p.1, ENNReal.ofReal p.2]

def back (x : Fin 2 → ℝ≥0∞) : ℝ × ℝ := ((x 0).toReal, (x 1).toReal)

theorem emb_meas : Measurable emb := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst.ennreal_ofReal
  · exact measurable_snd.ennreal_ofReal

theorem back_meas : Measurable back :=
  (measurable_pi_apply 0).ennreal_toReal.prodMk (measurable_pi_apply 1).ennreal_toReal

theorem ae_quad : ∀ᵐ p ∂(mu.prod mu), 0 < p.1 ∧ 0 < p.2 := by
  rw [mu_prod]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

/-- `e^{-a-b} f(a,b) da db`. -/
def tilt (f : ℝ × ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  (mu.prod mu).withDensity fun p => ENNReal.ofReal (Real.exp (-(p.1 + p.2))) * f p

theorem tilt_back (f : ℝ × ℝ → ℝ≥0∞) : ((tilt f).map emb).map back = tilt f := by
  rw [Measure.map_map back_meas emb_meas]
  have : back ∘ emb =ᵐ[tilt f] id := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_quad] with p hp
    simp [back, emb, ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal hp.2.le]
  rw [Measure.map_congr this, Measure.map_id]

theorem nexp_ofReal {y : ℝ} (hy : 0 ≤ y) : MoT.POIA.nexp (ENNReal.ofReal y) = ENNReal.ofReal (Real.exp (-y)) := by
  rw [MoT.POIA.nexp, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy]

theorem tilt_nexp {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (k : Fin 2 → ℕ) :
    ∫⁻ x, MoT.POIA.nexp (∑ i, k i * x i) ∂(tilt f).map emb =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (Real.exp (-((1 + k 0 : ℝ) * a + (1 + k 1 : ℝ) * b))) * f (a, b) ∂mu ∂mu := by
  have hn : Measurable fun x : Fin 2 → ℝ≥0∞ => MoT.POIA.nexp (∑ i, k i * x i) := by fun_prop
  have hw : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 + p.2))) * f p :=
    Measurable.mul (by fun_prop) hf
  have hr : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-((1 + k 0 : ℝ) * p.1 + (1 + k 1 : ℝ) * p.2))) * f p :=
    Measurable.mul (by fun_prop) hf
  have hc : Measurable fun p : ℝ × ℝ => MoT.POIA.nexp (∑ i, k i * emb p i) := hn.comp emb_meas
  rw [lintegral_map hn emb_meas, tilt, lintegral_withDensity_eq_lintegral_mul _ hw hc,
    ← lintegral_prod _ hr.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_quad] with p hp
  have h1 := hp.1.le
  have h2 := hp.2.le
  have e : ∑ i, (k i : ℝ≥0∞) * emb p i = ENNReal.ofReal (k 0 * p.1 + k 1 * p.2) := by
    rw [Fin.sum_univ_two, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    rfl
  simp only [Pi.mul_apply]
  rw [e, nexp_ofReal (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- **Laplace transforms at the points `(1+i, 1+j)` determine the density.** -/
theorem laplace_ext {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfin : ∫⁻ a, ∫⁻ b, ENNReal.ofReal (Real.exp (-(1 * a + 1 * b))) * f (a, b) ∂mu ∂mu ≠ ⊤)
    (h : ∀ α β : ℝ, 0 < α → 0 < β →
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (Real.exp (-(α * a + β * b))) * f (a, b) ∂mu ∂mu =
        ∫⁻ a, ∫⁻ b, ENNReal.ofReal (Real.exp (-(α * a + β * b))) * g (a, b) ∂mu ∂mu) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, f p = g p := by
  have hw : ∀ {u : ℝ × ℝ → ℝ≥0∞}, Measurable u →
      Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 + p.2))) * u p := fun hu =>
    Measurable.mul (by fun_prop) hu
  have mass : ∀ {u : ℝ × ℝ → ℝ≥0∞}, Measurable u → tilt u univ =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (Real.exp (-(1 * a + 1 * b))) * u (a, b) ∂mu ∂mu := by
    intro u hu
    rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ (hw hu).aemeasurable]
    simp only [one_mul]
  have F1 : IsFiniteMeasure (tilt f) := ⟨by rw [mass hf]; exact hfin.lt_top⟩
  have F2 : IsFiniteMeasure (tilt g) := ⟨by rw [mass hg, ← h 1 1 one_pos one_pos]; exact hfin.lt_top⟩
  have G1 : IsFiniteMeasure ((tilt f).map emb) := Measure.isFiniteMeasure_map _ _
  have G2 : IsFiniteMeasure ((tilt g).map emb) := Measure.isFiniteMeasure_map _ _
  have e1 : (tilt f).map emb = (tilt g).map emb := by
    refine MoT.POIA.ext_pi fun k => ?_
    rw [tilt_nexp hf, tilt_nexp hg]
    exact h _ _ (by positivity) (by positivity)
  have e2 : tilt f = tilt g := by rw [← tilt_back f, e1, tilt_back g]
  have e3 := (withDensity_eq_iff_of_sigmaFinite (hw hf).aemeasurable (hw hg).aemeasurable).1 e2
  rw [← mu_prod]
  filter_upwards [e3] with p hp
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 hp

end CriticalFK.P451
