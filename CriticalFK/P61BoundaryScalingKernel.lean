import CriticalFK.P61BoundaryLocalComparison
import CriticalFK.P61BoundaryMap

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03S2 MoT.S03A9A

def edgeAff (z r x : ℝ) : ℝ := 0 + 1 / r * (x-z)
def edgeInv (z r x : ℝ) : ℝ := z + r*x

lemma edgeAff_cont (z r : ℝ) : Continuous (edgeAff z r) := by unfold edgeAff; fun_prop
lemma edgeInv_cont (z r : ℝ) : Continuous (edgeInv z r) := by unfold edgeInv; fun_prop
lemma edgeAff_inv (z : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) : edgeAff z r (edgeInv z r x) = x := by
  dsimp [edgeAff, edgeInv]; field_simp [hr.ne'] <;> ring
lemma edgeInv_aff (z : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) : edgeInv z r (edgeAff z r x) = x := by
  dsimp [edgeAff, edgeInv]; field_simp [hr.ne'] <;> ring
lemma edgeAff_maps (z : ℝ) {r : ℝ} (hr : 0 < r) :
    MapsTo (edgeAff z r) (edgeInterval z r) (edgeInterval 0 1) := by
  intro x hx
  have h := (sim_chart (x := z) (y := 0) hr zero_lt_one).2.2 x hx
  exact h.1
lemma edgeInv_maps (z : ℝ) {r : ℝ} (hr : 0 < r) :
    MapsTo (edgeInv z r) (edgeInterval 0 1) (edgeInterval z r) := by
  intro x hx
  change z-r < z+r*x ∧ z+r*x < z+r
  change 0-1 < x ∧ x < 0+1 at hx
  constructor <;> nlinarith [mul_pos hr (by linarith : 0 < x+1), mul_pos hr (by linarith : 0 < 1-x)]

lemma normalized_aff {α : ℝ} (hα : α ∈ Ioo (0:ℝ) criticalExponent)
    (z : ℝ) {r : ℝ} (hr : 0 < r) {h : Fld (S01.diskWindow (0:ℝ) 1)}
    (H : Sk03.EdgeGood (criticalExponent*α) (edgeInterval 0 1) (S03F1.evenFld (halfBallW 0 1) h)) :
    (normalizedChaos α z r (S03F1.comp (S01.diskWindow z r) (sim z (0:ℝ) r 1) h)).map (edgeAff z r) =
      ENNReal.ofReal (Real.exp (criticalExponent*α/2 * Q (criticalExponent*α) * Real.log r)) • normalizedChaos α 0 1 h := by
  let γ := criticalExponent*α
  have hγ : γ ∈ Ioo (0:ℝ) 2 := ⟨mul_pos criticalExponent_pos hα.1, by
    dsimp [γ]; nlinarith [criticalExponent_sq, mul_lt_mul_of_pos_left hα.2 criticalExponent_pos]⟩
  have hψ := sim_half (x := z) (y := 0) hr zero_lt_one
  have hst : ∀ w ∈ Metric.ball (z:ℂ) r, sim (z:ℂ) (0:ℝ) r 1 (star w) = star (sim (z:ℂ) (0:ℝ) r 1 w) := by
    intro w _
    have hc : ∀ t : ℝ, star (t : ℂ) = t := Complex.conj_ofReal
    unfold sim
    rw [star_add, star_mul', star_sub, hc, hc, hc]
  obtain ⟨_, _, a1, a2⟩ := S03A4.edge_chart hγ (S03A9A.flat_half 0 1) H (sim_chart (x := z) hr zero_lt_one)
  have b2 := edge_add (S03A9A.flat_half z r) a1 (u := fun _ => -(Q γ * Real.log (1/r))) continuousOn_const
  have hc : -(γ/2*(Q γ*Real.log (1/r))) = γ/2*Q γ*Real.log r := by rw [one_div, Real.log_inv]; ring
  have hv : ∀ B ⊆ edgeInterval z r, MeasurableSet B →
      normalizedChaos α z r (S03F1.comp (S01.diskWindow z r) (sim z (0:ℝ) r 1) h) B =
      (ENNReal.ofReal (Real.exp (γ/2*Q γ*Real.log r)) • normalizedChaos α 0 1 h) (edgeAff z r '' B) := by
    intro B hB hmB
    change ((ENNReal.ofReal (2*(criticalExponent-α)))⁻¹ •
      edgeLen γ (Ioo (z-r) (z+r)) (S03F1.evenFld (halfBallW z r)
        (S03F1.comp (ballW z r) (sim z (0:ℝ) r 1) h))) B = _
    have heven : S03F1.evenFld (halfBallW z r)
        (S03F1.comp (ballW z r) (sim z (0:ℝ) r 1) h) =
        S03F1.comp (halfBallW z r) (sim z (0:ℝ) r 1)
          (S03F1.evenFld (halfBallW 0 1) h) := by
      simpa only [S01.diskWindow, ballW] using
        (even_comp (sim_conf hr zero_lt_one) hψ hst h).symm
    rw [heven, comp_eq γ hr zero_lt_one hψ (S03F1.evenFld (halfBallW 0 1) h),
      b2, withDensity_const]
    simp only [Measure.smul_apply, smul_eq_mul, mul_neg, hc, normalizedChaos, rawChaos]
    rw [a2 B hB hmB]
    unfold edgeAff
    simp only [edgeInterval, zero_sub, zero_add, γ]
    ring
  apply map_eq_of_values isOpen_Ioo (edgeAff_cont z r).measurable (edgeAff_maps z hr)
    (edgeInv_maps z hr) (fun y _ => edgeAff_inv z hr y)
    (normalized_local hα.2 _ _ _).1
  · simp only [Measure.smul_apply, smul_eq_mul, (normalized_local hα.2 0 1 h).1, mul_zero]
  · exact hv

lemma affine_coefficient_tendsto {r : ℝ} (hr : 0 < r) {a : ℕ → ℕ} (ha : StrictMono a) :
    Tendsto (fun n => Real.exp (criticalExponent*nearParameter (a n)/2 *
      Q (criticalExponent*nearParameter (a n)) * Real.log r)) atTop (𝓝 (r^2)) := by
  simp only [near_exponent]
  have hγ := (tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).comp ha.tendsto_atTop
  have he n : S01.nearParameter (a n)/2 * Q (S01.nearParameter (a n)) =
      1 + S01.nearParameter (a n)^2/4 := by
    unfold Q QuantumZipper.Qc
    field_simp [(P62.nearParameter_mem (a n)).1.ne']
    <;> ring
  simp_rw [he]
  have H := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (1:ℝ))).add ((hγ.pow 2).div_const 4)).mul_const (Real.log r))
  have he2 : Real.exp ((1+(2:ℝ)^2/4)*Real.log r) = r^2 := by
    norm_num
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr]
  rwa [he2] at H

end CriticalFK.P61.Boundary
