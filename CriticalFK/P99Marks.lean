import CriticalFK.P99Means
import CriticalFK.P99Critical
import CriticalFK.P91Labels

/-! P99: the identity of the three marks at the critical value, by convergence along a sequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6 MoT.For MoT.S33P1
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P99
open CriticalFK.S04

/-! ## From the circle to the line -/

def line (z : ℂ) : ℝ := (S04.uncayley z).re

theorem measurable_line : Measurable line := by
  unfold line S04.uncayley
  exact Complex.measurable_re.comp ((measurable_const.mul (measurable_const.add measurable_id)).div (measurable_const.sub measurable_id))

theorem continuousAt_line {z : ℂ} (hz : z ≠ 1) : ContinuousAt line z := by
  unfold line S04.uncayley
  exact Complex.continuous_re.continuousAt.comp ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (Ne.symm hz)))

theorem line_bd {x : ℝ} (hx : x ≠ 0) : line (P91.bd x) = x := by
  have h0 := P91.den_ne x
  have h1 : 1 - S04.cayley x = 2 * Complex.I / (x + Complex.I) := by rw [P91.cayley_eq]; ring
  have h2 : 1 + S04.cayley x = 2 * x / (x + Complex.I) := by
    unfold S04.cayley; field_simp; ring
  have : S04.uncayley (S04.cayley x) = x := by
    unfold S04.uncayley
    rw [h1, h2]
    have := Complex.I_ne_zero
    field_simp
  rw [line, P91.bd_ne hx, this, Complex.ofReal_re]

theorem bd_ne_one (x : ℝ) : P91.bd x ≠ 1 := by
  have key : ∀ y : ℝ, S04.cayley y ≠ 1 := fun y h => by
    rw [P91.cayley_eq, sub_eq_self, div_eq_zero_iff] at h
    rcases h with h | h
    · simp at h
    · exact P91.den_ne y h
  by_cases hx : x = 0
  · rw [hx, P91.bd_zero]; simpa using key 1
  · rw [P91.bd_ne hx]; exact key x

theorem line_weak {N : ℕ → Measure ℝ} {N₀ : Measure ℝ} [∀ n, IsProbabilityMeasure (N n)] [IsProbabilityMeasure N₀]
    (hN : ∀ n, N n {0} = 0) (hN0 : N₀ {0} = 0)
    (hw : ∀ f : ℂ →ᵇ ℝ, Tendsto (fun n => ∫ z, f z ∂(N n).map P91.bd) atTop (𝓝 (∫ z, f z ∂N₀.map P91.bd))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂N n) atTop (𝓝 (∫ x, f x ∂N₀)) := by
  have hp : ∀ n, IsProbabilityMeasure ((N n).map P91.bd) := fun n =>
    (Measure.isProbabilityMeasure_map_iff P91.measurable_bd.aemeasurable).2 inferInstance
  have hp0 : IsProbabilityMeasure (N₀.map P91.bd) := (Measure.isProbabilityMeasure_map_iff P91.measurable_bd.aemeasurable).2 inferInstance
  have mf : Measurable fun z => f (line z) := f.continuous.measurable.comp measurable_line
  have hS : ∀ N : Measure ℝ, ∀ᵐ z ∂N.map P91.bd, z ∈ ({1}ᶜ : Set ℂ) := fun N =>
    (ae_map_iff P91.measurable_bd.aemeasurable (measurableSet_singleton _).compl).2 (ae_of_all _ fun x => bd_ne_one x)
  have key := P91.weak_ext (S := ({1}ᶜ : Set ℂ)) (M := ‖f‖) (F := fun (_ : ℕ) z => f (line z)) (F₀ := fun z => f (line z)) P91.Net.of_secondCountable
    (Eventually.of_forall fun n => hS (N n)) (hS N₀) hw (fun _ => mf) mf (fun _ z => f.norm_coe_le_norm _) (fun z => f.norm_coe_le_norm _)
    fun z hz => ((f.continuous.continuousAt.comp (continuousAt_line hz)).tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_fst
  have e : ∀ N : Measure ℝ, N {0} = 0 → ∫ z, f (line z) ∂N.map P91.bd = ∫ x, f x ∂N := fun N h => by
    rw [integral_map P91.measurable_bd.aemeasurable mf.aestronglyMeasurable]
    exact integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h).mono fun x hx => by
      show f (line (P91.bd x)) = f x
      rw [line_bd hx])
  simpa only [fun n => e _ (hN n), e _ hN0] using key

/-! ## The critical disk -/

variable {s : ℝ}

theorem critical_good (hc : U4_2_local_chaos) (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) (hs : 0 < s) :
    ∀ᵐ ω ∂stripNoiseLaw, Good 2 s ω := by
  have hj := L4_4_joint_of h2 h3
  have h := P91.critical_good hc hj hs
  rw [diskLaw, shapeLaw, ite_eq_left rfl] at h
  filter_upwards [ae_of_ae_map ((hj s hs).1 2 (Or.inr rfl)).1.aemeasurable h] with ω hω
  refine good_of hs ?_
  rw [P91.lengthState_eq] at hω
  change CircleLength (finiteVersion ((halfLength 2 (half 2 s ω)).map P91.bd) : Measure ℂ) s at hω
  by_cases hf : IsFiniteMeasure ((halfLength 2 (half 2 s ω)).map P91.bd)
  · rwa [P91.finiteVersion_coe] at hω
  · rw [finiteVersion_not hf] at hω
    have := hω.2.1
    simp only [FiniteMeasure.toMeasure_zero, Measure.coe_zero, Pi.zero_apply] at this
    exact absurd this.symm (ENNReal.ofReal_pos.2 hs).ne'

theorem weak_of_good {v : ℕ → ℝ} {ω : StripNoise} (hG : ∀ n, Good (v n) s ω) (hG2 : Good 2 s ω)
    (H : Tendsto (fun n => (diskState (v n) (S04.diskField (v n) s ω)).2.2) atTop (𝓝 (diskState 2 (S04.diskField 2 s ω)).2.2)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂nlen (v n) s ω) atTop (𝓝 (∫ x, f x ∂nlen 2 s ω)) := by
  have := fun n => (hG n).prob
  have := hG2.prob
  refine line_weak (fun n => (hG n).atom 0) (hG2.atom 0) (fun g => ?_) f
  simp only [fun n => (hG n).circ, hG2.circ, integral_smul_measure]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 H g).const_smul _

/-- **The identity of the three marks at the critical value**, for real tests. -/
theorem critical_id (hc : U4_2_local_chaos) (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) (hs : 0 < s)
    {c : ℝ → ℝ} {M : ℝ} (cc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) (hM : ∀ x, |c x| ≤ M) (φ : HTest) :
    ∫ ω, ∫ x, val c φ 2 (half 2 s ω) x ∂nlen 2 s ω ∂stripNoiseLaw =
      ∫ ω, ∫ q, val3 c φ 2 (half 2 s ω) q ∂(nlen 2 s ω).prod ((nlen 2 s ω).prod (nlen 2 s ω)) ∂stripNoiseLaw := by
  obtain ⟨v, hv, hsub, H⟩ := disks_tendsto h2 h3 hs
  have hv' : Tendsto v atTop (𝓝 2) := hv.mono_right nhdsWithin_le_nhds
  have hG : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, Good (v n) s ω := ae_all_iff.2 fun n => below_good (hsub n) hs
  choose A B mA mB bA bB eA eB hAB using fun n => below_id (hsub n) hs cc hc0 hM φ
  have hT := tilt_of_vanishing h3
  have LA := tilt_limit hT hv hsub (F := A) (fun n => (mA n).aestronglyMeasurable) bA
    (F₀ := fun ω => ∫ x, val c φ 2 (half 2 s ω) x ∂nlen 2 s ω) (by
      filter_upwards [H, hG, critical_good hc h2 h3 hs, ae_all_iff.2 eA] with ω h g g2 e
      have := fun n => (g n).prob
      have := g2.prob
      simp only [e]
      exact one_limit hv' two_ne_zero (conv_chg S06P9.conf_log hv' two_ne_zero h.1) (fun n => (g n).atom 0) (g2.atom 0)
        (weak_of_good g g2 h.2) cc hM φ)
  have LB := tilt_limit hT hv hsub (F := B) (fun n => (mB n).aestronglyMeasurable) bB
    (F₀ := fun ω => ∫ q, val3 c φ 2 (half 2 s ω) q ∂(nlen 2 s ω).prod ((nlen 2 s ω).prod (nlen 2 s ω))) (by
      filter_upwards [H, hG, critical_good hc h2 h3 hs, ae_all_iff.2 eB] with ω h g g2 e
      have := fun n => (g n).prob
      have := g2.prob
      simp only [e]
      exact three_limit hv' two_ne_zero (conv_chg S06P9.conf_log hv' two_ne_zero h.1) (fun n => (g n).atom) g2.atom
        (weak_of_good g g2 h.2) cc hM φ)
  exact tendsto_nhds_unique LA (LB.congr fun n => (hAB n).symm)

end CriticalFK.P99
