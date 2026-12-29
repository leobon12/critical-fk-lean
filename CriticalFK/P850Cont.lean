import CriticalFK.P850Chart
import IGBlueprint.Lib.N40_1FinCInf
import CriticalFK.P850Turn

/-! P850, 5: the turned disk seen from its mark converges when field, mark and parameter converge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
open IGBlueprint.Lib.N40_1Fin (CV)
namespace CriticalFK.P850
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField seen

/-! ## The chart is continuous in the mark -/

theorem seenChart_cont (θ : ℝ) {z u : ℂ} (hz : ‖z‖ < 1) (hu : u ∈ points pWin) :
    ContinuousAt (fun p : ℂ × ℂ => seenChart θ p.1 p.2) (z, u) := by
  have hc := Complex.norm_exp_ofReal_mul_I θ
  set c := Complex.exp (θ * Complex.I) with hcdef
  have hu1 : ‖u‖ < 1 := (P603.mem_p.1 hu).2
  have hs : ‖star z‖ = ‖z‖ := norm_star z
  have h1 : 1 + star z ≠ 0 := fun h => by
    have h2 : ‖star z‖ = 1 := by rw [show star z = -1 by linear_combination h]; simp
    linarith
  have ha : ‖-(1 + z) / (1 + star z)‖ = 1 := by
    have h2 : ‖1 + star z‖ = ‖1 + z‖ := by rw [← norm_star (1 + z)]; simp
    rw [norm_div, norm_neg, h2, div_self]
    rw [← h2]; exact norm_ne_zero_iff.2 h1
  have h2 : 1 + star z * (-(1 + z) / (1 + star z)) * (c * u) ≠ 0 := fun h => by
    have h3 : ‖star z * (-(1 + z) / (1 + star z)) * (c * u)‖ = 1 := by
      rw [show star z * (-(1 + z) / (1 + star z)) * (c * u) = -1 by linear_combination h]; simp
    rw [norm_mul, norm_mul, norm_mul, ha, hc, hs] at h3
    nlinarith [norm_nonneg z, norm_nonneg u]
  have hm : rootMap z (c * u) ∈ points dWin :=
    (P607.conf_rootMap hz).maps ((P603.conf_rot hc).maps hu)
  have h4 : 1 - rootMap z (c * u) ≠ 0 := sub_ne_zero.2 (ne_one_of (mem_disk.1 hm)).symm
  have h5 : uncayley (rootMap z (c * u)) ∈ Complex.slitPlane := by
    have h6 : 0 < (uncayley (rootMap z (c * u))).im := conf_uncayley.maps hm
    exact Complex.mem_slitPlane_iff.2 (Or.inr h6.ne')
  have k1 : ContinuousAt (fun p : ℂ × ℂ => rootMap p.1 (c * p.2)) (z, u) := by
    have e1 : ContinuousAt (fun p : ℂ × ℂ => -(1 + p.1) / (1 + star p.1)) (z, u) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) h1
    have e2 : ContinuousAt (fun p : ℂ × ℂ => c * p.2) (z, u) := by fun_prop
    have e3 : ContinuousAt (fun p : ℂ × ℂ => star p.1) (z, u) := by fun_prop
    unfold S49.rootMap
    exact ContinuousAt.div (continuousAt_fst.add (e1.mul e2)) (continuousAt_const.add ((e3.mul e1).mul e2)) h2
  have k2 : ContinuousAt uncayley (rootMap z (c * u)) := by
    unfold uncayley
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id) h4
  have k3 : ContinuousAt (fun p : ℂ × ℂ => uncayley (rootMap p.1 (c * p.2))) (z, u) :=
    ContinuousAt.comp (g := uncayley) (f := fun p : ℂ × ℂ => rootMap p.1 (c * p.2)) k2 k1
  exact ContinuousAt.clog k3 h5

theorem Q_lim {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 2)) : Tendsto (fun n => Q (γ n)) atTop (𝓝 (Q 2)) := by
  unfold MoT.Q QuantumZipper.Qc
  exact (tendsto_const_nhds.div hγ two_ne_zero).add (hγ.div_const 2)

theorem chart_cv {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : ‖z₀‖ < 1) (θ : ℝ) :
    CV (points pWin) (fun n => seenChart θ (z n)) (seenChart θ z₀) := fun u hu => by
  have h1 : Tendsto (fun p : ℕ × ℂ => (z p.1, p.2)) (atTop ×ˢ 𝓝 u) (𝓝 (z₀, u)) :=
    (hz.comp tendsto_fst).prodMk_nhds tendsto_snd
  have h2 := (seenChart_cont θ hz₀ hu).tendsto
  exact Tendsto.comp (g := fun p : ℂ × ℂ => seenChart θ p.1 p.2) (f := fun p : ℕ × ℂ => (z p.1, p.2)) h2 h1

theorem seen_tendsto_in {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 2)) {h : ℕ → StripField} {h₀ : StripField}
    (hh : ∀ ψ : Test quantumStrip, Tendsto (fun n => h n ψ) atTop (𝓝 (h₀ ψ))) {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hs : ∀ n, ‖z n‖ < 1) (hz₀ : ‖z₀‖ < 1) (θ : ℝ) (φ : Test pWin) :
    Tendsto (fun n => seen (γ n) θ (h n) (z n) φ) atTop (𝓝 (seen 2 θ h₀ z₀ φ)) := by
  have key := chg_tendsto (U := quantumStrip) (V := pWin) (γ := γ) (γ₀ := 2) (Q_lim hγ) (ψ := fun n => seenChart θ (z n)) (F := seenChart θ z₀)
    (fun n => conf_seenChart θ (hs n)) (conf_seenChart θ hz₀) ((chart_cv hz hz₀ θ).tluo pWin.isOpen) (h := h) (h₀ := h₀) hh φ
  have e : ∀ n, seen (γ n) θ (h n) (z n) φ = chg (γ n) pWin (seenChart θ (z n)) (h n) φ := fun n =>
    congrArg (fun k : PField => k φ) (seen_chart (γ n) θ (h n) (hs n))
  have e₀ : seen 2 θ h₀ z₀ φ = chg 2 pWin (seenChart θ z₀) h₀ φ := congrArg (fun k : PField => k φ) (seen_chart 2 θ h₀ hz₀)
  rw [e₀, funext e]
  exact key

/-- **Field, mark and parameter converge together.** -/
theorem seen_tendsto {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 2)) {h : ℕ → StripField} {h₀ : StripField}
    (hh : ∀ ψ : Test quantumStrip, Tendsto (fun n => h n ψ) atTop (𝓝 (h₀ ψ))) {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hz₀ : ‖z₀‖ < 1) (θ : ℝ) (φ : Test pWin) :
    Tendsto (fun n => seen (γ n) θ (h n) (z n) φ) atTop (𝓝 (seen 2 θ h₀ z₀ φ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.norm.eventually (gt_mem_nhds hz₀))
  have ht := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat (f := fun n => seen (γ n) θ (h n) (z n) φ) N).1 ?_
  exact seen_tendsto_in (γ := fun n => γ (n + N)) (hγ.comp ht) (h := fun n => h (n + N)) (fun ψ => (hh ψ).comp ht)
    (z := fun n => z (n + N)) (hz.comp ht) (fun n => hN _ (Nat.le_add_left _ _)) hz₀ θ φ

end CriticalFK.P850
