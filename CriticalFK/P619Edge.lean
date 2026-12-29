import CriticalFK.P223Critical
import CriticalFK.P52Weyl
import MoT.S03A2F

/-! P619: the critical boundary measure of ANY field under the addition of a function which is continuous up to the edge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S04 P223
open MoT.S03A2 (Vg)

variable {U V W : Window} {I J : Set ℝ}

/-- Weights with exponents which converge. -/
theorem vague_weight_to {V : Set ℝ} (hV : IsOpen V) {m : ℕ → Measure ℝ} {μ : Measure ℝ} (h0 : ∀ n, m n Vᶜ = 0)
    (hm : ∀ n K, IsCompact K → K ⊆ V → m n K < ⊤) (H : Vg V m μ) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {L : ℝ → ℝ}
    (hL : ContinuousOn L V) :
    Vg V (fun n => (m n).withDensity (fun z => ENNReal.ofReal (Real.exp (c n * L z))))
      (μ.withDensity fun z => ENNReal.ofReal (Real.exp (c₀ * L z))) := by
  have hint : ∀ (ν : Measure ℝ), ν Vᶜ = 0 → ∀ (a : ℝ) (f : ℝ → ℝ), ∫ z, f z ∂ν.withDensity (fun z => ENNReal.ofReal (Real.exp (a * L z))) =
      ∫ z, Real.exp (a * L z) * f z ∂ν := by
    intro ν hν a f
    have hm' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (a * L z))) ν :=
      (P87.aemeas_of_off hV hν ((continuousOn_const (c := a)).mul hL)).exp.ennreal_ofReal
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul₀ hm' (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  refine ⟨withDensity_absolutelyContinuous _ _ H.1, fun K hK hKV => ?_, fun f hf hfc hfU => ?_⟩
  · exact QuantumZipper.GoodSample.withDensity_lt_top hK (H.2.1 K hK hKV) ((continuousOn_const.mul hL).rexp.mono hKV)
  have hconv := QuantumZipper.GoodSample.tendsto_integral_exp_mul hV
    (Eventually.of_forall hm) H.2.2 (v := fun n z => c n * L z) (v0 := fun z => c₀ * L z)
    (continuousOn_const.mul hL) (Eventually.of_forall fun n => continuousOn_const.mul hL) ?_ hf hfc hfU
  · simpa only [hint _ (h0 _), hint _ H.1] using hconv
  · intro K hK hKU ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hL.mono hKU)
    have he : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ he)] with n hn z hz
    have hzM : |L z| ≤ |M| + 1 := by
      have := hM z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    have hn' : |c n - c₀| < ε / (|M| + 1) := hn
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hzM (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity : 0 < |M| + 1)).1 hn')

theorem onEdge {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) : ContinuousOn (fun x : ℝ => u x) J :=
  hu.comp Complex.continuous_ofReal.continuousOn fun _ hx => Or.inr (mem_image_of_mem _ hx)

/-- The lengths below 2, for every field. -/
theorem edgeLen_weyl (γ : ℝ) (hJ : FlatEdge U J) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have key : ∀ (k : Fld U) {v : ℂ → ℝ}, ContinuousOn v (points U ∪ onLine J) → ∀ ν, Vg J (edgeSeq γ k) ν →
      Vg J (edgeSeq γ (k + regular U v)) (ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * v x))) := fun k v hv ν hν =>
    S03A2.Rep.weyl (S03A2.edgeS_fits γ hJ) hv (S03A2.edge_rep γ k J) (S03A2.edge_rep γ _ J) hν
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν
  · obtain ⟨ν, hν⟩ := H
    have h1 := key h hu _ (S03A2.edgeLen_spec hν)
    exact (S03A2.edgeLen_spec h1).unique hJ.1 h1
  · have H' : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (h + regular U u)) ν := by
      rintro ⟨ν, hν⟩
      have h1 := key _ hu.neg _ hν
      rw [show h + regular U u + regular U (-u) = h from P52.add_regular_neg h (hu.mono subset_union_left)] at h1
      exact H ⟨_, h1⟩
    unfold edgeLen
    rw [dite_eq_right H, dite_eq_right H', withDensity_zero_left]

theorem below_weyl (γ : ℝ) (hJ : FlatEdge U J) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    boundaryBelow γ J (h + regular U u) = (boundaryBelow γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  unfold boundaryBelow
  rw [edgeLen_weyl γ hJ h hu, withDensity_smul_measure]

theorem edgeLen_off (γ : ℝ) (h : Fld U) : edgeLen γ J h Jᶜ = 0 := by
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.1
  · rfl

theorem below_off (γ : ℝ) (h : Fld U) : boundaryBelow γ J h Jᶜ = 0 := by
  unfold boundaryBelow
  rw [Measure.smul_apply, edgeLen_off, smul_zero]

theorem below_finite (n : ℕ) (h : Fld U) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) : boundaryBelow (par n) J h K < ⊤ :=
  (P88.below_fin (par_mem n).2 _ h).2 K hK hKJ

theorem crit_spec {h : Fld U} {μ : Measure ℝ} (H : BoundarySequenceLimit J par h μ) :
    BoundarySequenceLimit J par h (boundaryCritical U J h) := by
  have h1 : ∃ μ, BoundarySequenceLimit J (fun n => S01.nearParameter (boundarySubsequence n)) h μ := ⟨μ, H⟩
  unfold boundaryCritical
  rw [dite_eq_left h1]
  exact h1.choose_spec

theorem crit_eq (hJ : IsOpen J) {h : Fld U} {μ : Measure ℝ} (H : BoundarySequenceLimit J par h μ) : boundaryCritical U J h = μ :=
  Vg.unique hJ (crit_spec H) H

theorem crit_none {h : Fld U} (H : ¬ ∃ μ, BoundarySequenceLimit J par h μ) : boundaryCritical U J h = 0 := by
  unfold boundaryCritical; exact dite_eq_right H

theorem crit_ne {h : Fld U} (H : boundaryCritical U J h ≠ 0) : BoundarySequenceLimit J par h (boundaryCritical U J h) := by
  by_cases h1 : ∃ μ, BoundarySequenceLimit J par h μ
  · exact crit_spec h1.choose_spec
  · exact absurd (crit_none h1) H

theorem crit_off (h : Fld U) : boundaryCritical U J h Jᶜ = 0 := by
  by_cases h1 : ∃ μ, BoundarySequenceLimit J par h μ
  · exact (crit_spec h1.choose_spec).1
  · rw [crit_none h1]; rfl

/-- **The critical length of every field** under the addition of a function which is continuous up to the edge. -/
theorem crit_weyl (hJ : FlatEdge U J) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    boundaryCritical U J (h + regular U u) = (boundaryCritical U J h).withDensity fun x => ENNReal.ofReal (Real.exp (u x)) := by
  have key : ∀ (k : Fld U) {v : ℂ → ℝ}, ContinuousOn v (points U ∪ onLine J) → ∀ ν, BoundarySequenceLimit J par k ν →
      BoundarySequenceLimit J par (k + regular U v) (ν.withDensity fun x => ENNReal.ofReal (Real.exp (v x))) := by
    intro k v hv ν hν
    have hc : Tendsto (fun n => par n / 2) atTop (𝓝 1) := by simpa using par_tendsto.div_const 2
    have h1 := vague_weight_to hJ.1 (fun n => below_off (par n) k) (fun n K hK hKJ => below_finite n k hK hKJ) hν hc (onEdge hv)
    have h2 : (fun n => (boundaryBelow (par n) J k).withDensity fun z => ENNReal.ofReal (Real.exp (par n / 2 * v z))) =
        fun n => boundaryBelow (par n) J (k + regular U v) := funext fun n => (below_weyl (par n) hJ k hv).symm
    simp only [one_mul] at h1
    rw [h2] at h1
    exact h1
  by_cases H : ∃ ν, BoundarySequenceLimit J par h ν
  · obtain ⟨ν, hν⟩ := H
    exact crit_eq hJ.1 (key h hu _ (crit_spec hν))
  · have H' : ¬ ∃ ν, BoundarySequenceLimit J par (h + regular U u) ν := by
      rintro ⟨ν, hν⟩
      have h1 := key _ hu.neg _ hν
      rw [show h + regular U u + regular U (-u) = h from P52.add_regular_neg h (hu.mono subset_union_left)] at h1
      exact H ⟨_, h1⟩
    rw [crit_none H, crit_none H', withDensity_zero_left]

end CriticalFK.P619
