import CriticalFK.P61Subsequence
import CriticalFK.P62Transfer
import CriticalFK.P53Covariance
import CriticalFK.P52Weyl
import MoT.S03A10AH

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S01 S31 MoT MoT.S03A2 MoT.S03S2 MoT.S03A10A

lemma aff_measurable (z : ℂ) (r : ℝ) : Measurable (aff z r) := by
  unfold aff
  fun_prop

lemma aff_onto (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ConfOnto (aff z r) (diskWindow z r) (diskWindow 0 1) := by
  have H : Conf (aff z r) (diskWindow z r) (diskWindow 0 1) := conf_aff z hr
  refine ⟨H.diff, ?_⟩
  have he : aff z r '' points (diskWindow z r) = points (diskWindow 0 1) := by
    change aff z r '' Metric.ball z r = Metric.ball 0 1
    simpa only [mul_one] using aff_ball z hr 1
  simpa only [he] using H.inj.bijOn_image

lemma disk_chart_good (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂diskLaw z r, ∀ k, MoT.Sk03.AreaGood (nearParameter k) h := by
  apply ae_all_iff.mpr
  intro k
  have hloc := MoT.S03A9A.loc_gff
    (Lib.N25_2.gff_gffLaw (U := diskWindow z r)
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      (m := fun _ => 0) locallyIntegrableOn_zero)
  change MoT.Anc.LocGFF (diskWindow z r) ((diskLaw z r).map id) at hloc
  rw [Measure.map_id] at hloc
  exact MoT.S03A9A.area_good (P62.nearParameter_mem k) hloc

lemma normalized_aff {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (z : ℂ) {r : ℝ} (hr : 0 < r) {h : Fld (diskWindow 0 1)} (H : MoT.Sk03.AreaGood γ h) :
    (normalizedChaos γ (S03F1.comp (diskWindow z r) (aff z r) h)).map (aff z r) =
      ENNReal.ofReal (Real.exp (γ * Q γ * Real.log r)) • normalizedChaos γ h := by
  have hf : Conf (aff z r) (diskWindow z r) (diskWindow 0 1) := conf_aff z hr
  let c := Q γ * Real.log r
  have hc : ContinuousOn (fun _ : ℂ => c) (points (diskWindow z r)) := continuousOn_const
  have hcn : ContinuousOn (fun _ : ℂ => -c) (points (diskWindow z r)) := continuousOn_const
  have he : chg γ (diskWindow z r) (aff z r) h =
      S03F1.comp (diskWindow z r) (aff z r) h + regular (diskWindow z r) (fun _ => -c) := by
    rw [chg_eq γ hf]
    congr 1
    exact reg_congr fun x _ => corr_aff γ z hr x
  have he' : S03F1.comp (diskWindow z r) (aff z r) h =
      chg γ (diskWindow z r) (aff z r) h + regular (diskWindow z r) (fun _ => c) := by
    have hcancel := reg_add (loc_cont hcn) (loc_cont hc)
    simp only [neg_add_cancel, Lib.N25_2.regular_zero] at hcancel
    rw [he, add_assoc, ← hcancel, add_zero]
  rw [he', P52.normalizedChaos_weyl γ _ hc,
    withDensity_const, Measure.map_smul _ (aff_measurable z r).aemeasurable,
    P53.normalizedChaos_map_conf (aff_onto z hr) hγ H]
  congr 2
  dsimp [c]
  ring

lemma vague_smul_limit {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (H : Vg (points U) m μ) {a : ℕ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hc : 0 ≤ c) (ht : Tendsto a atTop (𝓝 c)) :
    Vg (points U) (fun n => ENNReal.ofReal (a n) • m n) (ENNReal.ofReal c • μ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Measure.smul_apply, H.1]
  · intro K hKU hK
    simpa only [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hKU hK)
  · intro f hf hfc hfs
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (ha _),
      ENNReal.toReal_ofReal hc, smul_eq_mul] using (ht.mul (H.2.2 f hf hfc hfs))

lemma affine_coefficient_tendsto {r : ℝ} (hr : 0 < r) {a : ℕ → ℕ}
    (ha : StrictMono a) :
    Tendsto (fun n => Real.exp (nearParameter (a n) * Q (nearParameter (a n)) * Real.log r))
      atTop (𝓝 (r^4)) := by
  have hγ := (tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).comp ha.tendsto_atTop
  have he n : nearParameter (a n) * Q (nearParameter (a n)) =
      2 + nearParameter (a n)^2 / 2 := by
    unfold Q QuantumZipper.Qc
    field_simp [(P62.nearParameter_mem (a n)).1.ne']
    <;> ring
  simp_rw [he]
  have H := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (2:ℝ))).add ((hγ.pow 2).div_const 2)).mul_const (Real.log r))
  have he4 : Real.exp ((2 + (2:ℝ)^2 / 2) * Real.log r) = r^4 := by
    norm_num
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr]
  rw [he4] at H
  exact H

end CriticalFK.P61
