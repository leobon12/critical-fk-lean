import CriticalFK.P59BoundaryScalar
import CriticalFK.S31StatementsBrownian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma weighted_difference_bound (hA : S32.C0_Masses) (hW : S31.B0_Weight)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b B δ T : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hbB : b ≤ B)
    (hT : t₀ ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r,
      |yMass b δ T f h - yMass B δ T f h| ≤ 2 * (B - b) * addMass δ T f h := by
  have hmass (c : ℝ) (hc : 0 < c) :=
    ((hA z r K t₀ ha c hc).2 t₀ le_rfl T hT δ hδ).2 f hf
  have hi := (hmass b hb (exponential (criticalExponent - δ) T) (by simp)).2.1
  have hib := (hmass b hb (fun h x => exponential (criticalExponent - δ) T h x *
    weight δ (max 0 (deficit b h x T))) (by simp)).2.1
  have hiB := (hmass B (hb.trans_le hbB) (fun h x => exponential (criticalExponent - δ) T h x *
    weight δ (max 0 (deficit B h x T))) (by simp)).2.1
  filter_upwards [hi, hib, hiB] with h hi hib hiB
  dsimp only [S32.yMass, S32.Kernel.yMass, S32.addMass, S32.Kernel.addMass, S32.mass, S32.Kernel.mass]
  rw [← integral_sub hib hiB, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  exact ae_of_all _ fun x => by
    have hdef : deficit B h x T = deficit b h x T + (B - b) := by
      dsimp only [S32.deficit, S32.Kernel.deficit]; ring
    have hmax : max 0 (deficit b h x T) ≤ max 0 (deficit B h x T) := by
      apply max_le_max_left; rw [hdef]; linarith
    have hmax' : max 0 (deficit B h x T) - max 0 (deficit b h x T) ≤ B - b := by
      rw [hdef]
      by_cases hd : 0 ≤ deficit b h x T
      · rw [max_eq_right hd, max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (le_of_not_ge hd)]
        exact sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
    have hw := hW.2.1 δ (gap_subset hδ) _ (le_max_left _ _) _ hmax
    have hn : 0 ≤ f x * exponential (criticalExponent - δ) T h x := mul_nonneg (hf.2 x) (Real.exp_pos _).le
    rw [show f x * (exponential (criticalExponent - δ) T h x * weight δ (max 0 (deficit b h x T))) -
        f x * (exponential (criticalExponent - δ) T h x * weight δ (max 0 (deficit B h x T))) =
        -(f x * exponential (criticalExponent - δ) T h x *
          (weight δ (max 0 (deficit B h x T)) - weight δ (max 0 (deficit b h x T)))) by ring]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hn hw.1)]
    have hh := mul_le_mul_of_nonneg_left (hw.2.trans (by linarith :
      2 * (max 0 (deficit B h x T) - max 0 (deficit b h x T)) ≤ 2 * (B - b))) hn
    nlinarith only [hh]

lemma weighted_difference_limit (hA : S32.C0_Masses) (hW : S31.B0_Weight)
    (hE0 : S32.E0_JointAdditiveZero) {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b B : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hbB : b ≤ B)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => fun h => yMass b p.1 p.2 f h - yMass B p.1 p.2 f h)
      criticalFilter (fun _ => 0) := by
  have hzero := hE0 z r ha.1 K ha.2.1 ha.2.2.1 f hf
  have hd : TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => fun h => 2 * (B - b) * addMass p.1 p.2 f h)
      criticalFilter (fun _ => 0) := by
    simpa only [mul_zero] using inMeasure_const_mul hzero (2 * (B - b))
  apply inMeasure_of_abs_le (X := fun (p : ℝ × ℝ) (h : Fld (S01.diskWindow z r)) =>
    yMass (U := S01.diskWindow z r) b p.1 p.2 f h -
    yMass (U := S01.diskWindow z r) B p.1 p.2 f h) hd
  filter_upwards [critical_eventually t₀] with p hp
  filter_upwards [weighted_difference_bound hA hW ha hb hbB hp.2 hp.1 f hf] with h hh
  exact hh.trans (le_abs_self _)

lemma joint_limit_of_derivative (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass) (hE0 : S32.E0_JointAdditiveZero)
    (hW : S31.B0_Weight) {z : ℝ} {r : ℝ} (hr : 0 < r)
    {K : Set ℝ} (hK : IsCompact K) (hKD : K ⊆ edgeInterval z r)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) {L : Fld (S01.diskWindow z r) → ℝ}
    (hL : TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L)
    (b : ℝ) (hb : 0 < b) :
    TendstoInMeasure (S01.diskLaw z r) (fun p : ℝ × ℝ => yMass b p.1 p.2 f)
      criticalFilter (fun h => 2 * L h) := by
  letI := diskLaw_probability z r
  obtain ⟨t₀, ha, hceil⟩ := hD1 z r hr K hK hKD
  have hzero := hE0 z r hr K hK hKD f hf
  apply inMeasure_localize (X := fun p : ℝ × ℝ => yMass (U := S01.diskWindow z r) b p.1 p.2 f)
  intro η hη
  have hcompl : Tendsto (fun B => 1 - S01.diskLaw z r (ceiling K t₀ B)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) atTop (𝓝 1)) hceil
      (Or.inl (by simp))
  obtain ⟨B, hbB, hsmall⟩ := ((eventually_ge_atTop b).and
    (hcompl.eventually (gt_mem_nhds hη))).exists
  let A := ceiling (U := S01.diskWindow z r) K t₀ B
  have hdif := weighted_difference_limit hA hW hE0 ha hb hbB f hf
  have hloc := localized_joint_limit hA hC hD2 ha (hb.trans_le hbB) f hf hL
    (hzero.comp (ns := fun T : ℝ => ((0 : ℝ), T)) critical_time_tendsto)
  let Z : (ℝ × ℝ) → Fld (S01.diskWindow z r) → ℝ := fun p h =>
    (yMass b p.1 p.2 f h - yMass B p.1 p.2 f h) +
      A.indicator (yMass B p.1 p.2 f) h + Aᶜ.indicator (fun h => 2 * L h) h
  refine ⟨A, Z, ?_, ?_, ?_⟩
  · rw [measure_compl₀ (hA z r K t₀ ha B (hb.trans_le hbB)).1 (measure_ne_top _ _), measure_univ]
    exact hsmall.le
  · have ht := inMeasure_add (inMeasure_add hdif hloc)
      (inMeasure_const (l := criticalFilter) (Aᶜ.indicator (fun h => 2 * L h)))
    simpa only [Z, A, zero_add, indicator_add_compl_apply] using ht
  · exact Eventually.of_forall fun p => ae_of_all _ fun h hh => by
      dsimp only [Z]
      rw [indicator_of_mem hh, indicator_of_notMem (notMem_compl_iff.2 hh)]
      ring

theorem E5_WeightedJoint_from_inputs (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass) (hE0 : S32.E0_JointAdditiveZero)
    (hW : S31.B0_Weight) (hE : S32.E1_Existence) : S32.E5_WeightedJoint := by
  intro z r hr K hK hKD f hf b hb
  exact joint_limit_of_derivative hA hC hD1 hD2 hE0 hW hr hK hKD f hf
    ((E2_Derivative_from_inputs hE z r hr K hK hKD f hf).2.2) b hb

end CriticalFK.P59.Boundary
