import CriticalFK.P280Shift
import CriticalFK.P280Flow
import CriticalFK.P280Lengths

/-! P280, 8: the logarithm of the ratio of the two lengths of a shape has a law equivalent to the Lebesgue measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41
open MoT.S04C1 (wt)

/-- The logarithm of the ratio right/left. -/
def tau (γ W : ℝ) (ω : Noise) : ℝ :=
  Real.log (len γ .right (beadShape γ W ω)).toReal - Real.log (len γ .left (beadShape γ W ω)).toReal

theorem aem_tau (γ W : ℝ) : AEMeasurable (tau γ W) noise :=
  (Real.measurable_log.comp_aemeasurable ((measurable_len γ _).comp_aemeasurable (aem_shape γ W)).ennreal_toReal).sub
    (Real.measurable_log.comp_aemeasurable ((measurable_len γ _).comp_aemeasurable (aem_shape γ W)).ennreal_toReal)

/-- The weighted length of a bank. -/
def side (γ c : ℝ) (s : Side) (ω : Noise) : Measure ℝ := ((nu γ ω.2).restrict s.ray).withDensity fun x => wt c (γ / 2) ω.1 x

theorem meas_wt (c lam : ℝ) (b : TwoSided) : Measurable fun x : ℝ => wt c lam b x :=
  (((measurable_hat 2 c).comp (measurable_const.prodMk (Real.measurable_log.comp measurable_norm))).const_mul lam).exp.ennreal_ofReal

theorem side_univ (γ c : ℝ) (s : Side) (ω : Noise) : side γ c s ω univ = size γ c s ω := by
  unfold side; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl

/-- The length of a bank after a shift of the lateral field. -/
theorem len_moved {γ W : ℝ} (s : Side) {ω : Noise} (h1 : S06O2.GoodTwo ω.1) (h2 : Rule γ ω.2) {k : ℂ → ℝ} (hk : ContinuousOn k Dom) (t : ℝ) :
    len γ s (beadShape γ W (ω.1, ω.2 + regular hWin fun z => t * k z)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * (γ / 2 * k x))) ∂side γ (wedgeDrift γ W) s ω := by
  set c := wedgeDrift γ W
  have hu := S04C1.u_cont c 0 h1
  have hk' : ContinuousOn (fun z => t * k z) Dom := continuousOn_const.mul hk
  have hsub : points hWin ⊆ Dom := subset_union_left
  have e : beadShape γ W (ω.1, ω.2 + regular hWin fun z => t * k z) =
      latField γ ω.2 + regular hWin fun z => t * k z + (0 + hat 2 c ω.1 (Real.log ‖z‖)) := by
    unfold beadShape
    rw [S04C1.bead_eq _ h1, S03A6B.latField_eq, S03A6B.latField_eq, S03S2.reg_add (S03S2.loc_cont (hk'.mono hsub)) (S03S2.loc_cont (hu.mono hsub))]
    abel
  have m1 : Measurable fun x : ℝ => wt c (γ / 2) ω.1 x := meas_wt _ _ _
  have mk : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t * (γ / 2 * k x)))) ((nu γ ω.2).restrict s.ray) := by
    have h3 : ContinuousOn (fun x : ℝ => Real.exp (t * (γ / 2 * k x))) s.ray := by
      have : ContinuousOn (fun x : ℝ => k x) s.ray := hk.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, S04C1.ray_ne s hx, rfl⟩
      exact (continuousOn_const.mul (continuousOn_const.mul this)).rexp
    exact (h3.aemeasurable (measurableSet_ray s)).ennreal_ofReal
  unfold len side
  rw [e, h2.add (fun z => t * k z + (0 + hat 2 c ω.1 (Real.log ‖z‖))) (hk'.add hu), withDensity_apply _ (measurableSet_ray s), lintegral_withDensity_eq_lintegral_mul₀ m1.aemeasurable mk]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, wt, Complex.norm_real]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- **The law of the ratio.** -/
theorem tau_law {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) :
    noise.map (tau γ (W γ)) ≪ volume ∧ volume ≪ noise.map (tau γ (W γ)) := by
  obtain ⟨k, B, hk, hp, hn, hB, hac⟩ := exists_shift
  have hg := near_pos hγ
  set c := wedgeDrift γ (W γ) with hc
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else γ / 2 * k x
  have hf0 : ∀ x, x ≠ 0 → f x = γ / 2 * k x := fun x hx => ite_eq_right hx
  have hkr : ContinuousOn (fun x : ℝ => k x) {0}ᶜ := hk.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
  have hf : Measurable f := by
    refine measurable_of_continuousOn_compl_singleton 0 ?_
    exact (continuousOn_const.mul hkr).congr fun x hx => hf0 x hx
  let T : ℝ → Noise → Noise := fun t ω => (ω.1, ω.2 + regular hWin fun z => t * k z)
  have hT : Measurable fun p : ℝ × Noise => T p.1 p.2 := by
    refine measurable_snd.fst.prodMk (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_)
    have e : (fun p : ℝ × Noise => (p.2.2 + regular hWin fun z => p.1 * k z) φ) = fun p => p.2.2 φ + p.1 * ∫ z, k z * φ z := by
      funext p
      have hl : LocallyIntegrableOn (fun z => p.1 * k z) (points hWin) :=
        S03S2.loc_cont ((continuousOn_const.mul hk).mono subset_union_left)
      rw [S03S2.add_app, S03S2.reg_apply hl, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    show Measurable fun p : ℝ × Noise => (p.2.2 + regular hWin fun z => p.1 * k z) φ
    rw [e]
    exact ((S03F1.measurable_eval φ).comp measurable_snd.snd).add (measurable_fst.mul_const _)
  have hmap : ∀ t, noise.map (T t) = twoSided.prod (lat.map fun Y => Y + regular hWin fun z => t * k z) := fun t => by
    have h := Measure.map_prod_map twoSided lat measurable_id (Lib.N25_2.measurable_add_fld (regular hWin fun z => t * k z))
    rw [Measure.map_id] at h
    exact h.symm
  have hpr : ∀ t, IsProbabilityMeasure (lat.map fun Y => Y + regular hWin fun z => t * k z) := fun t =>
    (Measure.isProbabilityMeasure_map_iff (Lib.N25_2.measurable_add_fld _).aemeasurable).2 inferInstance
  have ray_ae : ∀ ω s, ∀ᵐ x ∂side γ c s ω, x ∈ s.ray := fun ω s =>
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_ray s))
  let g : Noise → ℝ → ℝ := fun ω t => cgf f (side γ c .right ω) t - cgf f (side γ c .left ω) t
  have hsz := (size_fin hW hγ .left).and (size_fin hW hγ .right)
  refine flow_law (T := T) hT (fun t => ?_) (fun t => ?_) (aem_tau γ (W γ)) (g := g) ?_ ?_
  · rw [hmap]; exact Measure.AbsolutelyContinuous.rfl.prod (hac t).1
  · rw [hmap]; exact Measure.AbsolutelyContinuous.rfl.prod (hac t).2
  · filter_upwards [sample_ae hγ] with ω hω t
    have hs : ∀ s, Real.log (len γ s (beadShape γ (W γ) (T t ω))).toReal = cgf f (side γ c s ω) t := fun s => by
      rw [show T t ω = (ω.1, ω.2 + regular hWin fun z => t * k z) from rfl, len_moved s hω.1 hω.2 hk t]
      unfold cgf mgf
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (hf.const_mul t).exp.aestronglyMeasurable]
      congr 2
      refine lintegral_congr_ae ((ray_ae ω s).mono fun x hx => ?_)
      simp only [hf0 x (S04C1.ray_ne s hx)]
    show tau γ (W γ) (T t ω) = _
    unfold tau
    rw [hs, hs]
  · filter_upwards [hsz, sample_ae hγ] with ω h1 h2
    have i1 : IsFiniteMeasure (side γ c .right ω) := ⟨by rw [side_univ]; exact h1.2⟩
    have i2 : IsFiniteMeasure (side γ c .left ω) := ⟨by rw [side_univ]; exact h1.1⟩
    have n0 : ∀ s, side γ c s ω ≠ 0 := fun s h0 => by
      have := size_pos (γ := γ) c s h2.2
      rw [← side_univ, h0] at this
      exact lt_irrefl _ this
    have hbd : ∀ s, ∀ᵐ x ∂side γ c s ω, |f x| ≤ γ / 2 * B := fun s => (ray_ae ω s).mono fun x hx => by
      have hx0 := S04C1.ray_ne s hx
      rw [hf0 x hx0, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB x hx0) (by positivity)
    refine ratio_keeps (n0 _) (n0 _) hf (hbd _) (hbd _) ((ray_ae ω .right).mono fun x hx => ?_) ((ray_ae ω .left).mono fun x hx => ?_)
    · have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
      rw [hf0 x hx'.ne']; exact mul_pos (by positivity) (hp x hx')
    · have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
      rw [hf0 x hx'.ne]; exact mul_neg_of_pos_of_neg (by positivity) (hn x hx')

end CriticalFK.P280
