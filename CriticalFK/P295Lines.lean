import CriticalFK.P295Line
import MoT.S12R1E

/-! # P295: Step D of U1 (`U1_lines`): absolute continuity on almost all lines, Morera -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
open scoped ENNReal

namespace CriticalFK.P295
open S45

/-- The diameter of the image of a ball is a lower semicontinuous function of the centre, for every map. -/
lemma measurable_ediam_ball (S : ℂ → ℂ) (ε : ℝ) : Measurable fun z => ediam (S '' ball z ε) := by
  refine LowerSemicontinuous.measurable fun z a ha => ?_
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ ball z ε, ∃ y ∈ ball z ε, a < edist (S x) (S y) := by
    by_contra hc
    push Not at hc
    refine not_le.2 ha (ediam_le ?_)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hc x hx y hy
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_comm.1 hx), isOpen_ball.mem_nhds (mem_ball_comm.1 hy)]
    with w hw1 hw2
  exact hxy.trans_le (edist_le_ediam_of_mem (mem_image_of_mem S (mem_ball_comm.1 hw1))
    (mem_image_of_mem S (mem_ball_comm.1 hw2)))

/-- **Almost every line** in the direction `v`. -/
theorem ae_line_id {S G : ℂ → ℂ} {c A K : Set ℂ} (hA : IsClosed A) (hAc : A ⊆ c) (hK : MeasurableSet K)
    (hG : Integrable G) (hGA : ∀ z ∈ A, G z = 0) (hd : ∀ z ∈ K, z ∉ A → HasDerivAt S (G z) z)
    (hm : MeanSmall c S K) {v v' : ℂ} (hv : ‖v‖ = 1)
    (hmp : MeasurePreserving (fun x : ℝ × ℝ => (x.2 : ℂ) * v + x.1 * v') (volume.prod volume) volume) :
    ∀ᵐ s : ℝ, ∀ p q : ℝ, (∀ t ∈ uIcc p q, (t : ℂ) * v + s * v' ∈ K) →
      S (q * v + s * v') - S (p * v + s * v') = ∫ t in p..q, v * G (t * v + s * v') := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the function of the mean
  set F : ℕ → ℂ → ℝ≥0∞ := fun n =>
    (K ∩ thickening (ε n) c).indicator fun z => (ENNReal.ofReal (ε n))⁻¹ * ediam (S '' ball z (ε n)) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((measurable_ediam_ball S (ε n)).const_mul _).indicator (hK.inter isOpen_thickening.measurableSet)
  have hnear : ∀ n z, (c ∩ ball z (ε n)).Nonempty ↔ z ∈ thickening (ε n) c := fun n z => by
    rw [mem_thickening_iff]
    exact ⟨fun ⟨x, hx, hxz⟩ => ⟨x, hx, mem_ball'.1 hxz⟩, fun ⟨x, hx, hxz⟩ => ⟨x, hx, mem_ball'.2 hxz⟩⟩
  have hFt : Tendsto (fun n => ∫⁻ z, F n z) atTop (𝓝 0) := by
    have h1 := hm.comp (tendsto_nhdsWithin_iff.2 ⟨hεt, Eventually.of_forall hε0⟩)
    refine h1.congr fun n => ?_
    have hset : {z ∈ K | (c ∩ ball z (ε n)).Nonempty} = K ∩ thickening (ε n) c := by
      ext z; exact and_congr_right fun _ => hnear n z
    rw [hF]
    simp only [Function.comp_apply]
    rw [hset, lintegral_indicator (hK.inter isOpen_thickening.measurableSet),
      lintegral_const_mul _ (measurable_ediam_ball S (ε n))]
  set e : ℝ × ℝ → ℂ := fun x => (x.2 : ℂ) * v + x.1 * v' with he
  set a : ℕ → ℝ → ℝ≥0∞ := fun n s => ∫⁻ t : ℝ, F n (t * v + s * v') with ha
  have ham : ∀ n, Measurable (a n) := fun n => ((hFm n).comp hmp.measurable).lintegral_prod_right'
  have hai : ∀ n, ∫⁻ s, a n s = ∫⁻ z, F n z := fun n => by
    rw [← hmp.lintegral_comp (hFm n)]
    exact (lintegral_prod _ ((hFm n).comp hmp.measurable).aemeasurable).symm
  have hlim : ∀ᵐ s : ℝ, liminf (fun n => a n s) atTop = 0 := by
    have h1 : ∫⁻ s, liminf (fun n => a n s) atTop = 0 := by
      refine nonpos_iff_eq_zero.1 ((lintegral_liminf_le ham).trans ?_)
      simp only [hai]
      exact hFt.liminf_eq.le
    exact (lintegral_eq_zero_iff (Measurable.liminf ham)).1 h1
  have hGs : ∀ᵐ s : ℝ, Integrable fun t : ℝ => G (t * v + s * v') :=
    (hmp.integrable_comp_of_integrable hG).prod_right_ae
  filter_upwards [hlim, hGs] with s hs1 hs2
  have hcont : Continuous fun t : ℝ => (t : ℂ) * v + s * v' := by fun_prop
  have hdist : ∀ x y : ℝ, dist ((x : ℂ) * v + s * v') (y * v + s * v') = dist x y := fun x y => by
    rw [dist_add_right, dist_eq_norm, ← sub_mul, norm_mul, hv, mul_one, ← ofReal_sub, norm_real, ← dist_eq_norm]
  have key : ∀ p q : ℝ, p < q → (∀ t ∈ uIcc p q, (t : ℂ) * v + s * v' ∈ K) →
      S (q * v + s * v') - S (p * v + s * v') = ∫ t in p..q, v * G (t * v + s * v') := by
    intro p q hpq hpK
    rw [uIcc_of_le hpq.le] at hpK
    refine line_id (f := fun t : ℝ => S (t * v + s * v')) (E := (fun t : ℝ => (t : ℂ) * v + s * v') ⁻¹' A)
      (hA.preimage hcont) hpq (hs2.const_mul v) (fun t ht => by rw [hGA _ ht, mul_zero]) (fun t ht htA => ?_)
      (W := fun n t => (thickening (ε n) c).indicator (fun z => ediam (S '' ball z (ε n))) (t * v + s * v'))
      hε0 hεt (fun n t ht hne x hx y hy => ?_) (fun η hη => ?_)
    · have h1 := hd _ (hpK t ht) htA
      have h2 : HasDerivAt (fun z : ℂ => z * v + s * v') v t := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const v).add_const ((s : ℂ) * v')
      have h3 := (HasDerivAt.comp (t : ℂ) h1 h2).comp_ofReal
      rw [mul_comm v]
      exact h3
    · obtain ⟨u, huA, hut⟩ := hne
      have hz : (t : ℂ) * v + s * v' ∈ thickening (ε n) c :=
        mem_thickening_iff.2 ⟨_, hAc huA, by rw [hdist]; exact mem_ball'.1 hut⟩
      rw [indicator_of_mem hz]
      exact edist_le_ediam_of_mem (mem_image_of_mem S (by rw [mem_ball, hdist]; exact hx))
        (mem_image_of_mem S (by rw [mem_ball, hdist]; exact hy))
    · have hf : ∃ᶠ n in atTop, a n s < η := frequently_lt_of_liminf_lt (by isBoundedDefault) (by rw [hs1]; exact hη)
      refine hf.mono fun n hn => le_trans ?_ hn.le
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hε0 n)).ne')]
      refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [hF]
      dsimp only
      by_cases hz : (t : ℂ) * v + s * v' ∈ thickening (ε n) c
      · rw [indicator_of_mem hz, indicator_of_mem (show _ ∈ K ∩ thickening (ε n) c from ⟨hpK t ht, hz⟩)]
      · rw [indicator_of_notMem hz, mul_zero]
        exact zero_le
  intro p q hpK
  rcases lt_trichotomy p q with h | h | h
  · exact key p q h hpK
  · subst h; simp
  · rw [intervalIntegral.integral_symm, ← key q p h (by rwa [uIcc_comm])]
    ring

lemma mp_vert : MeasurePreserving (fun x : ℝ × ℝ => (x.2 : ℂ) * I + x.1 * 1) (volume.prod volume) volume := by
  have h := volume_preserving_equiv_real_prod.symm
  rw [Measure.volume_eq_prod] at h
  have he : (fun x : ℝ × ℝ => (x.2 : ℂ) * I + x.1 * 1) = measurableEquivRealProd.symm := by
    funext x
    rw [measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
    ring
  rw [he]
  exact h

lemma mp_hor : MeasurePreserving (fun x : ℝ × ℝ => (x.2 : ℂ) * 1 + x.1 * I) (volume.prod volume) volume := by
  have h := mp_vert.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have he : (fun x : ℝ × ℝ => (x.2 : ℂ) * 1 + x.1 * I) =
      (fun x : ℝ × ℝ => (x.2 : ℂ) * I + x.1 * 1) ∘ Prod.swap := by
    funext x
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [he]
  exact h

/-- `S45.U1_lines`. -/
theorem U1_lines_of : S45.U1_lines := by
  intro Ω c S hΩ hS hi hc hd _ hm z₀ hz₀
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  set A := closedBall z₀ R ∩ c with hAdef
  have hA : IsClosed A := by
    have : A = closedBall z₀ R \ (Ω \ c) := by
      ext x
      have := @hRΩ x
      simp only [hAdef, mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [this]
    exact ((isCompact_closedBall z₀ R).diff hc).isClosed
  have hUA : ball z₀ R \ A ⊆ Ω \ c := fun x hx =>
    ⟨hRΩ (ball_subset_closedBall hx.1), fun hxc => hx.2 ⟨ball_subset_closedBall hx.1, hxc⟩⟩
  have hKU : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (by rw [hr]; linarith)
  have hKΩ : closedBall z₀ r ⊆ Ω := (hKU.trans ball_subset_closedBall).trans hRΩ
  have hG := MoT.S12R1.integrable_density (U := ball z₀ R) (A := A) (S := S) hA
    (hS.mono (ball_subset_closedBall.trans hRΩ)) (hd.mono hUA) (hi.mono (hUA.trans sdiff_subset)) (z₀ := z₀) hr0
    (closedBall_subset_ball (by rw [hr]; linarith))
  set G := (closedBall z₀ r \ A).indicator (deriv S) with hGdef
  have hGA : ∀ z ∈ A, G z = 0 := fun z hz => indicator_of_notMem (fun h => h.2 hz) _
  have hdG : ∀ z ∈ closedBall z₀ r, z ∉ A → HasDerivAt S (G z) z := fun z hz hzA => by
    rw [hGdef, indicator_of_mem (show z ∈ closedBall z₀ r \ A from ⟨hz, hzA⟩)]
    exact (hd.differentiableAt (hc.mem_nhds (hUA ⟨hKU hz, hzA⟩))).hasDerivAt
  have hmK := hm (closedBall z₀ r) hKΩ (isCompact_closedBall z₀ r)
  have hH := ae_line_id hA inter_subset_right isClosed_closedBall.measurableSet hG hGA hdG hmK norm_one mp_hor
  have hV := ae_line_id hA inter_subset_right isClosed_closedBall.measurableSet hG hGA hdG hmK norm_I mp_vert
  have hfin := MoT.S12R1.differentiableOn_ball_of_lines (S := S) (G := G) (z₀ := z₀) (r := r) (hS.mono hKΩ) hG
    (by simpa only [mul_one, one_mul] using hH)
    (by
      filter_upwards [hV] with x hx p q hpq
      have h := hx p q (fun t ht => by rw [add_comm, mul_one]; exact hpq t ht)
      simp only [mul_one, add_comm (_ * I) (x : ℂ)] at h
      rw [h, intervalIntegral.integral_const_mul])
  exact (hfin.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).differentiableWithinAt

end CriticalFK.P295
