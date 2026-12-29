import CriticalFK.P1386Conj
import CriticalFK.P542Volume

/-! P1386: the deterministic part. Charts with the test values of the round sphere have budgets on the plane and direction-free
readings, hence they converge to the identity, up to conjugations; and charts which converge so have these values. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541 CriticalFK.P703

variable {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}

/-! Readings of the round sphere. -/

theorem const_limit : PlaneLimit (fun _ => Homeomorph.refl ST2.Sphere) (Homeomorph.refl ST2.Sphere) (fun z => z) where
  mobius := ⟨1, 0, 0, 1, by simp, fun p => by
    have h : P10.frac 1 0 0 1 p = p := by
      induction p using OnePoint.rec with
      | infty => rw [show (OnePoint.infty : ST2.Sphere) = pole from rfl, P10.frac_pole]; simp
      | coe z => rw [show ((z : ℂ) : ST2.Sphere) = pt z from rfl, P10.frac_pt]; simp
    exact h.symm⟩
  cont := continuous_id
  inj := Function.injective_id
  unif := fun K _ => by
    intro u hu
    exact Eventually.of_forall fun _ z _ => refl_mem_uniformity hu
  inverse := ⟨ContinuousMap.id _, fun u hu => Eventually.of_forall fun _ z => refl_mem_uniformity hu⟩

theorem det_id : (S16.differentialMatrix (ContinuousLinearMap.id ℝ ℂ)).det = 1 := by
  simp [S16.differentialMatrix, Matrix.det_fin_two]

/-- The reading of a rectangle on the round sphere depends on the ratio only. -/
theorem round_rect (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun m : ℕ => S16.imageEL (Homeomorph.refl _) (S16.rectangleFamily z (1 / ((m : ℝ) + 1) * c) L v)) atTop
      (𝓝 (S16.linearRectangleEL (ContinuousLinearMap.id ℝ ℂ) L v)) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have h := P1443.tendsto_E const_limit.cont const_limit.inj (z := z) (hasFDerivAt_id z)
    (by rw [det_id]; exact one_ne_zero) hv hc hL
  refine h.congr fun m => ?_
  exact tendsto_nhds_unique tendsto_const_nhds
    (P1443.tendsto_rect const_limit z (by positivity : 0 < 1 / ((m : ℝ) + 1) * c) hL hv0) |>.symm

/-- **All directional readings are one.** -/
theorem reader_one (hc : Conv f) (hf : IsRound f) (z : ℂ) (i : Fin 4) :
    S16.directionalReader (S16.rectangleProfile f z) i = 1 := by
  set v := S16.axis i with hvd
  have hv : ‖v‖ = 1 := P30.norm_axis i
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  let H : ℕ → ℝ≥0∞ := fun N => S16.linearRectangleEL (ContinuousLinearMap.id ℝ ℂ) ((N : ℝ) + 1) v
  have hH : Tendsto (fun N : ℕ => H N / ENNReal.ofReal ((N : ℝ) + 1)) atTop (𝓝 1) := by
    have h := P30.linear_limit (ContinuousLinearMap.id ℝ ℂ) v (by rw [det_id]; exact one_ne_zero) hv
    rw [det_id] at h
    simpa [hv] using h
  let D : ℕ → ℝ≥0∞ := fun N => limsup (fun k => S16.rectangleProfile f z k N i) atTop
  have hup : ∀ N : ℕ, D N ≤ H (N + 2) := fun N => by
    have e : ((N + 2 : ℕ) : ℝ) + 1 = (N : ℝ) + 3 := by push_cast; ring
    have ht1 : P1443.thin N < 1 := by unfold P1443.thin; rw [div_lt_one (by positivity)]; linarith
    have ht2 : P1443.thin N * ((N : ℝ) + 3) = (N : ℝ) + 5 / 2 := by unfold P1443.thin; field_simp
    simp only [H, e]
    rw [← (round_rect z hv (P1443.thin_pos N) (by positivity : (0 : ℝ) < (N : ℝ) + 3)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun m => ?_)
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    refine rect_le hc hf z hv0 (mul_pos hm (P1443.thin_pos N)) (mul_lt_of_lt_one_right hm ht1) (by positivity) ?_
    rw [mul_assoc, ht2]; exact mul_lt_mul_of_pos_left (by linarith) hm
  have hlo : ∀ N : ℕ, H N ≤ D (N + 1) := fun N => by
    have hc0 : 0 < ((N : ℝ) + 3 / 2) / ((N : ℝ) + 1) := by positivity
    have hc1 : 1 < ((N : ℝ) + 3 / 2) / ((N : ℝ) + 1) := by rw [one_lt_div (by positivity)]; linarith
    simp only [H]
    rw [← (round_rect z hv hc0 (by positivity : (0 : ℝ) < (N : ℝ) + 1)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun m => ?_)
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    refine le_rect hc hf z hv0 hm (lt_mul_of_one_lt_right hm hc1) (by positivity) ?_
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : (N : ℝ) + 1 ≠ 0)]
    refine mul_lt_mul_of_pos_left ?_ hm
    push_cast; linarith
  have hr : ∀ a b : ℕ, Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) + 1 + a) / ENNReal.ofReal ((N : ℝ) + 1 + b))
      atTop (𝓝 1) := fun a b => by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1 + a) / ((N : ℝ) + 1 + b)) atTop (𝓝 1) := by
      have h2 := ((tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) - b)).comp
        (tendsto_add_atTop_nat (1 + b))).const_add 1
      rw [add_zero] at h2
      refine h2.congr fun N => ?_
      have : (0 : ℝ) < (N : ℝ) + 1 + b := by positivity
      simp only [Function.comp_apply]
      push_cast
      field_simp
      ring
    have h3 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_one] at h3
    exact h3.congr fun N => ENNReal.ofReal_div_of_pos (by positivity)
  have hdiv : ∀ (a b : ℕ) (N : ℕ), H (N + a) / ENNReal.ofReal (((N + a : ℕ) : ℝ) + 1) *
      (ENNReal.ofReal ((N : ℝ) + 1 + a) / ENNReal.ofReal ((N : ℝ) + 1 + b)) =
        H (N + a) / ENNReal.ofReal ((N : ℝ) + 1 + b) := fun a b N => by
    have e : (((N + a : ℕ) : ℝ) + 1) = (N : ℝ) + 1 + a := by push_cast; ring
    rw [e, ← mul_div_assoc, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
  have hlim : ∀ a b : ℕ, Tendsto (fun N : ℕ => H (N + a) / ENNReal.ofReal ((N : ℝ) + 1 + b)) atTop (𝓝 1) :=
    fun a b => by
      have h := ENNReal.Tendsto.mul (hH.comp (tendsto_add_atTop_nat a)) (Or.inr ENNReal.one_ne_top)
        (hr a b) (Or.inl one_ne_zero)
      rw [mul_one] at h
      exact h.congr fun N => hdiv a b N
  have hD : Tendsto (fun N : ℕ => D N / ENNReal.ofReal ((N : ℝ) + 1)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim 0 1) (hlim 3 1) (fun N => ?_) fun N => ?_
    · have e : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 1 + (1 : ℕ) := by push_cast; ring
      change _ ≤ D (N + 1) / ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + 1)
      rw [e]; exact ENNReal.div_le_div_right (hlo N) _
    · have e : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 1 + (1 : ℕ) := by push_cast; ring
      change D (N + 1) / ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + 1) ≤ _
      rw [e]; exact ENNReal.div_le_div_right (hup (N + 1)) _
  rw [S16.directionalReader]
  change (limsup (fun N : ℕ => D N / ENNReal.ofReal ((N : ℝ) + 1)) atTop).toReal = 1
  rw [hD.limsup_eq, ENNReal.toReal_one]

/-! Budgets. -/

def ringC : ℝ := (3 / 5) ^ 2 / (Real.pi * (9 / 5) ^ 2)

theorem ringC_pos : 0 < ringC := by have := Real.pi_pos; unfold ringC; positivity

theorem round_ring (R : ℝ) (z : ℂ) {s : ℝ} (hs : 0 < s) : ENNReal.ofReal ringC ≤
    extremalLength (X := ST2.Sphere) roundArea (P542.ringFam (Homeomorph.refl _) R (P542.narrow z s)) := by
  have h0 : ringC = (3 / 5 * s) ^ 2 / (Real.pi * (9 / 5 * s) ^ 2) := by
    have := Real.pi_pos; unfold ringC; field_simp
  rw [h0]
  refine (le_EL_runs z (R := 9 / 5 * s) (d := 3 / 5 * s) (by positivity) (by positivity)).trans ?_
  rw [← EL_ptC]
  refine P30.extremalLength_anti _ fun γ hγ => ?_
  obtain ⟨p, hp, he⟩ := P542.of_ringFam hγ
  have hb := P542.through_bounds (r := P542.narrow z s) (by change 6 / 5 * s ≤ 9 / 5 * s; linarith) hp
  refine ⟨p, ⟨fun t => Metric.mem_closedBall.2 (hb.2.2 t).2, ?_⟩, ContinuousMap.ext fun t => (he t).symm⟩
  have h1 : dist (p ⟨0, by norm_num⟩) z = 6 / 5 * s := hb.1
  have h2 : dist (p ⟨1, by norm_num⟩) z = 9 / 5 * s := hb.2.1
  have h3 := dist_triangle_left (p ⟨1, by norm_num⟩) z (p ⟨0, by norm_num⟩)
  linarith

theorem planeBudgets (hf : IsRound f) : PlaneBudgets f := by
  refine P1440.planeBudgets_of_rings fun n => ⟨ringC / 2, half_pos ringC_pos, fun z s hz => ?_⟩
  refine P542.rings_of_lower (R := n) ringC_pos (fun q hq => ?_) z s hz
  obtain ⟨h1, z', s', k, hz', hk⟩ := hq
  change _ ≤ low f q
  rw [hf q ⟨n, h1⟩]
  refine ((round_ring n z' hz'.1).trans (P542.ring_le_test hz' hk)).trans ?_
  exact le_iSup (fun k => val (Homeomorph.refl _) q k) k

end CriticalFK.P1386
