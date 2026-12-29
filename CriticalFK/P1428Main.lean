import CriticalFK.P1428Analysis

/-! P1428: `P1298.Gap3`, Gaussian lattice sums on moving fibres with the scales √P and P. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1428

section Limit
variable {ι : Type} [Fintype ι] {r D : ℕ}

/-- The limit measure over the base point `a`. -/
def nu (ι : Type) [Fintype ι] (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (a : Fin D → ℝ) :
    Measure ((ι → ℝ) × (Fin D → ℝ)) :=
  ((volume : Measure ((ι → ℝ) × (Fin r → ℝ))).withDensity
    (fun z => ENNReal.ofReal (gs z.1 * gs (a + L z.2)))).map (fun z => (z.1, a + L z.2))

omit [Fintype ι] in
theorem nu_map_cont (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (a : Fin D → ℝ) :
    Continuous (fun z : (ι → ℝ) × (Fin r → ℝ) => (z.1, a + L z.2)) := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  fun_prop

theorem dens_cont (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (a : Fin D → ℝ) :
    Continuous (fun z : (ι → ℝ) × (Fin r → ℝ) => gs z.1 * gs (a + L z.2)) :=
  (gs_cont.comp continuous_fst).mul (gs_cont.comp (continuous_snd.comp (nu_map_cont L a)))

theorem nu_integral (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (a : Fin D → ℝ)
    {f : (ι → ℝ) × (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂nu ι L a = ∫ z : (ι → ℝ) × (Fin r → ℝ),
      gs z.1 * gs (a + L z.2) * f (z.1, a + L z.2) := by
  rw [nu, integral_map (nu_map_cont L a).measurable.aemeasurable
      hf.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (dens_cont L a).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_pos (gs_pos _) (gs_pos _)).le, smul_eq_mul]

theorem nu_finite (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (hL : Function.Injective L)
    (a : Fin D → ℝ) : IsFiniteMeasure (nu ι L a) := by
  obtain ⟨_, h⟩ := (dct (ι := ι) L hL (K := ‖a‖) (B := 1) (norm_nonneg _)
    (u := fun _ z => z.1) (t := fun _ z => z.2) (a := fun _ _ => a) (H := fun _ _ => 1)
    (H₀ := fun _ => 1) (a₀ := a) (fun _ => measurable_fst) (fun _ => measurable_snd)
    (fun _ => measurable_const) (fun _ => measurable_const) (by simp) (by simp)
    (Eventually.of_forall fun _ z => by nlinarith [norm_nonneg a, norm_nonneg z.1])
    (by simp) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)).1.exists
  simp only [mul_one] at h
  have := isFiniteMeasure_withDensity_ofReal h.2
  unfold nu; infer_instance

theorem nu_ne (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (a : Fin D → ℝ) :
    nu ι L a univ ≠ 0 := by
  rw [nu, Measure.map_apply (nu_map_cont L a).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ((lintegral_pos_iff_support (dens_cont L a).measurable.ennreal_ofReal).2 ?_).ne'
  have : Function.support (fun z : (ι → ℝ) × (Fin r → ℝ) =>
      ENNReal.ofReal (gs z.1 * gs (a + L z.2))) = univ :=
    eq_univ_of_forall fun z => (ENNReal.ofReal_pos.2 (mul_pos (gs_pos _) (gs_pos _))).ne'
  rw [this]; exact isOpen_univ.measure_pos _ univ_nonempty

theorem nu_limit (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (hL : Function.Injective L)
    {a : ℕ → Fin D → ℝ} {a₀ : Fin D → ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    S03.WeakLimit (fun j => nu ι L (a j)) (nu ι L a₀) := by
  refine ⟨fun j => nu_finite L hL _, nu_finite L hL _, fun f => ?_⟩
  simp only [nu_integral L _ f.continuous]
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  refine (dct (ι := ι) L hL (K := ‖a₀‖ + 1) (B := ‖f‖) (by positivity)
    (u := fun _ z => z.1) (t := fun _ z => z.2) (a := fun j _ => a j)
    (H := fun j z => f (z.1, a j + L z.2)) (H₀ := fun z => f (z.1, a₀ + L z.2)) (a₀ := a₀)
    (fun _ => measurable_fst) (fun _ => measurable_snd)
    (fun _ => measurable_const) (fun j => (f.continuous.comp (nu_map_cont L _)).measurable)
    (by simp) (by simp) ?_ (fun j z => f.norm_coe_le_norm _)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (fun _ => ha) (fun z => ?_)).2
  · filter_upwards [ha.norm.eventually (gt_mem_nhds (lt_add_one _))] with j hj z
    nlinarith [norm_nonneg a₀, norm_nonneg z.1]
  · exact (f.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (ha.add tendsto_const_nhds))

end Limit

theorem gs_scaled {ι : Type*} [Fintype ι] {P : ℝ} (hP : 0 < P) (e : ι → ℤ) :
    gs ((Real.sqrt P)⁻¹ • ic e) = Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P)) := by
  unfold gs
  congr 1
  have : ∀ i, ((Real.sqrt P)⁻¹ • ic e) i ^ 2 = (e i : ℝ) ^ 2 / P := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, ic]
    rw [mul_pow, inv_pow, Real.sq_sqrt hP.le]; ring
  simp only [this, ← Finset.sum_div]
  field_simp

theorem Gap3_of : CriticalFK.P1298.Gap3 := by
  intro ι _ D k M C hC
  have hsplit := splitting M
  generalize Module.finrank ℤ (LinearMap.ker M) = r at hsplit ⊢
  obtain ⟨A, L, s, b, hL, hb, hbL, hsA, hfib⟩ := hsplit
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  refine ⟨fun y => nu ι L (A y), fun y => nu_ne L _, fun y y₀ hy =>
    nu_limit L hL ((hAc.tendsto _).comp hy), ?_⟩
  intro P o y F F₀ B hP1 hP ho hy hF₀ hB hF
  have hP0 : ∀ j, 0 < P j := fun j => zero_lt_one.trans (hP1 j)
  have hQ0 : ∀ j, 0 < Real.sqrt (P j) := fun j => Real.sqrt_pos.2 (hP0 j)
  have hQ : Tendsto (fun j => Real.sqrt (P j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hP
  have hQi : Tendsto (fun j => (Real.sqrt (P j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hQ
  -- the real map ε ↦ A (C ε)
  let T : (ι → ℝ) →ₗ[ℝ] (Fin D → ℝ) := A ∘ₗ ext (icL _ ∘ₗ C)
  have hT : ∀ e : ι → ℤ, T (ic e) = A (ic (C e)) := fun e =>
    congrArg A (ext_ic (icL _ ∘ₗ C) e)
  let Tc : (ι → ℝ) →L[ℝ] (Fin D → ℝ) := LinearMap.toContinuousLinearMap T
  have hTc : ∀ x, Tc x = T x := fun _ => rfl
  let sol : ℕ → (ι → ℤ) → (Fin r → ℤ) → (Fin D → ℤ) := fun j e n => s (o j - C e) + b n
  let u : ℕ → (ι → ℝ) × (Fin r → ℝ) → ι → ℝ := fun j z => cor (Real.sqrt (P j)) z.1
  let t : ℕ → (ι → ℝ) × (Fin r → ℝ) → Fin r → ℝ := fun j z => cor (P j) z.2
  let a : ℕ → (ι → ℝ) × (Fin r → ℝ) → Fin D → ℝ := fun j z =>
    A ((P j)⁻¹ • ic (o j)) - (Real.sqrt (P j))⁻¹ • Tc (u j z)
  let H : ℕ → (ι → ℝ) × (Fin r → ℝ) → ℝ := fun j z =>
    F j (cel (Real.sqrt (P j)) z.1) (sol j (cel (Real.sqrt (P j)) z.1) (cel (P j) z.2))
  have hoy : Tendsto (fun j => (P j)⁻¹ • ic (o j)) atTop (𝓝 y) := by
    refine hy.congr fun j => ?_
    funext i; simp [ic, div_eq_inv_mul]
  have hAo : Tendsto (fun j => A ((P j)⁻¹ • ic (o j))) atTop (𝓝 (A y)) :=
    (hAc.tendsto _).comp hoy
  have mem : ∀ j e, o j - C e ∈ LinearMap.range M := fun j e => sub_mem (ho j) (hC e)
  -- the scaled solution
  have hsol : ∀ j e n, (P j)⁻¹ • ic (sol j e n) =
      A ((P j)⁻¹ • ic (o j)) - (Real.sqrt (P j))⁻¹ • Tc ((Real.sqrt (P j))⁻¹ • ic e) +
        L ((P j)⁻¹ • ic n) := by
    intro j e n
    have h1 : ic (o j - C e) = ic (o j) - ic (C e) := (icL _).map_sub _ _
    have h2 : (Real.sqrt (P j))⁻¹ * (Real.sqrt (P j))⁻¹ = (P j)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hP0 j).le]
    rw [ic_add, hsA _ (mem j e), hbL, h1, map_sub, map_smul, map_smul, map_smul, smul_smul, h2,
      hTc, hT, smul_add, smul_sub]
  have hnode : ∀ j z, (P j)⁻¹ • ic (sol j (cel (Real.sqrt (P j)) z.1) (cel (P j) z.2)) =
      a j z + L (t j z) := fun j z => hsol j _ _
  have lu : ∀ z, Tendsto (fun j => u j z) atTop (𝓝 z.1) := fun z => cor_tendsto hQ z.1
  have lt : ∀ z, Tendsto (fun j => t j z) atTop (𝓝 z.2) := fun z => cor_tendsto hP z.2
  have la : ∀ z, Tendsto (fun j => a j z) atTop (𝓝 (A y)) := fun z => by
    have h := hAo.sub (hQi.smul ((Tc.continuous.tendsto _).comp (lu z)))
    rw [zero_smul, sub_zero] at h
    exact h
  have mu : ∀ j, Measurable (u j) := fun j => (cor_meas _).comp measurable_fst
  have near : ∀ {κ : Type} [Fintype κ] {Q : ℝ}, 1 ≤ Q → ∀ x : κ → ℝ, ‖x - cor Q x‖ ≤ 1 :=
    fun {κ} _ {Q} hq x => (cor_dist (by linarith) x).trans ((div_le_one (by linarith)).2 hq)
  have hQ1 : ∀ j, 1 ≤ Real.sqrt (P j) := fun j => Real.one_le_sqrt.2 (hP1 j).le
  obtain ⟨hint, hlim⟩ := dct (ι := ι) L hL (K := ‖A y‖ + 1 + ‖Tc‖) (B := B) (by positivity)
    (u := u) (t := t) (a := a) (H := H) (H₀ := fun z => F₀ (z.1, A y + L z.2)) (a₀ := A y)
    mu (fun j => (cor_meas _).comp measurable_snd)
    (fun j => measurable_const.sub
      ((Tc.continuous.measurable.comp (mu j)).const_smul (Real.sqrt (P j))⁻¹))
    (fun j => (Measurable.of_discrete (f := fun p : (ι → ℤ) × (Fin r → ℤ) =>
      F j p.1 (sol j p.1 p.2))).comp (((cel_meas _).comp measurable_fst).prodMk
        ((cel_meas _).comp measurable_snd)))
    (Eventually.of_forall fun j z => near (hQ1 j) z.1)
    (Eventually.of_forall fun j z => near (hP1 j).le z.2)
    (by
      filter_upwards [hAo.norm.eventually (gt_mem_nhds (lt_add_one _))] with j hj z
      have h1 : ‖(Real.sqrt (P j))⁻¹ • Tc (u j z)‖ ≤ ‖Tc‖ * ‖u j z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hQ0 j))]
        calc _ ≤ 1 * ‖Tc (u j z)‖ := by gcongr; exact inv_le_one_of_one_le₀ (hQ1 j)
          _ ≤ _ := by rw [one_mul]; exact Tc.le_opNorm _
      have h2 : ‖a j z‖ ≤ ‖A ((P j)⁻¹ • ic (o j))‖ + ‖(Real.sqrt (P j))⁻¹ • Tc (u j z)‖ :=
        norm_sub_le _ _
      have h3 := mul_nonneg (norm_nonneg (A y)) (norm_nonneg (u j z))
      nlinarith [norm_nonneg Tc, norm_nonneg (u j z)])
    (fun j z => hB _ _ _) lu lt la
    (fun z => by
      refine hF _ _ (z.1, A y + L z.2) ((lu z).congr fun j => ?_) ?_
      · funext i; simp [u, cor, ic, div_eq_inv_mul]
      · refine ((la z).add ((hLc.tendsto _).comp (lt z))).congr fun j => ?_
        refine (hnode j z).symm.trans ?_
        funext i; simp [ic, div_eq_inv_mul])
  rw [nu_integral L _ hF₀]
  refine hlim.congr' ?_
  filter_upwards [hint] with j hj
  -- the summand after solving for Y
  let W : (ι → ℤ) → (Fin D → ℤ) → ℝ := fun e Y =>
    Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P j)) *
      Real.exp (-(∑ i, ((Y i : ℝ) / P j) ^ 2) / 2) * F j e Y
  have hW : ∀ z, gs (u j z) * gs (a j z + L (t j z)) * H j z =
      W (cel (Real.sqrt (P j)) z.1)
        (sol j (cel (Real.sqrt (P j)) z.1) (cel (P j) z.2)) := by
    intro z
    rw [← hnode]
    have h1 : gs (u j z) = _ := gs_scaled (hP0 j) (cel (Real.sqrt (P j)) z.1)
    rw [h1]
    simp only [W, H, gs, Pi.smul_apply, smul_eq_mul, ic, div_eq_inv_mul]
  simp only [hW] at hj ⊢
  rw [cell_sum (hQ0 j) (hP0 j) (F := fun e n => W e (sol j e n)) hj, Fintype.card_fin]
  have hin : ∀ e, ∑' n, W e (sol j e n) =
      ∑' Y : Fin D → ℤ, if M Y + C e = o j then W e Y else 0 := by
    intro e
    have hi : Function.Injective (sol j e) := fun n n' h => hb (add_left_cancel h)
    have key : ∀ Y, M Y + C e = o j ↔ ∃ n, sol j e n = Y := fun Y => by
      rw [← eq_sub_iff_add_eq]; exact hfib _ (mem j e) Y
    rw [← hi.tsum_eq (f := fun Y => if M Y + C e = o j then W e Y else 0)]
    · refine tsum_congr fun n => ?_
      rw [ite_eq_left ((key _).2 ⟨n, rfl⟩)]
    · intro Y hY
      by_contra hn
      exact hY (ite_eq_right fun h => hn ((key Y).1 h))
  simp only [hin]
  rw [inv_pow, inv_pow, mul_comm (Real.sqrt (P j) ^ Fintype.card ι)⁻¹]

end CriticalFK.P1428
