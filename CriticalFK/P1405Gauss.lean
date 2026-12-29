import CriticalFK.P1428Main
import CriticalFK.P1299Limit

/-! The limit of the Gaussian lattice sums with its limit measure written out, and the shift of its
square-root coordinate. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1405
open P1428

/-- `P1298.Gap3` with its limit measure written out (the proof is the one of `P1428.Gap3_of`). -/
theorem lattice_limit (ι : Type) [Fintype ι] (D k : ℕ) (M : (Fin D → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (C : (ι → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (hC : ∀ e, C e ∈ LinearMap.range M) :
    ∃ (r : ℕ) (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (A : (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ)),
      Function.Injective L ∧
      ∀ (P : ℕ → ℝ) (o : ℕ → Fin k → ℤ) (y : Fin k → ℝ)
        (F : ℕ → (ι → ℤ) → (Fin D → ℤ) → ℝ) (F₀ : (ι → ℝ) × (Fin D → ℝ) → ℝ) (B : ℝ),
        (∀ j, 1 < P j) → Tendsto P atTop atTop → (∀ j, o j ∈ LinearMap.range M) →
        Tendsto (fun j i => (o j i : ℝ) / P j) atTop (𝓝 y) → Continuous F₀ →
        (∀ j e Y, |F j e Y| ≤ B) →
        (∀ (e : ℕ → ι → ℤ) (Y : ℕ → Fin D → ℤ) (u : (ι → ℝ) × (Fin D → ℝ)),
          Tendsto (fun j i => (e j i : ℝ) / Real.sqrt (P j)) atTop (𝓝 u.1) →
          Tendsto (fun j i => (Y j i : ℝ) / P j) atTop (𝓝 u.2) →
          Tendsto (fun j => F j (e j) (Y j)) atTop (𝓝 (F₀ u))) →
        Tendsto (fun j => (P j ^ Module.finrank ℤ (LinearMap.ker M))⁻¹ *
          (Real.sqrt (P j) ^ Fintype.card ι)⁻¹ *
          ∑' e : ι → ℤ, ∑' Y : Fin D → ℤ, if M Y + C e = o j then
            Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P j)) *
              Real.exp (-(∑ i, ((Y i : ℝ) / P j) ^ 2) / 2) * F j e Y else 0) atTop
          (𝓝 (∫ u, F₀ u ∂nu ι L (A y))) := by
  have hsplit := splitting M
  generalize Module.finrank ℤ (LinearMap.ker M) = r at hsplit ⊢
  obtain ⟨A, L, s, b, hL, hb, hbL, hsA, hfib⟩ := hsplit
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  refine ⟨r, L, A, hL, ?_⟩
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


theorem gs_shift {ι : Type} [Fintype ι] (x h : ι → ℝ) :
    gs (x + h) = gs x * P1299.stdRatio h x := by
  unfold gs P1299.stdRatio
  rw [← Real.exp_add]
  congr 1
  rw [← sub_eq_zero]
  simp only [Finset.sum_div, ← Finset.sum_neg_distrib, neg_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Pi.add_apply]
  exact Finset.sum_eq_zero fun i _ => by ring

/-- The square-root coordinate of the limit is a standard Gaussian, independent of the others. -/
theorem nu_shift {ι : Type} [Fintype ι] {r D : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ))
    (a : Fin D → ℝ) (h : ι → ℝ) {φ : (ι → ℝ) × (Fin D → ℝ) → ℝ} (hφ : Continuous φ) :
    ∫ u, φ u ∂nu ι L a = ∫ u, φ (u.1 + h, u.2) * P1299.stdRatio h u.1 ∂nu ι L a := by
  have hr : Continuous fun x : ι → ℝ => P1299.stdRatio h x := by
    unfold P1299.stdRatio; fun_prop
  rw [nu_integral L a hφ, nu_integral L a (f := fun u => φ (u.1 + h, u.2) * P1299.stdRatio h u.1)
    ((hφ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).mul
      (hr.comp continuous_fst))]
  have hv : (volume : Measure ((ι → ℝ) × (Fin r → ℝ))).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← integral_add_right_eq_self (μ := (volume : Measure ((ι → ℝ) × (Fin r → ℝ)))) _
      ((h, 0) : (ι → ℝ) × (Fin r → ℝ))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [gs_shift]; ring

end CriticalFK.P1405
