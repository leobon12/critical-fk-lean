import CriticalFK.P851Bnd
import CriticalFK.P851Comp

/-! P851: the limit along an ultrafilter on which the constant converges; the two inequalities between the measures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 P604

/-- What `Gap8` assumes, for one `l`. -/
structure Dat (l : ℝ) (κ : ℝ → ℝ) (Λ : ℝ → Measure PField) : Prop where
  hl : 0 < l
  tails : Tails
  meas : ∀ γ, S04.Subcritical γ ∨ γ = 2 → AEMeasurable (below γ l) polarLaw
  conv : ∀ ψ : Test pWin, ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)),
      TendstoInMeasure PP (fun γ x => bl γ l (x, M) ψ) (𝓝[<] (2 : ℝ)) fun x => bl 2 l (x, M) ψ
  eq : ∀ γ, S04.Subcritical γ → 0 < κ γ ∧ Λ γ = ENNReal.ofReal (κ γ) • belowLaw γ l
  cyl : CylLimit Λ
  area : AreaLaw l (Λ 2)

variable {l m K : ℝ} {κ : ℝ → ℝ} {Λ : ℝ → Measure PField} {n : ℕ} {φ : Fin n → Test pWin} {f : (Fin n → ℝ) → ℝ} {s V : ℝ}

namespace Dat

theorem limJ (D : Dat l κ Λ) (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    Tendsto (fun γ => Jb γ l m φ f) (𝓝[<] (2 : ℝ)) (𝓝 (J2 l m φ f)) :=
  lim_J D.tails.1 (fun γ h => D.meas γ (Or.inl h)) D.conv hf h01 m

theorem limL (D : Dat l κ Λ) (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hV : 0 < V) :
    Tendsto (fun γ => ENNReal.ofReal (κ γ) * ∫⁻ h, fg γ φ f (pl s V) h ∂belowLaw γ l) (𝓝[<] (2 : ℝ)) (𝓝 (∫⁻ h, fg 2 φ f (pl s V) h ∂Λ 2)) := by
  refine (D.cyl n φ f (pl s V) hf h01 (pl_cont s V) (pl_mem s V) (pl_comp hs hV) (pl_pos hs hV)).congr' ?_
  filter_upwards [sub_ev] with γ hγ
  rw [(D.eq γ hγ).2, lintegral_smul_measure]
  rfl

theorem fin_area (D : Dat l κ Λ) (hs : 0 < s) (hV : 0 < V) (h : s ≤ 4 * V) : ∫⁻ k, ENNReal.ofReal (pl s V (mass 2 k).toReal) ∂Λ 2 ≠ ⊤ :=
  ((area_up hs hV h D.area).trans_lt ENNReal.ofReal_lt_top).ne

theorem one_area : ∫⁻ h, fg 2 (Fin.elim0 : Fin 0 → Test pWin) (fun _ => 1) (pl s V) h ∂Λ 2 = ∫⁻ k, ENNReal.ofReal (pl s V (mass 2 k).toReal) ∂Λ 2 := by
  unfold fg; simp only [one_mul]

/-- The constants stay bounded. -/
theorem bdd (D : Dat l κ Λ) : ∃ B : ℝ, ∀ᶠ γ in 𝓝[<] (2 : ℝ), κ γ ∈ Icc 0 B := by
  obtain ⟨s, A, hs, hs1, hA, hp⟩ := plateau D.tails D.hl (ε := 1 / 4) (by norm_num)
  set V := max 1 (A * Real.exp (2 * 1)) with hVd
  have hV1 : 1 ≤ V := le_max_left _ _
  have hV : 0 < V := one_pos.trans_le hV1
  have c1 : Continuous fun _ : Fin 0 → ℝ => (1 : ℝ) := continuous_const
  have c2 : ∀ x : Fin 0 → ℝ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hN := D.fin_area hs hV (by linarith)
  have L1 := D.limL (φ := (Fin.elim0 : Fin 0 → Test pWin)) c1 c2 hs hV
  rw [one_area] at L1
  set N := ∫⁻ k, ENNReal.ofReal (pl s V (mass 2 k).toReal) ∂Λ 2 with hNd
  have L2 := D.limJ (φ := (Fin.elim0 : Fin 0 → Test pWin)) c1 c2 1
  rw [J2_one] at L2
  have e1 := L1.eventually (Iic_mem_nhds (ENNReal.lt_add_right hN one_ne_zero))
  have e2 := L2.eventually (Ici_mem_nhds (a := ENNReal.ofReal (3 / 4)) ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)))
  refine ⟨2 * (N + 1).toReal, ?_⟩
  filter_upwards [e1, e2, hp, sub_ev] with γ h1 h2 h3 hγ
  have hk := (D.eq γ hγ).1
  refine ⟨hk.le, ?_⟩
  have h4 := low_below (φ := (Fin.elim0 : Fin 0 → Test pWin)) hγ (D.meas γ (Or.inl hγ)) c1 c2 (pl_cont s V) (m := 1) zero_le_one
    fun M h0 h1 => h3 M V h0 (le_trans (by gcongr) (le_max_right 1 _))
  have h5 : ENNReal.ofReal (κ γ) * ENNReal.ofReal (3 / 4) ≤ N + 1 + ENNReal.ofReal (κ γ) * ENNReal.ofReal (1 / 4) := by
    calc _ ≤ ENNReal.ofReal (κ γ) * _ := mul_le_mul_right (h2.trans h4) _
      _ = _ := by rw [mul_add, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hN, ENNReal.one_ne_top⟩), ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  linarith

/-- A limit point of the constants. -/
theorem exists_K (D : Dat l κ Λ) : ∃ (U : Filter ℝ) (K : ℝ), U.NeBot ∧ U ≤ 𝓝[<] (2 : ℝ) ∧ 0 ≤ K ∧ Tendsto κ U (𝓝 K) := by
  obtain ⟨B, hB⟩ := D.bdd
  let U := Ultrafilter.of (𝓝[<] (2 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[<] (2 : ℝ) := Ultrafilter.of_le _
  obtain ⟨K, h1, h2⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map κ) (le_principal_iff.2 (hU hB))
  exact ⟨U, K, U.neBot, hU, h1.1, h2⟩

/-- **Upper bound at 2.** -/
theorem up (D : Dat l κ Λ) {U : Filter ℝ} [U.NeBot] (hU : U ≤ 𝓝[<] (2 : ℝ)) (hK : Tendsto κ U (𝓝 K)) :
    ∃ q C : ℝ, 0 < q ∧ 0 < C ∧ ∀ (n : ℕ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (s V m : ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      0 < s → 0 < V → 0 ≤ m → ∫⁻ h, fg 2 φ f (pl s V) h ∂Λ 2 ≤
        ENNReal.ofReal K * (J2 l m φ f + ENNReal.ofReal (C * (2 * V) ^ q * (Real.exp (-(q * 2 * m)) / (q * 2)))) := by
  obtain ⟨-, q, C, hq, hC, h2⟩ := D.tails.2 l D.hl
  refine ⟨q, C, hq, hC, fun n φ f s V m hf h01 hs hV hm => ?_⟩
  have g2 : Tendsto (fun γ : ℝ => γ) U (𝓝 2) := hU.trans nhdsWithin_le_nhds
  have t1 : Tendsto (fun γ => C * (2 * V) ^ q * (Real.exp (-(q * γ * m)) / (q * γ))) U (𝓝 (C * (2 * V) ^ q * (Real.exp (-(q * 2 * m)) / (q * 2)))) :=
    (((Real.continuous_exp.tendsto _).comp ((g2.const_mul q).mul_const m).neg).div (g2.const_mul q) (by positivity)).const_mul _
  have t2 := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hK) (Or.inr ?_) (((D.limJ (φ := φ) hf h01 m).mono_left hU).add (ENNReal.tendsto_ofReal t1))
    (Or.inr ENNReal.ofReal_ne_top)
  · refine le_of_tendsto_of_tendsto ((D.limL hf h01 hs hV).mono_left hU) t2 ?_
    filter_upwards [hU h2, hU sub_ev] with γ h3 hγ
    exact mul_le_mul_right (up_below hγ (D.meas γ (Or.inl hγ)) hf h01 (pl_cont s V) (pl_mem s V) (V := 2 * V) (by linarith) hq hC
      (fun v hv => ⟨(half_pos hs).trans (pl_supp hs hV hv).1, (pl_supp hs hV hv).2.le⟩) (fun M hM => h3 M (2 * V) hM (by linarith)) hm) _
  · refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
    refine ((lintegral_mono (g := fun _ => 1) fun M => ?_).trans_lt (by simp)).ne
    exact (lintegral_mono (g := fun _ => 1) fun x => tst_le h01 _).trans (by simp)

/-- **Lower bound at 2.** -/
theorem low (D : Dat l κ Λ) {U : Filter ℝ} [U.NeBot] (hU : U ≤ 𝓝[<] (2 : ℝ)) (hK : Tendsto κ U (𝓝 K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s A : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < A ∧ ∀ (n : ℕ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (V m : ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      0 ≤ m → A * Real.exp (2 * m) ≤ V →
      ENNReal.ofReal K * J2 l m φ f ≤ ∫⁻ h, fg 2 φ f (pl s V) h ∂Λ 2 + ENNReal.ofReal K * (ENNReal.ofReal m * ENNReal.ofReal ε) := by
  obtain ⟨s, A, hs, hs1, hA, hp⟩ := plateau D.tails D.hl hε
  refine ⟨s, A, hs, hs1, hA, fun n φ f V m hf h01 hm hV => ?_⟩
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have fin : J2 l m φ f ≠ ⊤ := by
    refine ((lintegral_mono (g := fun _ => 1) fun M => ?_).trans_lt (by simp)).ne
    exact (lintegral_mono (g := fun _ => 1) fun x => tst_le h01 _).trans (by simp)
  have k1 := ENNReal.tendsto_ofReal hK
  have t1 := ENNReal.Tendsto.mul k1 (Or.inr fin) ((D.limJ (φ := φ) hf h01 m).mono_left hU) (Or.inr ENNReal.ofReal_ne_top)
  have t2 := ((D.limL (φ := φ) hf h01 hs hV0).mono_left hU).add
    (ENNReal.Tendsto.mul_const (b := ENNReal.ofReal m * ENNReal.ofReal ε) k1 (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [hU hp, hU sub_ev] with γ h3 hγ
  rw [← mul_add]
  exact mul_le_mul_right (low_below hγ (D.meas γ (Or.inl hγ)) hf h01 (pl_cont s V) hm fun M h0 h1 => h3 M V h0 (le_trans (by gcongr) hV)) _

theorem slope {a b c t0 : ℝ} (h : ∀ t, t0 ≤ t → a * t ≤ b * t + c) : a ≤ b := by
  by_contra hn
  have hd : 0 < a - b := by linarith [not_le.1 hn]
  have h1 := h (max t0 (c / (a - b) + 1)) (le_max_left _ _)
  have h2 : (a - b) * (c / (a - b) + 1) ≤ (a - b) * max t0 (c / (a - b) + 1) := by gcongr; exact le_max_right _ _
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at h2
  linarith

/-- **The constant.** -/
theorem const (D : Dat l κ Λ) {U : Filter ℝ} [U.NeBot] (hU : U ≤ 𝓝[<] (2 : ℝ)) (h0 : 0 ≤ K) (hK : Tendsto κ U (𝓝 K)) : K = 2 * l ^ 2 := by
  have c1 : Continuous fun _ : Fin 0 → ℝ => (1 : ℝ) := continuous_const
  have c2 : ∀ x : Fin 0 → ℝ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  apply le_antisymm
  · -- the lower bound at 2
    have h1 : ∀ ε : ℝ, 0 < ε → ε < 1 → K * (1 - ε) ≤ 2 * l ^ 2 := fun ε hε hε1 => by
      obtain ⟨s, A, hs, hs1, hA, h⟩ := D.low hU hK hε
      refine slope (t0 := max 0 (-(Real.log A) / 2)) (c := l ^ 2 * (Real.log A + Real.log (4 / s))) fun t ht => ?_
      have t1 : 0 ≤ t := (le_max_left _ _).trans ht
      have t2 : 0 ≤ Real.log A + 2 * t := by have := (le_max_right _ _).trans ht; linarith
      have lV : Real.log (A * Real.exp (2 * t)) = Real.log A + 2 * t := by rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
      have pV : 0 < A * Real.exp (2 * t) := by positivity
      have V1 : 1 ≤ A * Real.exp (2 * t) := (Real.log_nonneg_iff pV).1 (by rw [lV]; exact t2)
      have h2 := h 0 Fin.elim0 (fun _ => 1) (A * Real.exp (2 * t)) t c1 c2 t1 le_rfl
      rw [one_area, J2_one] at h2
      have h3 := h2.trans (add_le_add_left (area_up hs pV (by linarith) D.area) _)
      have p1 : 0 ≤ Real.log (4 * (A * Real.exp (2 * t)) / s) := Real.log_nonneg ((one_le_div hs).2 (by linarith))
      rw [← ENNReal.ofReal_mul t1, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      have e : Real.log (4 * (A * Real.exp (2 * t)) / s) = Real.log (4 / s) + (Real.log A + 2 * t) := by
        rw [← lV, ← Real.log_mul (by positivity) pV.ne']; congr 1; ring
      rw [e] at h3
      linarith
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h2 := h1 (min (1 / 2) (η / (K + 1))) (lt_min (by norm_num) (by positivity)) ((min_le_left _ _).trans_lt (by norm_num))
    have h3 : K * min (1 / 2) (η / (K + 1)) ≤ η := by
      calc _ ≤ K * (η / (K + 1)) := by gcongr; exact min_le_right _ _
        _ = η * (K / (K + 1)) := by ring
        _ ≤ η * 1 := by gcongr; exact (div_le_one (by linarith)).2 (by linarith)
        _ = η := mul_one _
    linarith
  · -- the upper bound at 2
    obtain ⟨q, C, hq, hC, h⟩ := D.up hU hK
    refine slope (t0 := 0) (c := K * (C * 2 ^ q / (q * 2)) + l ^ 2 * l ^ 2) fun t ht => ?_
    have V1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have h2 := h 0 Fin.elim0 (fun _ => 1) 1 (Real.exp (2 * t)) t c1 c2 one_pos (Real.exp_pos _) ht
    rw [one_area, J2_one] at h2
    have h3 := (area_low one_pos le_rfl V1 D.area).trans h2
    have e : C * (2 * Real.exp (2 * t)) ^ q * (Real.exp (-(q * 2 * t)) / (q * 2)) = C * 2 ^ q / (q * 2) := by
      rw [Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      have : Real.exp (2 * t * q) * Real.exp (-(q * 2 * t)) = 1 := by rw [← Real.exp_add, show 2 * t * q + -(q * 2 * t) = 0 by ring, Real.exp_zero]
      calc _ = C * 2 ^ q / (q * 2) * (Real.exp (2 * t * q) * Real.exp (-(q * 2 * t))) := by ring
        _ = _ := by rw [this, mul_one]
    rw [e, Real.log_exp, ← ENNReal.ofReal_add ht (by positivity), ← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith

end Dat
end CriticalFK.P851
