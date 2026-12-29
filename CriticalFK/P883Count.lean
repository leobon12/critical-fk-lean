import CriticalFK.P882
import CriticalFK.P966Words
import CriticalFK.P310Main
import CriticalFK.P322Density

/-! P883: the normalizer of one positive count is asymptotic to a constant times its scale, and the
exact change of the first stage of the sampler with the size. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P883
open I01

/-- Total weight of one count as a real number. -/
def total (τ : ℝ) : ℝ := (P966.countTotal τ).toReal

/-- The limiting density of one count, in the coordinates of P310. -/
def countDensity (t : Fin 1 → ℝ) : ℝ := if 0 < t 0 then S13.gaussian (fun _ => 1) 1 t else 0

def countLimit : ℝ := ∫ t, countDensity t

theorem total_pos {τ : ℝ} (h : 0 < τ) : 0 < total τ :=
  ENNReal.toReal_pos (P966.total_pos h) (P966.total_top h)

def cellTerm (τ : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  if 0 < k 0 then S13.gaussian (fun _ => 1) 1 (fun i => (k i : ℝ) / τ) else 0

theorem total_eq (τ : ℝ) : total τ = ∑' k : Fin 1 → ℤ, cellTerm τ k := by
  let e : ℕ → Fin 1 → ℤ := fun n _ => n
  have he : Function.Injective e := fun m n h => by simpa [e] using congrFun h 0
  have hs : Function.support (cellTerm τ) ⊆ range e := by
    intro k hk
    have h0 : 0 < k 0 := by
      by_contra h
      exact hk (ite_eq_right h)
    refine ⟨(k 0).toNat, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg h0.le
  rw [← he.tsum_eq hs, total, P966.countTotal, ENNReal.tsum_toReal_eq fun n => by
    unfold S13.positiveCountMass; split_ifs <;> simp]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [S13.positiveCountMass, cellTerm, e, hn]
  · have h1 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [S13.positiveCountMass, ite_eq_right hn, ENNReal.toReal_ofReal (Real.exp_pos _).le, cellTerm,
      ite_eq_left (show 0 < e n 0 from h1)]
    simp [S13.gaussian, e]

theorem total_tendsto {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun j => (τ j)⁻¹ * total (τ j)) atTop (𝓝 countLimit) := by
  obtain ⟨p1, p2, p3⟩ := P310.corner_props (r := 1) hτ
  obtain ⟨G, hG, hle⟩ := P310.majorant (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    Function.injective_id (a := fun _ => 0) (m := fun _ _ => 1) (σ := fun _ => 1) (a₀ := 0)
    (m₀ := fun _ => 1) (σ₀ := 1) one_pos tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  have hm : ∀ j, AEStronglyMeasurable (fun t : Fin 1 → ℝ => cellTerm (τ j) (P310.cell (τ j) t))
      volume := fun j => ((Measurable.of_discrete (f := cellTerm (τ j))).comp
        (P310.measurable_cell (τ j))).aestronglyMeasurable
  have hb : ∀ᶠ j in atTop, ∀ t, ‖cellTerm (τ j) (P310.cell (τ j) t)‖ ≤ G t := by
    filter_upwards [hle, p2] with j h1 h2 t
    have h3 := h1 t _ (h2 t)
    rw [LinearMap.id_apply, zero_add] at h3
    have h4 := (P310.gaussian_pos (fun _ => 1) 1 (P310.corner (τ j) t)).le
    unfold cellTerm
    split_ifs
    · rw [Real.norm_eq_abs]; exact (abs_of_nonneg h4).trans_le h3
    · rw [norm_zero]; exact h4.trans h3
  have ht : Tendsto (fun j => ∫ t, cellTerm (τ j) (P310.cell (τ j) t)) atTop (𝓝 countLimit) := by
    refine tendsto_integral_filter_of_dominated_convergence G (Eventually.of_forall hm)
      (hb.mono fun j hj => ae_of_all _ hj) hG (ae_of_all _ fun t => ?_)
    by_cases h0 : 0 < t 0
    · rw [countDensity, ite_eq_left h0]
      refine (P310.gaussian_tendsto one_pos tendsto_const_nhds tendsto_const_nhds (p3 t)).congr' ?_
      filter_upwards [hτ.eventually_ge_atTop (1 / t 0)] with j hj
      have : 0 < P310.cell (τ j) t 0 := by
        refine Int.floor_pos.2 ?_
        rwa [div_le_iff₀ h0] at hj
      rw [cellTerm, ite_eq_left this]; rfl
    · rw [countDensity, ite_eq_right h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hτ.eventually_ge_atTop 0] with j hj
      have : ¬ 0 < P310.cell (τ j) t 0 := by
        intro h
        have h1 := Int.floor_pos.1 h
        linarith [mul_nonpos_of_nonneg_of_nonpos hj (not_lt.1 h0)]
      rw [cellTerm, ite_eq_right this]
  refine ht.congr' ?_
  filter_upwards [hb, hτ.eventually_gt_atTop 0] with j h1 h2
  rw [P310.cell_integral h2 (hG.mono' (hm j) (ae_of_all _ h1)), pow_one, total_eq]

theorem countLimit_pos : 0 < countLimit := by
  have hg : Integrable fun t : Fin 1 → ℝ => S13.gaussian (fun _ => 1) 1 t := by
    simpa using P310.gaussian_integrable (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
      Function.injective_id 0 (fun _ => 1) one_pos
  have ho : IsOpen {t : Fin 1 → ℝ | 0 < t 0} := isOpen_lt continuous_const (continuous_apply 0)
  have e : countDensity = {t : Fin 1 → ℝ | 0 < t 0}.indicator (S13.gaussian (fun _ => 1) 1) := by
    funext t; simp [countDensity, indicator]
  have hs : Function.support countDensity = {t : Fin 1 → ℝ | 0 < t 0} := by
    rw [e, Set.support_indicator]
    exact inter_eq_left.2 fun t _ => (P310.gaussian_pos _ _ t).ne'
  rw [countLimit, integral_pos_iff_support_of_nonneg, hs]
  · exact ho.measure_pos _ ⟨fun _ => 1, show (0 : ℝ) < 1 from one_pos⟩
  · intro t; unfold countDensity; split_ifs
    exacts [(P310.gaussian_pos _ _ t).le, le_rfl]
  · rw [e]; exact hg.indicator ho.measurableSet

theorem total_ratio {τ τ' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hτ : Tendsto τ atTop atTop)
    (hτ' : Tendsto τ' atTop atTop) (h : Tendsto (fun j => τ' j / τ j) atTop (𝓝 r)) :
    Tendsto (fun j => total (τ j) / total (τ' j)) atTop (𝓝 r⁻¹) := by
  have h1 := ((total_tendsto hτ).div (total_tendsto hτ') countLimit_pos.ne').mul (h.inv₀ hr.ne')
  rw [div_self countLimit_pos.ne', one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hτ.eventually_gt_atTop 0, hτ'.eventually_gt_atTop 0] with j h2 h3
  have := (total_pos h3).ne'
  simp only [Pi.div_apply]
  field_simp

/-- Change of one count weight, in the old unit; `ρ` is the ratio of the scales. -/
def countFactor (ρ x : ℝ) : ℝ := Real.exp (-(x / ρ - 1) ^ 2 / 2) / Real.exp (-(x - 1) ^ 2 / 2)

theorem count_ratio {s s' : ℝ} (hs : 0 < s) {n : ℕ} (hn : n ≠ 0) :
    (S13.positiveCountMass s' n / S13.positiveCountMass s n).toReal = countFactor (s' / s) (n / s) := by
  rw [S13.positiveCountMass, S13.positiveCountMass, ite_eq_right hn, ite_eq_right hn, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le, countFactor,
    div_div_div_cancel_right₀ hs.ne']

/-- An atom of a normalized law. -/
theorem normalized_atom {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (cem : A) (h0 : S13.atomicLaw w univ ≠ 0) (h1 : S13.atomicLaw w univ ≠ ∞) (a : A) :
    S13.normalizeOr cem (S13.atomicLaw w) {a} = w a / S13.atomicLaw w univ := by
  have e : S13.atomicLaw w {a} = w a := Measure.sum_smul_dirac_singleton
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, smul_eq_mul, e,
    ENNReal.div_eq_inv_mul]

/-- **The first stage at two sizes.** -/
theorem stage_ratio {s t : ℕ} {P P' : ℝ} (hP : 1 < P) (hP' : 1 < P') (x : ReferenceRaw s t)
    (hx : S13.rawReferenceMass stepDecorationMass P x ≠ 0) :
    (P966.stageLaw s t P' {x} / P966.stageLaw s t P {x}).toReal =
      (∏ i, total (F05.peelingTime P) / total (F05.peelingTime P') *
        countFactor (F05.peelingTime P' / F05.peelingTime P) (x.1.1 i / F05.peelingTime P)) *
      ∏ j, total P / total P' * countFactor (P' / P) (x.2.1 j / P) := by
  have hT : ∀ {Q : ℝ}, 1 < Q → S13.atomicLaw (S13.rawReferenceMass stepDecorationMass Q
      (sweeps := s) (chunks := t)) univ =
      (∏ _i : Fin s, P966.countTotal (F05.peelingTime Q)) * ∏ _j : Fin t, P966.countTotal Q := fun _ => by
    rw [P309.atomicLaw_univ, P966.stage_total]
  have hz : ∀ {Q : ℝ}, 1 < Q → S13.atomicLaw (S13.rawReferenceMass stepDecorationMass Q
      (sweeps := s) (chunks := t)) univ ≠ 0 := fun h => by
    rw [hT h]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos (P163.clock_pos h))
      (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos (by linarith))
  have hf : ∀ {Q : ℝ}, 1 < Q → S13.atomicLaw (S13.rawReferenceMass stepDecorationMass Q
      (sweeps := s) (chunks := t)) univ ≠ ∞ := fun h =>
    (P562.rawReferenceMass_total_lt_top P1298.raw_law _ _ _ h).ne
  have hxt : S13.rawReferenceMass stepDecorationMass P x ≠ ∞ := by
    refine ne_top_of_le_ne_top (hf hP) ?_
    rw [P309.atomicLaw_univ]; exact ENNReal.le_tsum x
  have hne : (∀ i, x.1.1 i ≠ 0) ∧ ∀ j, x.2.1 j ≠ 0 := by
    have h := hx
    simp only [S13.rawReferenceMass, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, P882.count_zero,
      not_or, Finset.mem_univ, true_and, not_exists] at h
    exact ⟨fun i => (h.1 i).1, fun j => (h.2 j).1⟩
  have hm : S13.rawReferenceMass stepDecorationMass P' x =
      ((∏ i, S13.positiveCountMass (F05.peelingTime P') (x.1.1 i) /
          S13.positiveCountMass (F05.peelingTime P) (x.1.1 i)) *
        ∏ j, S13.positiveCountMass P' (x.2.1 j) / S13.positiveCountMass P (x.2.1 j)) *
      S13.rawReferenceMass stepDecorationMass P x := by
    simp only [S13.rawReferenceMass]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [← mul_assoc, ← P322.positiveCountMass_ratio]
  have h1 : (S13.rawReferenceMass stepDecorationMass P x).toReal ≠ 0 :=
    (ENNReal.toReal_pos hx hxt).ne'
  have h2 : ∀ {Q : ℝ}, 1 < Q → (S13.atomicLaw (S13.rawReferenceMass stepDecorationMass Q
      (sweeps := s) (chunks := t)) univ).toReal ≠ 0 := fun h => (ENNReal.toReal_pos (hz h) (hf h)).ne'
  have hmr : (S13.rawReferenceMass stepDecorationMass P' x).toReal =
      ((∏ i, countFactor (F05.peelingTime P' / F05.peelingTime P) (x.1.1 i / F05.peelingTime P)) *
        ∏ j, countFactor (P' / P) (x.2.1 j / P)) *
      (S13.rawReferenceMass stepDecorationMass P x).toReal := by
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Finset.prod_congr rfl fun i _ => count_ratio (P163.clock_pos hP) (hne.1 i),
      Finset.prod_congr rfl fun j _ => count_ratio (show 0 < P by linarith) (hne.2 j)]
  have hr : ∀ {Q : ℝ}, 1 < Q → (S13.atomicLaw (S13.rawReferenceMass stepDecorationMass Q
      (sweeps := s) (chunks := t)) univ).toReal =
      (∏ _i : Fin s, total (F05.peelingTime Q)) * ∏ _j : Fin t, total Q := fun h => by
    rw [hT h, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]; rfl
  rw [P966.stageLaw, P966.stageLaw, normalized_atom _ _ (hz hP) (hf hP),
    normalized_atom _ _ (hz hP') (hf hP'), ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
    hmr, hr hP, hr hP', Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  have pos : ∀ {n : ℕ} {y : ℝ}, 0 < y → (∏ _i : Fin n, total y) ≠ 0 := fun h =>
    Finset.prod_ne_zero_iff.2 fun _ _ => (total_pos h).ne'
  have a1 := pos (n := s) (P163.clock_pos hP)
  have a2 := pos (n := t) (show 0 < P by linarith)
  have b1 := pos (n := s) (P163.clock_pos hP')
  have b2 := pos (n := t) (show 0 < P' by linarith)
  field_simp

end CriticalFK.P883
