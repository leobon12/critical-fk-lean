import CriticalFK.P966Fiber

/-! P966: uniform tails of the completion law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P966

theorem gauss_wt {n : ℕ} (P : ℝ) (x : Fin n → ℤ) : S13.gaussianWeight P 1 0 x = wt (1 / 2) P x := by
  unfold S13.gaussianWeight wt qu
  congr 2
  simp; ring

/-- The sum over a coset. -/
theorem coset_sum {n : ℕ} (Λ : Submodule ℤ (Fin n → ℤ)) (v : Fin n → ℤ) {F : Set (Fin n → ℤ)} (hF : ∀ o, o ∈ F ↔ o - v ∈ Λ)
    (w : (Fin n → ℤ) → ℝ≥0∞) : ∑' o, F.indicator w o = ∑' x : Λ, w (v + x.1) := by
  let e : Λ ≃ F := ⟨fun x => ⟨v + x.1, (hF _).2 (by simp)⟩, fun o => ⟨o.1 - v, (hF _).1 o.2⟩,
    fun x => by ext1; simp, fun o => by ext1; simp⟩
  rw [← tsum_subtype F w, ← e.tsum_eq]
  rfl

theorem fiber_tail {n : ℕ} (Λ : Submodule ℤ (Fin n → ℤ)) (D : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ P : ℝ, 1 ≤ P → ∀ (v : Fin n → ℤ) (F : Set (Fin n → ℤ)), (∀ i, |(v i : ℝ)| ≤ D * P) →
      (∀ o, o ∈ F ↔ o - v ∈ Λ) → S13.fiberLaw F P 1 0 {o | ∃ i, R * P < |(o i : ℝ)|} ≤ ε := by
  obtain ⟨C, hC, hw⟩ := widths Λ (show (0 : ℝ) < 1 / 8 by norm_num) 1
  set A : ℝ := n * D ^ 2
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-(R / 4) + A / 4 + A)) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => Real.exp (-(R / 4) + A / 4 + A)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _ ?_)
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hC)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max R₁ 1, fun R hR P hP v F hv hF => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hP0 : 0 < P := by linarith
  have hqv : qu P v ≤ A := qu_le hP0 v hv
  have hne : F.Nonempty := ⟨v, (hF v).2 (by simp)⟩
  have hpos := P309.fiberMass_total_pos F hne P 1 0
  have hfin := P309.fiberMass_total_lt_top F P 1 hP0 one_pos 0
  unfold S13.fiberLaw S13.normalizeOr
  rw [ite_eq_right (by rintro (h | h); exacts [hpos.ne' h, hfin.ne h]), Measure.smul_apply, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  -- the total mass from below
  have hmass : ∀ x, S13.fiberMass F P 1 0 x = F.indicator (wt (1 / 2) P) x := fun x => by
    unfold S13.fiberMass
    by_cases h : x ∈ F
    · rw [ite_eq_left h, indicator_of_mem h, gauss_wt]
    · rw [ite_eq_right h, indicator_of_notMem h]
  set W := ∑' x : Λ, wt 1 P x.1
  have hlow : ENNReal.ofReal (Real.exp (-A)) * W ≤ S13.atomicLaw (S13.fiberMass F P 1 0) univ := by
    rw [P309.atomicLaw_univ, tsum_congr hmass, coset_sum Λ v hF, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    unfold wt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := qu_upper P x.1 v
    linarith
  have hup : S13.atomicLaw (S13.fiberMass F P 1 0) {o | ∃ i, R * P < |(o i : ℝ)|} ≤
      ENNReal.ofReal (Real.exp (-(R / 4) + A / 4)) * (C * W) := by
    have h1 : S13.atomicLaw (S13.fiberMass F P 1 0) {o | ∃ i, R * P < |(o i : ℝ)|} ≤
        ∑' o, F.indicator (fun o => ENNReal.ofReal (Real.exp (-(R / 4))) * wt (1 / 4) P o) o := by
      rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rw [Measure.smul_apply, smul_eq_mul, hmass, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      by_cases h : o ∈ F
      · rw [indicator_of_mem h, indicator_of_mem h]
        by_cases h2 : o ∈ {o : Fin n → ℤ | ∃ i, R * P < |(o i : ℝ)|}
        · rw [indicator_of_mem h2, Pi.one_apply, mul_one]
          obtain ⟨i, hi⟩ := h2
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h3 : R ≤ qu P o := by
            have h4 : R < |(o i : ℝ) / P| := by rw [abs_div, abs_of_pos hP0, lt_div_iff₀ hP0]; exact hi
            have h5 : ((o i : ℝ) / P) ^ 2 ≤ qu P o :=
              Finset.single_le_sum (f := fun i => ((o i : ℝ) / P) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            rw [← sq_abs] at h5
            nlinarith
          linarith
        · rw [indicator_of_notMem h2, mul_zero]; exact zero_le
      · rw [indicator_of_notMem h, zero_mul]; exact zero_le
    refine h1.trans ?_
    rw [coset_sum Λ v hF, ENNReal.tsum_mul_left, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine le_trans ?_ (mul_le_mul_right (hw P hP) _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    unfold wt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := qu_lower P x.1 v
    linarith
  refine hup.trans ?_
  calc _ = (ENNReal.ofReal (Real.exp (-(R / 4) + A / 4 + A)) * C) * (ENNReal.ofReal (Real.exp (-A)) * W) := by
        have : ENNReal.ofReal (Real.exp (-(R / 4) + A / 4)) =
            ENNReal.ofReal (Real.exp (-(R / 4) + A / 4 + A)) * ENNReal.ofReal (Real.exp (-A)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        rw [this]; ring
    _ ≤ ε * _ := mul_le_mul' (hR₁ R ((le_max_left _ _).trans hR)) hlow

/-- The fibre with some coordinates prescribed: a point of the order of the data exists as soon as the fibre is not empty. -/
theorem completion_tail {n : ℕ} (Λ : Submodule ℤ (Fin n → ℤ)) (I : Set (Fin n)) (D : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ P : ℝ, 1 ≤ P → ∀ w z : Fin n → ℤ, (∀ i, |(w i : ℝ)| ≤ D * P) → (∀ i ∈ I, |(z i : ℝ)| ≤ D * P) →
      S13.fiberLaw {o | o - w ∈ Λ ∧ ∀ i ∈ I, o i = z i} P 1 0 {o | ∃ i, R * P < |(o i : ℝ)|} ≤ ε := by
  let π : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.pi fun i => if i ∈ I then LinearMap.proj i else 0
  have hπ : ∀ x i, π x i = if i ∈ I then x i else 0 := fun x i => by
    simp only [π, LinearMap.pi_apply]; split_ifs <;> rfl
  let f : Λ →ₗ[ℤ] (Λ.map π) := π.submoduleMap Λ
  have hf : Function.Surjective f := LinearMap.submoduleMap_surjective π Λ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  obtain ⟨S, hS, hb⟩ := sub_bound (Λ.map π) (Λ.subtype ∘ₗ s)
  obtain ⟨R₀, h⟩ := fiber_tail (Λ ⊓ LinearMap.ker π) (|D| + S * (2 * |D|)) hε
  refine ⟨max R₀ 0, fun R hR P hP w z hw hz => ?_⟩
  have hP0 : 0 < P := by linarith
  have hDP : D * P ≤ |D| * P := mul_le_mul_of_nonneg_right (le_abs_self D) hP0.le
  by_cases hne : ({o | o - w ∈ Λ ∧ ∀ i ∈ I, o i = z i} : Set (Fin n → ℤ)).Nonempty
  · obtain ⟨o₀, ho1, ho2⟩ := hne
    let y : Λ.map π := f ⟨o₀ - w, ho1⟩
    have hy : ∀ i, y.1 i = if i ∈ I then z i - w i else 0 := fun i => by
      change π (o₀ - w) i = _
      rw [hπ]
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, ite_eq_left hi, Pi.sub_apply, ho2 i hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hsy : π (s y).1 = y.1 := congrArg Subtype.val (LinearMap.congr_fun hs y)
    have hyb : ∀ i, |(y.1 i : ℝ)| ≤ 2 * |D| * P := fun i => by
      rw [hy i]
      split_ifs with hi
      · push_cast
        refine (abs_sub _ _).trans ?_
        linarith [hw i, hz i hi]
      · simp; positivity
    refine h R ((le_max_left _ _).trans hR) P hP (w + (s y).1) _ (fun i => ?_) fun o => ?_
    · have h1 : |((s y).1 i : ℝ)| ≤ S * (2 * |D| * P) := hb y _ hyb i
      rw [Pi.add_apply]; push_cast
      refine (abs_add_le _ _).trans ?_
      have h2 : (|D| + S * (2 * |D|)) * P = |D| * P + S * (2 * |D| * P) := by ring
      rw [h2]
      linarith [hw i]
    · have e : o - (w + (s y).1) = (o - w) - (s y).1 := by abel
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [e]; exact Λ.sub_mem h1 (s y).2, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, e, map_sub, hsy]
        funext i
        rw [Pi.sub_apply, hπ, hy, Pi.zero_apply]
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi, ite_eq_left hi, Pi.sub_apply, h2 i hi, sub_self]
        · rw [ite_eq_right hi, ite_eq_right hi, sub_self]
      · rintro ⟨h1, h2⟩
        have h1' : o - (w + (s y).1) ∈ Λ := h1
        have h2' : π (o - (w + (s y).1)) = 0 := h2
        refine ⟨?_, fun i hi => ?_⟩
        · have := Λ.add_mem h1' (s y).2
          rwa [e, sub_add_cancel] at this
        · rw [e, map_sub, hsy] at h2'
          have h3 := congrFun h2' i
          rw [Pi.sub_apply, hπ, hy, ite_eq_left hi, ite_eq_left hi, Pi.sub_apply, Pi.zero_apply] at h3
          omega
  · rw [not_nonempty_iff_eq_empty.1 hne]
    have h0 : S13.atomicLaw (S13.fiberMass (∅ : Set (Fin n → ℤ)) P 1 0) univ = 0 := by
      rw [P309.atomicLaw_univ]; simp [S13.fiberMass]
    unfold S13.fiberLaw S13.normalizeOr
    rw [ite_eq_left (.inl h0), Measure.dirac_apply' _ (Set.to_countable _).measurableSet, indicator_of_notMem]
    · exact zero_le
    · rintro ⟨i, hi⟩
      have : 0 ≤ R * P := mul_nonneg ((le_max_right _ _).trans hR) hP0.le
      simp at hi
      linarith

end CriticalFK.P966
