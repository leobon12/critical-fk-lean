import CriticalFK.P1302Coset

/-! P1302: no point of a coset carries more than a constant over the number of points in the
Gaussian window. The bound is uniform in the position of the coset: ℓ and -ℓ are paired. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302

/-- The sublattice on which the coordinates J vanish loses at most one rank for each of them. -/
theorem kernel_rank {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) {ι : Type} [Fintype ι] (J : ι → Fin d) :
    ∃ L₀ : Submodule ℤ (Fin d → ℤ), (∀ v, v ∈ L₀ ↔ v ∈ L ∧ ∀ i, v (J i) = 0) ∧
      Module.finrank ℤ L ≤ Module.finrank ℤ L₀ + Fintype.card ι := by
  let φ : (Fin d → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.funLeft ℤ ℤ J
  refine ⟨L ⊓ LinearMap.ker φ, fun v => ?_, ?_⟩
  · rw [Submodule.mem_inf, LinearMap.mem_ker]
    exact and_congr_right fun _ => ⟨fun h i => congrFun h i, fun h => funext h⟩
  · have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (φ.domRestrict L))
    rw [(φ.domRestrict L).quotKerEquivRange.finrank_eq] at h1
    have h2 : Module.finrank ℤ (LinearMap.range (φ.domRestrict L)) ≤ Fintype.card ι := by
      refine (Submodule.finrank_le _).trans ?_
      simp
    have h3 : Module.finrank ℤ (LinearMap.ker (φ.domRestrict L)) =
        Module.finrank ℤ (L ⊓ LinearMap.ker φ : Submodule ℤ (Fin d → ℤ)) := by
      have hk : (LinearMap.ker (φ.domRestrict L)).map L.subtype = L ⊓ LinearMap.ker φ := by
        ext v
        simp [Submodule.mem_map, and_comm]
      rw [← hk]
      exact (Submodule.equivMapOfInjective _ L.injective_subtype _).finrank_eq
    omega

theorem pair_bound {d : ℕ} (P : ℝ) (o l : Fin d → ℤ) :
    2 * (S13.gaussianWeight P 1 0 o * S13.gaussianWeight P 1 0 l) ≤
      S13.gaussianWeight P 1 0 (o + l) + S13.gaussianWeight P 1 0 (o - l) := by
  unfold S13.gaussianWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := -(∑ i, (((o+l) i : ℤ) / P - (0 : Fin d → ℝ) i) ^ 2) / (2 * 1 ^ 2) with hx
  set y := -(∑ i, (((o-l) i : ℤ) / P - (0 : Fin d → ℝ) i) ^ 2) / (2 * 1 ^ 2) with hy
  have h : -(∑ i, ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2) / (2 * 1 ^ 2) +
      -(∑ i, ((l i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2) / (2 * 1 ^ 2) = (x + y) / 2 := by
    have : ∑ i, (((o+l) i : ℤ) / P - (0 : Fin d → ℝ) i) ^ 2 +
        ∑ i, (((o-l) i : ℤ) / P - (0 : Fin d → ℝ) i) ^ 2 =
        2 * ∑ i, ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2 +
          2 * ∑ i, ((l i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      push_cast; ring
    rw [hx, hy]; linarith
  rw [h]
  have e1 : Real.exp x = Real.exp (x/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp y = Real.exp (y/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [add_div, Real.exp_add, e1, e2]
  nlinarith [sq_nonneg (Real.exp (x/2) - Real.exp (y/2))]

/-- A window of lattice points of size P with Gaussian weight bounded below. -/
theorem window {d : ℕ} (L₀ : Submodule ℤ (Fin d → ℤ)) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
    ∃ S : Finset (Fin d → ℤ), (∀ v ∈ S, v ∈ L₀) ∧ P ^ Module.finrank ℤ L₀ ≤ S.card ∧
      ∀ v ∈ S, ENNReal.ofReal C ≤ S13.gaussianWeight P 1 0 v := by
  let b := Module.finBasis ℤ L₀
  set r := Module.finrank ℤ L₀ with hrdef
  set B : ℝ := ∑ a, ∑ i, |(((b a : Fin d → ℤ) i : ℤ) : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.exp (-(d * (B * 2) ^ 2 / 2)), Real.exp_pos _, fun P hP => ?_⟩
  have hP0 : 0 < P := by linarith
  set N := ⌈P⌉₊
  have hN1 : P ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * P := by have := Nat.ceil_lt_add_one hP0.le; linarith
  let l : (Fin r → ℕ) → L₀ := fun n => ∑ a, (n a : ℤ) • b a
  have hinj : Function.Injective l := by
    intro n n' h
    funext a
    have h1 := congrArg (fun v => b.repr v a) h
    simp only [l, b.repr_sum_self] at h1
    exact_mod_cast h1
  let l' : (Fin r → ℕ) → (Fin d → ℤ) := fun n => (l n : Fin d → ℤ)
  have hinj' : Function.Injective l' := fun n n' h => hinj (Subtype.ext h)
  let box : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => Finset.range N
  refine ⟨box.image l', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hv
    exact (l n).2
  · rw [Finset.card_image_of_injective _ hinj']
    have hc : box.card = N ^ r := by simp [box]
    rw [hc]; push_cast; gcongr
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hv
    unfold S13.gaussianWeight
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hi : ∀ i, |((l' n i : ℤ) : ℝ)| ≤ B * 2 * P := by
      intro i
      have : ((l' n i : ℤ) : ℝ) = ∑ a, (n a : ℝ) * (((b a : Fin d → ℤ) i : ℤ) : ℝ) := by
        simp [l', l, Finset.sum_apply]
      rw [this]
      calc _ ≤ ∑ a, |(n a : ℝ) * (((b a : Fin d → ℤ) i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, (2 * P) * ∑ i, |(((b a : Fin d → ℤ) i : ℤ) : ℝ)| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, Nat.abs_cast]
            have h1 : (n a : ℝ) ≤ 2 * P := by
              have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hn a)
              have : (n a : ℝ) ≤ N := by exact_mod_cast this.le
              linarith
            have h2 := Finset.single_le_sum (f := fun i => |(((b a : Fin d → ℤ) i : ℤ) : ℝ)|)
              (fun i _ => abs_nonneg _) (Finset.mem_univ i)
            exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hs : ∑ i, (((l' n i : ℤ) : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2 ≤
        ∑ _i : Fin d, (B * 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.zero_apply, sub_zero, ← sq_abs, abs_div, abs_of_pos hP0]
      have : |((l' n i : ℤ) : ℝ)| / P ≤ B * 2 := (div_le_iff₀ hP0).2 (hi i)
      gcongr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

/-- One point against the whole coset. -/
theorem coset_point_le {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) {ι : Type} [Fintype ι]
    (J : ι → Fin d) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P → ∀ F : Set (Fin d → ℤ),
      (∀ o ∈ F, ∀ v ∈ L, (∀ i, v (J i) = 0) → o + v ∈ F) → ∀ o ∈ F,
      ENNReal.ofReal (P ^ (Module.finrank ℤ L - Fintype.card ι)) * S13.gaussianWeight P 1 0 o ≤
        ENNReal.ofReal C * S13.atomicLaw (S13.fiberMass F P 1 0) univ := by
  obtain ⟨L₀, hL₀, hr⟩ := kernel_rank L J
  obtain ⟨C, hC, hw⟩ := window L₀
  refine ⟨C⁻¹, inv_pos.2 hC, fun P hP F hF o ho => ?_⟩
  obtain ⟨S, hS, hcard, hsize⟩ := hw P hP
  have htot : ∀ s : (Fin d → ℤ) → (Fin d → ℤ), Function.Injective s → (∀ v ∈ S, s v ∈ F) →
      ∑ v ∈ S, S13.gaussianWeight P 1 0 (s v) ≤
        S13.atomicLaw (S13.fiberMass F P 1 0) univ := by
    intro s hs hsF
    rw [P309.atomicLaw_univ]
    refine le_trans (le_of_eq ?_) ((ENNReal.sum_le_tsum S).trans
      (ENNReal.tsum_comp_le_tsum_of_injective hs (S13.fiberMass F P 1 0)))
    exact Finset.sum_congr rfl fun v hv => (ite_eq_left (hsF v hv)).symm
  have h1 := htot (fun v => o + v) (add_right_injective o)
    fun v hv => hF o ho v ((hL₀ v).1 (hS v hv)).1 ((hL₀ v).1 (hS v hv)).2
  have h2 := htot (fun v => o - v) (sub_right_injective) fun v hv => by
    have := (hL₀ v).1 (hS v hv)
    change o - v ∈ F
    rw [sub_eq_add_neg]
    exact hF o ho _ (L.neg_mem this.1) fun i => by rw [Pi.neg_apply, this.2 i, neg_zero]
  set Z := S13.atomicLaw (S13.fiberMass F P 1 0) univ
  set g := S13.gaussianWeight P 1 0 o
  have h3 : 2 * ((S.card : ℝ≥0∞) * (g * ENNReal.ofReal C)) ≤ 2 * Z := by
    calc _ = ∑ _v ∈ S, 2 * (g * ENNReal.ofReal C) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, (S13.gaussianWeight P 1 0 (o + v) + S13.gaussianWeight P 1 0 (o - v)) :=
          Finset.sum_le_sum fun v hv => le_trans (by gcongr; exact hsize v hv) (pair_bound P o v)
      _ ≤ Z + Z := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
      _ = _ := (two_mul Z).symm
  have h4 : (S.card : ℝ≥0∞) * (g * ENNReal.ofReal C) ≤ Z :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3
  have h5 : ENNReal.ofReal (P ^ (Module.finrank ℤ L - Fintype.card ι)) ≤ S.card := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hcard)
    exact pow_le_pow_right₀ hP (by omega)
  have h6 : ENNReal.ofReal C⁻¹ * ENNReal.ofReal C = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one]
  calc _ ≤ (S.card : ℝ≥0∞) * g := by gcongr
    _ = (S.card : ℝ≥0∞) * g * (ENNReal.ofReal C⁻¹ * ENNReal.ofReal C) := by rw [h6, mul_one]
    _ = ENNReal.ofReal C⁻¹ * ((S.card : ℝ≥0∞) * (g * ENNReal.ofReal C)) := by ring
    _ ≤ _ := by gcongr

end CriticalFK.P1302
