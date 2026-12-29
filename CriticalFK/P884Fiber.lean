import CriticalFK.P884Tube
import CriticalFK.P884First
import Mathlib.RingTheory.Localization.Module

/-! P884: inside the tube, the atoms of two discrete Gaussians of comparable sizes on one coset
are comparable, uniformly in the coset. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P884

variable {d : ℕ}

/-- The integer coordinates in a lattice basis are bounded by the vector. -/
theorem coordinate_bound (L : Submodule ℤ (Fin d → ℤ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (v : L) a, |((Module.finBasis ℤ L).repr v a : ℝ)| ≤
      B * ∑ i, |((v : Fin d → ℤ) i : ℝ)| := by
  let b := Module.finBasis ℤ L
  let ι : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) :=
    { toFun := fun v i => (v i : ℚ)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun n v => by ext i; simp }
  have hι : Function.Injective ι := fun v w h => funext fun i => by
    have := congrFun h i
    exact_mod_cast (show ((v i : ℤ) : ℚ) = (w i : ℚ) from this)
  let u : Fin (Module.finrank ℤ L) → Fin d → ℚ := fun a => ι (b a)
  have hu : LinearIndependent ℚ u := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    have h := b.linearIndependent.map' (ι.comp L.subtype)
      (LinearMap.ker_eq_bot.2 (hι.comp L.injective_subtype))
    exact h
  let φ := Fintype.linearCombination ℚ u
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 hu
  obtain ⟨g, hg⟩ := φ.exists_leftInverse_of_injective hφ
  let G : Fin (Module.finrank ℤ L) → Fin d → ℚ := fun a i => g (Pi.single i 1) a
  have key : ∀ (v : L) a, (b.repr v a : ℚ) = ∑ i, ((v : Fin d → ℤ) i : ℚ) * G a i := by
    intro v a
    have h1 : φ (fun a => (b.repr v a : ℚ)) = ι v := by
      have h := congrArg (fun w : L => ι w) (b.sum_repr v)
      rw [← h]
      simp only [φ, Fintype.linearCombination_apply, u, Submodule.coe_sum, Submodule.coe_smul,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ext i; simp
    have h2 := congrFun (LinearMap.congr_fun hg fun a => (b.repr v a : ℚ)) a
    rw [LinearMap.comp_apply, h1] at h2
    have h3 : ι v = ∑ i, ((v : Fin d → ℤ) i : ℚ) • (Pi.single i 1 : Fin d → ℚ) := by
      ext j
      simp [ι, Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum] at h2
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply] at h2
    exact h2.symm
  refine ⟨1 + ∑ a, ∑ i, |((G a i : ℚ) : ℝ)|, by positivity, fun v a => ?_⟩
  have h : ((b.repr v a : ℤ) : ℝ) = ∑ i, ((v : Fin d → ℤ) i : ℝ) * ((G a i : ℚ) : ℝ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) (key v a)
  change |((b.repr v a : ℤ) : ℝ)| ≤ _
  rw [h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := Finset.single_le_sum (f := fun i => |((G a i : ℚ) : ℝ)|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun a => ∑ i, |((G a i : ℚ) : ℝ)|)
    (fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ a)
  linarith

/-- The chosen lattice basis, as integer vectors. -/
def basisVec (L : Submodule ℤ (Fin d → ℤ)) (a : Fin (Module.finrank ℤ L)) : Fin d → ℤ :=
  (Module.finBasis ℤ L a : Fin d → ℤ)

/-- Inside the tube all lattice products are controlled. -/
theorem product_bound (L : Submodule ℤ (Fin d → ℤ)) : ∃ B : ℝ, 0 < B ∧
    ∀ H : ℝ, 0 ≤ H → ∀ o, (∀ a, |dot (basisVec L a) o| ≤ H) → ∀ v ∈ L,
      |dot v o| ≤ B * H * ∑ i, |(v i : ℝ)| := by
  obtain ⟨B, hB, h⟩ := coordinate_bound L
  refine ⟨(Module.finrank ℤ L + 1) * B, by positivity, fun H hH o ho v hv => ?_⟩
  set S := ∑ i, |(v i : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  let b := Module.finBasis ℤ L
  have e : dot v o = ∑ a, (b.repr ⟨v, hv⟩ a : ℝ) * dot (basisVec L a) o := by
    have h1 : ∀ i, (v i : ℝ) = ∑ a, (b.repr ⟨v, hv⟩ a : ℝ) * (basisVec L a i : ℝ) := by
      intro i
      have h2 := congrArg (fun w : L => (w : Fin d → ℤ) i) (b.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h2
      rw [← h2]; push_cast; rfl
    unfold dot
    simp only [h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  calc _ ≤ ∑ a, |(b.repr ⟨v, hv⟩ a : ℝ) * dot (basisVec L a) o| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℤ L), B * S * H := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        exact mul_le_mul (h ⟨v, hv⟩ a) (ho a) (abs_nonneg _) (by positivity)
    _ = Module.finrank ℤ L * (B * S * H) := by simp
    _ ≤ (Module.finrank ℤ L + 1) * (B * S * H) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The whole fiber against one point of the tube. -/
theorem total_le_point (L : Submodule ℤ (Fin d → ℤ)) {H : ℝ} (hH : 0 < H) : ∃ C : ℝ, 0 < C ∧
    ∀ P : ℝ, 1 ≤ P → ∀ F : Set (Fin d → ℤ), (∀ o ∈ F, ∀ o' ∈ F, o' - o ∈ L) → ∀ o ∈ F,
      (∀ a, |dot (basisVec L a) o| ≤ H * P) →
      total F P ≤ ENNReal.ofReal (C * P ^ Module.finrank ℤ L) * S13.gaussianWeight P 1 0 o := by
  obtain ⟨B, hB, hprod⟩ := product_bound L
  set k := Module.finrank ℤ L
  set D := (d : ℝ) * (B * H) ^ 2 with hD
  refine ⟨Real.exp D * 16 ^ k, by positivity, fun P hP F hF o ho hto => ?_⟩
  have hP0 : 0 < P := by linarith
  have h1 : ∀ v ∈ L, S13.gaussianWeight P 1 0 (o + v) ≤
      ENNReal.ofReal (Real.exp D) * S13.gaussianWeight P 1 0 o *
        S13.gaussianWeight (2 * P) 1 0 v := by
    intro v hv
    rw [weight_eq, weight_eq, weight_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := (abs_le.1 (hprod (H * P) (by positivity) o hto v hv)).1
    have h3 : ∑ i, (((o + v) i : ℤ) : ℝ) ^ 2 =
        ∑ i, (o i : ℝ) ^ 2 + 2 * dot v o + ∑ i, (v i : ℝ) ^ 2 := by
      unfold dot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]; push_cast; ring
    have h4 : 2 * (B * (H * P) * ∑ i, |(v i : ℝ)|) ≤
        (∑ i, (v i : ℝ) ^ 2) / 2 + 2 * P ^ 2 * D := by
      have : ∀ i ∈ Finset.univ, 2 * (B * (H * P) * |(v i : ℝ)|) ≤
          (v i : ℝ) ^ 2 / 2 + 2 * P ^ 2 * (B * H) ^ 2 := by
        intro i _
        rw [← sq_abs (v i : ℝ)]
        nlinarith [sq_nonneg (|(v i : ℝ)| - 2 * (B * H * P))]
      have h5 := Finset.sum_le_sum this
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum] at h5
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      calc _ ≤ _ := h5
        _ = _ := by rw [hD]; ring
    rw [h3]
    have h6 : D + -(∑ i, (o i : ℝ) ^ 2) / (2 * P ^ 2) + -(∑ i, (v i : ℝ) ^ 2) / (2 * (2 * P) ^ 2) =
        (2 * P ^ 2 * D - ∑ i, (o i : ℝ) ^ 2 - (∑ i, (v i : ℝ) ^ 2) / 4) / (2 * P ^ 2) := by
      field_simp
      ring
    rw [h6]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h7 : 0 ≤ ∑ i, (v i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have h2 : total (L : Set (Fin d → ℤ)) (2 * P) ≤ ENNReal.ofReal (8 * (2 * P)) ^ k := by
    have h := (P1302.coset_total_le L (ι := Empty) Empty.elim
      (fun z => ⟨0, L.zero_mem, fun i => i.elim⟩) (P := 2 * P) (by linarith) (L : Set (Fin d → ℤ))
      fun o ho o' ho' => ⟨L.sub_mem ho ho', fun i => i.elim⟩).2
    rw [P309.atomicLaw_univ, Fintype.card_empty, Nat.sub_zero] at h
    exact h
  calc total F P = ∑' v, S13.fiberMass F P 1 0 (o + v) := ((Equiv.addLeft o).tsum_eq _).symm
    _ ≤ ∑' v, ENNReal.ofReal (Real.exp D) * S13.gaussianWeight P 1 0 o *
          S13.fiberMass (L : Set (Fin d → ℤ)) (2 * P) 1 0 v := by
        refine ENNReal.tsum_le_tsum fun v => ?_
        by_cases h : o + v ∈ F
        · have hv : v ∈ L := by simpa using hF o ho _ h
          rw [S13.fiberMass, S13.fiberMass, ite_eq_left h, ite_eq_left (show v ∈ (L : Set _) from hv)]
          exact h1 v hv
        · rw [S13.fiberMass, ite_eq_right h]; exact zero_le
    _ = ENNReal.ofReal (Real.exp D) * S13.gaussianWeight P 1 0 o *
          total (L : Set (Fin d → ℤ)) (2 * P) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp D) * S13.gaussianWeight P 1 0 o *
          ENNReal.ofReal (8 * (2 * P)) ^ k := mul_le_mul_right h2 _
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show 8 * (2 * P) = 16 * P by ring, mul_pow]; ring

/-- **Inside the tube the atoms at comparable sizes are comparable.** -/
theorem law_compare (L : Submodule ℤ (Fin d → ℤ)) {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ P P' : ℝ, 1 ≤ P → 1 ≤ P' → P ≤ M * P' → P' ≤ M * P →
      ∀ F : Set (Fin d → ℤ), Inv L F → (∀ o ∈ F, ∀ o' ∈ F, o' - o ∈ L) →
      ∀ o ∈ tube (basisVec L) K P', law F P' {o} ≤ ENNReal.ofReal C * law F P {o} := by
  obtain ⟨C₁, hC₁, h1⟩ := total_le_point L (H := K * M) (by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := P1302.coset_point_le L (ι := Empty) Empty.elim
  set k := Module.finrank ℤ L
  refine ⟨max 1 (C₂ * (C₁ * M ^ k)), by positivity, fun P P' hP hP' hPP' hP'P F hF hF' o ho => ?_⟩
  have hP0 : 0 < P := by linarith
  have hP0' : 0 < P' := by linarith
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [law_empty, law_empty]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (le_max_left _ _))
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  obtain ⟨e, z0, z1⟩ := law_set hne hP0 {o}
  obtain ⟨e', z0', z1'⟩ := law_set hne hP0' {o}
  have hs : ∀ Q, ∑' x, ({o} : Set (Fin d → ℤ)).indicator (S13.fiberMass F Q 1 0) x =
      S13.fiberMass F Q 1 0 o := by
    intro Q
    rw [tsum_eq_single o fun x hx => indicator_of_notMem (show x ∉ ({o} : Set _) from hx) _]
    exact indicator_of_mem (mem_singleton o) _
  rw [e, e', hs, hs]
  by_cases hoF : o ∈ F
  swap
  · simp [S13.fiberMass, hoF]
  rw [S13.fiberMass, S13.fiberMass, ite_eq_left hoF, ite_eq_left hoF]
  set g := S13.gaussianWeight P 1 0 o
  set g' := S13.gaussianWeight P' 1 0 o
  have h3 : total F P ≤ ENNReal.ofReal (C₁ * P ^ k) * g := by
    refine h1 P hP F hF' o hoF fun a => (ho a).trans ?_
    calc K * P' ≤ K * (M * P) := by gcongr
      _ = _ := by ring
  have h4 : ENNReal.ofReal (P' ^ k) * g' ≤ ENNReal.ofReal C₂ * total F P' := by
    have h := h2 P' hP' F (fun o ho v hv _ => hF o ho v hv) o hoF
    rw [P309.atomicLaw_univ, Fintype.card_empty, Nat.sub_zero] at h
    exact h
  have hq0 : ENNReal.ofReal (P' ^ k) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  -- g'/Z' ≤ C₂ P'^{-k}, and 1 ≤ C₁ P^k g/Z
  have h5 : (total F P')⁻¹ * g' ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (P' ^ k))⁻¹ := by
    calc _ = (total F P')⁻¹ * (ENNReal.ofReal (P' ^ k) * g') * (ENNReal.ofReal (P' ^ k))⁻¹ := by
          rw [show (total F P')⁻¹ * (ENNReal.ofReal (P' ^ k) * g') * (ENNReal.ofReal (P' ^ k))⁻¹ =
            (total F P')⁻¹ * g' * (ENNReal.ofReal (P' ^ k) * (ENNReal.ofReal (P' ^ k))⁻¹) by ring,
            ENNReal.mul_inv_cancel hq0 ENNReal.ofReal_ne_top, mul_one]
      _ ≤ (total F P')⁻¹ * (ENNReal.ofReal C₂ * total F P') * (ENNReal.ofReal (P' ^ k))⁻¹ := by
          gcongr
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (P' ^ k))⁻¹ * (total F P' * (total F P')⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel z0' z1', mul_one]
  have h6 : 1 ≤ ENNReal.ofReal (C₁ * P ^ k) * ((total F P)⁻¹ * g) := by
    calc 1 = (total F P)⁻¹ * total F P := (ENNReal.inv_mul_cancel z0 z1).symm
      _ ≤ (total F P)⁻¹ * (ENNReal.ofReal (C₁ * P ^ k) * g) := by gcongr
      _ = _ := by ring
  have h7 : ENNReal.ofReal (C₁ * P ^ k) * (ENNReal.ofReal (P' ^ k))⁻¹ ≤ ENNReal.ofReal (C₁ * M ^ k) := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff hq0 ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
  calc _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (P' ^ k))⁻¹ * 1 := by rw [mul_one]; exact h5
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (P' ^ k))⁻¹ *
          (ENNReal.ofReal (C₁ * P ^ k) * ((total F P)⁻¹ * g)) := by gcongr
    _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (C₁ * P ^ k) * (ENNReal.ofReal (P' ^ k))⁻¹) *
          ((total F P)⁻¹ * g) := by ring
    _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ * M ^ k) * ((total F P)⁻¹ * g) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hC₂.le]

end CriticalFK.P884
