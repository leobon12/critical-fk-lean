import CriticalFK.P309Fiber
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Gaussian mass of one point of an affine lattice fibre: at most C/P^rank, uniformly in the
base point (pair v with -v). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1430

/-- The centred Gaussian weight at scale P. -/
abbrev gw {d : ℕ} (P : ℝ) (x : Fin d → ℤ) : ℝ≥0∞ := S13.gaussianWeight P 1 0 x

theorem gw_eq {d : ℕ} (P : ℝ) (x : Fin d → ℤ) :
    gw P x = ENNReal.ofReal (Real.exp (-(∑ i, ((x i : ℝ) / P) ^ 2) / 2)) := by
  simp [gw, S13.gaussianWeight]

/-- Mass of a lattice, from the box of coefficients 0..⌊P⌋ in a basis. -/
theorem lattice_lower {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℝ, 1 < P →
      ENNReal.ofReal (c * P ^ Module.finrank ℤ L) ≤ ∑' v : L, gw P v.1 := by
  let b := Module.finBasis ℤ L
  let A : ℝ := ∑ j, ∑ i, |((b j).1 i : ℝ)|
  refine ⟨Real.exp (-(d * A ^ 2) / 2), Real.exp_pos _, fun P hP => ?_⟩
  have hP0 : 0 < P := by linarith
  let N := ⌊P⌋₊ + 1
  let f : (Fin (Module.finrank ℤ L) → Fin N) → L := fun k => ∑ j, ((k j : ℕ) : ℤ) • b j
  have hf : Function.Injective f := by
    intro k k' h
    have h1 : b.equivFun.symm (fun j => ((k j : ℕ) : ℤ)) =
        b.equivFun.symm (fun j => ((k' j : ℕ) : ℤ)) := by
      simpa only [Module.Basis.equivFun_symm_apply] using h
    funext j
    have h2 := congrFun (b.equivFun.symm.injective h1) j
    exact Fin.ext (by exact_mod_cast h2)
  have hk : ∀ k, ENNReal.ofReal (Real.exp (-(d * A ^ 2) / 2)) ≤ gw P (f k).1 := by
    intro k
    rw [gw_eq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ∀ i, (((f k).1 i : ℝ) / P) ^ 2 ≤ A ^ 2 := by
      intro i
      refine sq_le_sq' ?_ ?_ <;>
      · have h2 : |((f k).1 i : ℝ)| ≤ A * P := by
          have e : (f k).1 i = ∑ j, ((k j : ℕ) : ℤ) * (b j).1 i := by
            simp [f, Finset.sum_apply]
          rw [e]; push_cast
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, mul_comm]
          have h3 : |((k j : ℕ) : ℝ)| ≤ P := by
            rw [abs_of_nonneg (by positivity)]
            exact (Nat.le_floor_iff hP0.le).1 (Nat.lt_succ_iff.1 (k j).2)
          have h4 : |((b j).1 i : ℝ)| ≤ ∑ i, |((b j).1 i : ℝ)| :=
            Finset.single_le_sum (f := fun i => |((b j).1 i : ℝ)|) (fun i _ => abs_nonneg _)
              (Finset.mem_univ i)
          exact mul_le_mul h4 h3 (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
        have h5 : |((f k).1 i : ℝ) / P| ≤ A := by
          rw [abs_div, abs_of_pos hP0]; exact (div_le_iff₀ hP0).2 h2
        first | exact (abs_le.1 h5).1 | exact (abs_le.1 h5).2
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    linarith
  calc _ ≤ (Fintype.card (Fin (Module.finrank ℤ L) → Fin N) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(d * A ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast
        have : P ≤ (N : ℝ) := by
          simp only [N]; push_cast; exact (Nat.lt_floor_add_one P).le
        gcongr
    _ = ∑ _k : Fin (Module.finrank ℤ L) → Fin N,
        ENNReal.ofReal (Real.exp (-(d * A ^ 2) / 2)) := by simp
    _ ≤ ∑ k, gw P (f k).1 := Finset.sum_le_sum fun k _ => hk k
    _ = ∑' k, gw P (f k).1 := (tsum_fintype _).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hf fun v : L => gw P v.1

/-- No bound for the base point is needed. -/
theorem shifted_lower {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (P : ℝ) (o : Fin d → ℤ) :
    gw P o * ∑' v : L, gw P v.1 ≤ ∑' v : L, gw P (o + v.1) := by
  have h1 : ∀ v : L, 2 * (gw P o * gw P v.1) ≤ gw P (o + v.1) + gw P (o + (-v).1) := by
    intro v
    simp only [gw_eq]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := ∑ i, ((o i : ℝ) / P) ^ 2
    set q := ∑ i, ((v.1 i : ℝ) / P) ^ 2
    set t := ∑ i, ((o i : ℝ) / P) * ((v.1 i : ℝ) / P)
    have e1 : ∑ i, (((o + v.1) i : ℤ) / P : ℝ) ^ 2 = a + q + 2 * t := by
      simp only [a, q, t, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]; push_cast; ring
    have e2 : ∑ i, (((o + (-v).1) i : ℤ) / P : ℝ) ^ 2 = a + q - 2 * t := by
      simp only [a, q, t, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Submodule.coe_neg, Pi.neg_apply]; push_cast; ring
    rw [e1, e2, show -(a + q + 2 * t) / 2 = -a / 2 + -q / 2 + -t by ring,
      show -(a + q - 2 * t) / 2 = -a / 2 + -q / 2 + t by ring, Real.exp_add _ (-t),
      Real.exp_add _ t, ← Real.exp_add, ← mul_add]
    have h2 := Real.add_one_le_exp t
    have h3 := Real.add_one_le_exp (-t)
    have := Real.exp_pos (-a / 2 + -q / 2)
    nlinarith
  have h2 : ∑' v : L, gw P (o + (-v).1) = ∑' v : L, gw P (o + v.1) :=
    (Equiv.neg L).tsum_eq fun v : L => gw P (o + v.1)
  have h3 := ENNReal.tsum_le_tsum h1
  rw [ENNReal.tsum_add, h2, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← two_mul] at h3
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3

theorem atomicLaw_singleton {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (a : A) : S13.atomicLaw w {a} = w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

/-- One point of a fibre which is stable under a lattice L. -/
theorem fibre_point {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ (F : Set (Fin d → ℤ)), F.Nonempty →
      (∀ o ∈ F, ∀ v ∈ L, o + v ∈ F) → ∀ o,
      S13.fiberLaw F P 1 0 {o} ≤
        if o ∈ F then ENNReal.ofReal (C * (P ^ Module.finrank ℤ L)⁻¹) else 0 := by
  obtain ⟨c, hc, h⟩ := lattice_lower L
  refine ⟨c⁻¹, inv_pos.2 hc, fun P hP F hF hL o => ?_⟩
  have hP0 : 0 < P := by linarith
  have hpos := P309.fiberMass_total_pos F hF P 1 0
  have hfin := P309.fiberMass_total_lt_top F P 1 hP0 one_pos 0
  have hn : S13.fiberLaw F P 1 0 = (S13.atomicLaw (S13.fiberMass F P 1 0) univ)⁻¹ •
      S13.atomicLaw (S13.fiberMass F P 1 0) := by
    unfold S13.fiberLaw S13.normalizeOr
    exact ite_eq_right (not_or.2 ⟨hpos.ne', hfin.ne⟩)
  rw [hn, Measure.smul_apply, atomicLaw_singleton, smul_eq_mul]
  by_cases ho : o ∈ F
  · rw [ite_eq_left ho]
    have h1 : gw P o * ENNReal.ofReal (c * P ^ Module.finrank ℤ L) ≤
        S13.atomicLaw (S13.fiberMass F P 1 0) univ := by
      refine (mul_le_mul_right (h P hP) _).trans ((shifted_lower L P o).trans ?_)
      rw [P309.atomicLaw_univ]
      have hi : Function.Injective fun v : L => o + v.1 := fun v w h =>
        Subtype.ext (add_left_cancel h)
      refine le_trans (le_of_eq (tsum_congr fun v => ?_))
        (ENNReal.tsum_comp_le_tsum_of_injective hi _)
      simp only [S13.fiberMass, hL o ho v.1 v.2, ite_true]
    have h2 : S13.fiberMass F P 1 0 o = gw P o := by simp only [S13.fiberMass, ho, ite_true]
    have h3 : 0 < c * P ^ Module.finrank ℤ L := by positivity
    have h4 : c⁻¹ * (P ^ Module.finrank ℤ L)⁻¹ = (c * P ^ Module.finrank ℤ L)⁻¹ := by
      rw [mul_inv]
    rw [h2, h4, ENNReal.ofReal_inv_of_pos h3, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff hpos.ne' hfin.ne, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h3).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 h1
  · simp [S13.fiberMass, ho]

/-- Setting the rows of S to zero loses at most |S| in the rank. -/
theorem zero_rows {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (S : Finset (Fin d)) :
    ∃ L' : Submodule ℤ (Fin d → ℤ), (∀ v ∈ L', v ∈ L ∧ ∀ i ∈ S, v i = 0) ∧
      Module.finrank ℤ L ≤ Module.finrank ℤ L' + S.card := by
  let φ : L →ₗ[ℤ] (S → ℤ) := (LinearMap.funLeft ℤ ℤ (fun i : S => i.1)).comp L.subtype
  refine ⟨(LinearMap.ker φ).map L.subtype, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2, fun i hi => congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩⟩
  · have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [φ.quotKerEquivRange.finrank_eq] at h1
    have h2 : Module.finrank ℤ (LinearMap.range φ) ≤ S.card := by
      refine (Submodule.finrank_le _).trans ?_
      simp
    have h3 : Module.finrank ℤ ((LinearMap.ker φ).map L.subtype) =
        Module.finrank ℤ (LinearMap.ker φ) :=
      (Submodule.equivMapOfInjective L.subtype L.injective_subtype _).finrank_eq.symm
    omega

end CriticalFK.P1430
