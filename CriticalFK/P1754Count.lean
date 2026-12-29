import CriticalFK.P1428Algebra
import CriticalFK.P1431Sums

/-! P1754: points of a lattice in a ball of radius B·P and in a slab of width η·P around a hyperplane. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open P1428

/-- Indicator of |x| ≤ Y. -/
def ind (x Y : ℝ) : ℝ≥0∞ := if |x| ≤ Y then 1 else 0

/-- Integers in an interval of length 2Y. -/
theorem interval_count (d Y : ℝ) (hY : 0 ≤ Y) :
    ∑' n : ℤ, ind ((n : ℝ) + d) Y ≤ ENNReal.ofReal (2 * Y + 1) := by
  let S := Finset.Icc ⌈-Y - d⌉ ⌊Y - d⌋
  have h : ∀ n : ℤ, |(n : ℝ) + d| ≤ Y → n ∈ S := fun n hn => by
    obtain ⟨h1, h2⟩ := abs_le.1 hn
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  unfold ind
  rw [tsum_eq_sum (s := S) fun n hn => ite_eq_right fun h1 => hn (h n h1)]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun n _ => by split_ifs <;> simp).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Int.card_Icc]
  have h1 := Int.floor_le (Y - d)
  have h2 := Int.le_ceil (-Y - d)
  by_cases h3 : 0 ≤ ⌊Y - d⌋ + 1 - ⌈-Y - d⌉
  · have h4 : ((⌊Y - d⌋ + 1 - ⌈-Y - d⌉).toNat : ℝ) = ((⌊Y - d⌋ + 1 - ⌈-Y - d⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h3
    rw [h4]; push_cast; linarith
  · rw [Int.toNat_of_nonpos (by omega)]; push_cast; linarith

/-- Coordinates: a box and one linear inequality with a nonzero coefficient. -/
theorem box_count {r : ℕ} (f : Fin r → ℝ) (i₀ : Fin r) (hf : f i₀ ≠ 0) (X Y : ℝ) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) :
    ∑' n : Fin r → ℤ, (if (∀ i, |(n i : ℝ)| ≤ X) ∧ |∑ i, (n i : ℝ) * f i| ≤ Y then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 * (Y / |f i₀|) + 1) * ENNReal.ofReal (2 * X + 1) ^ (r - 1) := by
  let J := {i : Fin r // i ≠ i₀}
  let e := Equiv.funSplitAt i₀ ℤ
  have hf0 : 0 < |f i₀| := abs_pos.2 hf
  let g : ℤ × (J → ℤ) → ℝ≥0∞ := fun z =>
    (∏ i : J, ind ((z.2 i : ℝ) + 0) X) *
      ind ((z.1 : ℝ) + (∑ i : J, (z.2 i : ℝ) * f i.1) / f i₀) (Y / |f i₀|)
  have h1 : ∀ n : Fin r → ℤ,
      (if (∀ i, |(n i : ℝ)| ≤ X) ∧ |∑ i, (n i : ℝ) * f i| ≤ Y then (1 : ℝ≥0∞) else 0) ≤ g (e n) := by
    intro n
    split_ifs with h
    · obtain ⟨h2, h3⟩ := h
      have e1 : (e n).1 = n i₀ := rfl
      have e2 : ∀ i : J, (e n).2 i = n i.1 := fun i => rfl
      have h4 : ∏ i : J, ind (((e n).2 i : ℝ) + 0) X = 1 :=
        Finset.prod_eq_one fun i _ => by rw [e2, add_zero, ind, ite_eq_left (h2 _)]
      have h5 : (∑ i, (n i : ℝ) * f i) = f i₀ * ((n i₀ : ℝ) + (∑ i : J, (n i.1 : ℝ) * f i.1) / f i₀) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have : ∑ i ∈ Finset.univ.erase i₀, (n i : ℝ) * f i = ∑ i : J, (n i.1 : ℝ) * f i.1 := by
          rw [← Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (fun i => by simp)
            fun i => (n i : ℝ) * f i]
        rw [this]; field_simp
      have h6 : |(n i₀ : ℝ) + (∑ i : J, (n i.1 : ℝ) * f i.1) / f i₀| ≤ Y / |f i₀| := by
        rw [le_div_iff₀ hf0, mul_comm, ← abs_mul, ← h5]; exact h3
      have h7 : g (e n) = 1 * 1 := by
        simp only [g]
        rw [h4]
        simp only [e1, e2]
        rw [ind, ite_eq_left h6]
      rw [h7, one_mul]
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [e.tsum_eq g, ENNReal.tsum_prod', ENNReal.tsum_comm]
  have hYf : 0 ≤ Y / |f i₀| := div_nonneg hY hf0.le
  have h8 : ∀ z : J → ℤ, ∑' m : ℤ, g (m, z) ≤
      (∏ i : J, ind ((z i : ℝ) + 0) X) *
        ENNReal.ofReal (2 * (Y / |f i₀|) + 1) := fun z => by
    have h9 : ∀ m : ℤ, g (m, z) = (∏ i : J, ind ((z i : ℝ) + 0) X) *
        ind ((m : ℝ) + (∑ i : J, (z i : ℝ) * f i.1) / f i₀) (Y / |f i₀|) := fun m => rfl
    rw [tsum_congr h9, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (interval_count _ _ hYf) _
  refine (ENNReal.tsum_le_tsum h8).trans ?_
  rw [ENNReal.tsum_mul_right, mul_comm,
    P1431.tsum_pi fun (_ : J) (m : ℤ) => ind ((m : ℝ) + 0) X]
  refine mul_le_mul_right ?_ _
  refine (Finset.prod_le_prod fun _ _ => interval_count 0 X hX).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  simp [J, Fintype.card_subtype_compl]

/-- **Lattice points in a slab.** -/
theorem slab_count {k : ℕ} (N : Submodule ℤ (Fin k → ℤ)) (l : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (h0 : ∃ z ∈ N, l (ic z) ≠ 0) (B : ℝ) (hB : 0 ≤ B) :
    1 ≤ Module.finrank ℤ N ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ P η : ℝ, 1 ≤ P → 0 ≤ η →
      ∑' z : N, (if (∀ i, |(z.1 i : ℝ)| ≤ B * P) ∧ |l (ic z.1)| ≤ η * P then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C * (η * P + 1) * P ^ (Module.finrank ℤ N - 1)) := by
  let β := Module.finBasis ℤ N
  set r := Module.finrank ℤ N
  let f : Fin r → ℝ := fun i => l (ic (β i).1)
  have hval : ∀ z : N, l (ic z.1) = ∑ i, (β.repr z i : ℝ) * f i := by
    intro z
    have h1 : z.1 = ∑ i, β.repr z i • (β i).1 := by
      conv_lhs => rw [← β.sum_repr z]
      rw [Submodule.coe_sum]; rfl
    have h2 : ic z.1 = ∑ i, (β.repr z i : ℝ) • ic (β i).1 := by
      conv_lhs => rw [h1]
      change icL _ _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; rfl
    rw [h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨z, hz, h⟩ := h0
    exact h (by rw [hval ⟨z, hz⟩]; simp [hn])
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => by have := i₀.2; omega, ?_⟩
  -- the coordinates grow at most linearly
  let q : N →ₗ[ℤ] (Fin r → ℝ) := (icL _).comp β.equivFun.toLinearMap
  obtain ⟨g, hg⟩ := P1428.extend N q
  let W : ℝ := ∑ i, ∑ j, |g (Pi.single j 1) i|
  have hW : 0 ≤ W := by positivity
  have hco : ∀ (z : N) (X : ℝ), (∀ j, |(z.1 j : ℝ)| ≤ X) → ∀ i, |(β.repr z i : ℝ)| ≤ W * X := by
    intro z X hX i
    have hX0 : ∀ j, 0 ≤ X := fun j => (abs_nonneg _).trans (hX j)
    have e1 : (β.repr z i : ℝ) = g z.1 i := by rw [hg z]; rfl
    have e2 : g z.1 i = ∑ j, (z.1 j : ℝ) * g (Pi.single j 1) i := by
      rw [← ext_ic g z.1]
      simp only [P1428.ext, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ic]
      exact Finset.sum_congr rfl fun j _ => by congr!
    rw [e1, e2]
    calc _ ≤ ∑ j, |(z.1 j : ℝ) * g (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |g (Pi.single j 1) i| * X := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hX j) (abs_nonneg _)
      _ = (∑ j, |g (Pi.single j 1) i|) * X := (Finset.sum_mul _ _ _).symm
      _ ≤ W * X := by
          rcases isEmpty_or_nonempty (Fin k) with h | ⟨⟨j⟩⟩
          · simp [W]
          · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
              (f := fun i => ∑ j, |g (Pi.single j 1) i|) (fun i _ => by positivity)
              (Finset.mem_univ i)) (hX0 j)
  have hf0 : 0 < |f i₀| := abs_pos.2 hi₀
  refine ⟨(2 / |f i₀| + 1) * (2 * (W * B) + 1) ^ (r - 1), by positivity, fun P η hP hη => ?_⟩
  have hP0 : 0 < P := by linarith
  let G : (Fin r → ℤ) → ℝ≥0∞ := fun n =>
    if (∀ i, |(n i : ℝ)| ≤ W * (B * P)) ∧ |∑ i, (n i : ℝ) * f i| ≤ η * P then 1 else 0
  have h1 : ∀ z : N, (if (∀ i, |(z.1 i : ℝ)| ≤ B * P) ∧ |l (ic z.1)| ≤ η * P then (1 : ℝ≥0∞) else 0) ≤
      G (β.equivFun z) := by
    intro z
    split_ifs with h
    · simp only [G]
      rw [ite_eq_left ⟨hco z _ h.1, by have := h.2; rwa [hval z] at this⟩]
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans
    ((ENNReal.tsum_comp_le_tsum_of_injective β.equivFun.injective G).trans
      ((box_count f i₀ hi₀ _ _ (by positivity) (by positivity)).trans ?_))
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 2 * (η * P / |f i₀|) + 1 ≤ (2 / |f i₀| + 1) * (η * P + 1) := by
    have h3 : 0 ≤ 2 / |f i₀| := by positivity
    have h4 : 0 ≤ η * P := by positivity
    have h5 : 2 * (η * P / |f i₀|) = 2 / |f i₀| * (η * P) := by ring
    rw [h5]; nlinarith
  have h6 : 2 * (W * (B * P)) + 1 ≤ (2 * (W * B) + 1) * P := by nlinarith
  calc _ ≤ (2 / |f i₀| + 1) * (η * P + 1) * ((2 * (W * B) + 1) * P) ^ (r - 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end CriticalFK.P1754
