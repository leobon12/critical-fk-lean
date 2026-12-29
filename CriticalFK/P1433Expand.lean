import CriticalFK.P1433Second
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable

/-! P1433: the expansion of Faber and Schauder in the parameter of a smooth family of functions. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1433

/-- The dyadic interval of level j which contains s, and the place of s in it. -/
def cell (j : ℕ) (s : ℝ) : ℕ := ⌊2 ^ j * s⌋₊
def spot (j : ℕ) (s : ℝ) : ℝ := 2 ^ j * s - cell j s
def interp (φ : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (1 - spot j s) * φ (cell j s / 2 ^ j) + spot j s * φ ((cell j s + 1) / 2 ^ j)
def hat (j : ℕ) (s : ℝ) : ℝ := 2 * min (spot j s) (1 - spot j s)
def mid (j i : ℕ) : ℝ := (2 * i + 1) / 2 ^ (j + 1)
def coef (φ : ℝ → ℝ) (j i : ℕ) : ℝ :=
  -(1 / 2) * (φ (mid j i + 1 / 2 ^ (j + 1)) + φ (mid j i - 1 / 2 ^ (j + 1)) - 2 * φ (mid j i))

variable {s : ℝ}

theorem spot_mem (hs : 0 ≤ s) (j : ℕ) : 0 ≤ spot j s ∧ spot j s < 1 := by
  have h1 := Nat.floor_le (show 0 ≤ 2 ^ j * s by positivity)
  have h2 := Nat.lt_floor_add_one (2 ^ j * s)
  unfold spot cell
  constructor <;> linarith

theorem cell_lt (hs : s ∈ Ico (0 : ℝ) 1) (j : ℕ) : cell j s < 2 ^ j := by
  unfold cell
  rw [Nat.floor_lt (by have := hs.1; positivity)]
  push_cast
  have : (0 : ℝ) < 2 ^ j := by positivity
  nlinarith [hs.2]

theorem hat_mem (hs : 0 ≤ s) (j : ℕ) : 0 ≤ hat j s ∧ hat j s ≤ 1 := by
  obtain ⟨h1, h2⟩ := spot_mem hs j
  unfold hat
  rcases min_cases (spot j s) (1 - spot j s) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;> linarith

theorem interp_succ (φ : ℝ → ℝ) (hs : 0 ≤ s) (j : ℕ) :
    interp φ (j + 1) s - interp φ j s = hat j s * coef φ j (cell j s) := by
  obtain ⟨h1, h2⟩ := spot_mem hs j
  have hx : 2 ^ j * s = cell j s + spot j s := by unfold spot; ring
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have el : mid j (cell j s) - 1 / 2 ^ (j + 1) = cell j s / 2 ^ j := by
    unfold mid; field_simp; ring
  have er : mid j (cell j s) + 1 / 2 ^ (j + 1) = (cell j s + 1) / 2 ^ j := by
    unfold mid; field_simp; ring
  by_cases h : spot j s < 1 / 2
  · have c : cell (j + 1) s = 2 * cell j s := by
      unfold cell at hx ⊢
      rw [Nat.floor_eq_iff (by positivity)]
      push_cast
      constructor <;> rw [pow_succ] <;> nlinarith
    have t : spot (j + 1) s = 2 * spot j s := by
      rw [spot, c, pow_succ]; push_cast; linarith
    have a1 : ((cell (j + 1) s : ℕ) : ℝ) / 2 ^ (j + 1) = cell j s / 2 ^ j := by
      rw [c]; push_cast; field_simp; ring
    have a2 : ((cell (j + 1) s : ℕ) + 1 : ℝ) / 2 ^ (j + 1) = mid j (cell j s) := by
      rw [c]; push_cast; rfl
    unfold interp coef hat
    rw [a1, a2, t, el, er, min_eq_left (by linarith)]
    ring
  · have c : cell (j + 1) s = 2 * cell j s + 1 := by
      unfold cell at hx ⊢
      rw [Nat.floor_eq_iff (by positivity)]
      push_cast
      constructor <;> rw [pow_succ] <;> nlinarith
    have t : spot (j + 1) s = 2 * spot j s - 1 := by
      rw [spot, c, pow_succ]; push_cast; linarith
    have a1 : ((cell (j + 1) s : ℕ) : ℝ) / 2 ^ (j + 1) = mid j (cell j s) := by
      rw [c]; push_cast; rfl
    have a2 : ((cell (j + 1) s : ℕ) + 1 : ℝ) / 2 ^ (j + 1) = (cell j s + 1) / 2 ^ j := by
      rw [c]; push_cast; field_simp; ring
    unfold interp coef hat
    rw [a1, a2, t, el, er, min_eq_right (by linarith)]
    ring

theorem interp_tendsto {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : 0 ≤ s) :
    Tendsto (fun j => interp φ j s) atTop (𝓝 (φ s)) := by
  have hz : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ea : ∀ j, (cell j s : ℝ) / 2 ^ j = s - spot j s * (1 / 2) ^ j := by
    intro j; unfold spot; rw [div_pow, one_pow]; field_simp; ring
  have eb : ∀ j, ((cell j s : ℝ) + 1) / 2 ^ j = s + (1 - spot j s) * (1 / 2) ^ j := by
    intro j; unfold spot; rw [div_pow, one_pow]; field_simp; ring
  have b1 : ∀ c : ℕ → ℝ, (∀ j, 0 ≤ c j ∧ c j ≤ 1) → Tendsto (fun j => c j * (1 / 2) ^ j) atTop (𝓝 0) := by
    intro c hc
    refine squeeze_zero (fun j => mul_nonneg (hc j).1 (by positivity)) (fun j => ?_) hz
    exact mul_le_of_le_one_left (by positivity) (hc j).2
  have ha : Tendsto (fun j => φ ((cell j s : ℝ) / 2 ^ j)) atTop (𝓝 (φ s)) := by
    refine (hφ.tendsto s).comp ?_
    simp only [ea]
    simpa using (tendsto_const_nhds (x := s)).sub (b1 _ fun j => ⟨(spot_mem hs j).1, (spot_mem hs j).2.le⟩)
  have hb : Tendsto (fun j => φ (((cell j s : ℝ) + 1) / 2 ^ j)) atTop (𝓝 (φ s)) := by
    refine (hφ.tendsto s).comp ?_
    simp only [eb]
    simpa using (tendsto_const_nhds (x := s)).add
      (b1 (fun j => 1 - spot j s) fun j => ⟨by linarith [(spot_mem hs j).2], by linarith [(spot_mem hs j).1]⟩)
  have hd : Tendsto (fun j => spot j s * (φ (((cell j s : ℝ) + 1) / 2 ^ j) - φ ((cell j s : ℝ) / 2 ^ j)))
      atTop (𝓝 0) := by
    have h0 := (hb.sub ha).abs
    rw [sub_self, abs_zero] at h0
    refine squeeze_zero_norm (fun j => ?_) h0
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (spot_mem hs j).1]; exact (spot_mem hs j).2.le
  have := ha.add hd
  rw [add_zero] at this
  refine this.congr fun j => ?_
  unfold interp; ring

/-- The sum over the levels. -/
theorem levels {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : φ 0 = 0) (h1 : φ 1 = 0) (hs : s ∈ Ico (0 : ℝ) 1)
    (hS : Summable fun j => hat j s * coef φ j (cell j s)) :
    HasSum (fun j => hat j s * coef φ j (cell j s)) (φ s) := by
  have e : ∀ n, ∑ j ∈ Finset.range n, hat j s * coef φ j (cell j s) = interp φ n s := by
    intro n
    have hz : interp φ 0 s = 0 := by
      have : cell 0 s = 0 := by have := cell_lt hs 0; simpa using this
      unfold interp; rw [this]; simp [h0, h1]
    rw [← sub_zero (interp φ n s), ← hz, ← Finset.sum_range_sub (fun j => interp φ j s)]
    exact Finset.sum_congr rfl fun j _ => (interp_succ φ hs.1 j).symm
  have := hS.hasSum.tendsto_sum_nat
  simp only [e] at this
  exact (tendsto_nhds_unique this (interp_tendsto hφ hs.1)) ▸ hS.hasSum

abbrev Idx := Σ j : ℕ, Fin (2 ^ j)

theorem idx_summable (C : ℝ) (hC : 0 ≤ C) :
    Summable fun p : Idx => (3 / 2 : ℝ) ^ p.1 * (C * (1 / 2 ^ (p.1 + 1)) ^ 2) := by
  refine (summable_sigma_of_nonneg fun p => by positivity).2 ⟨fun j => Summable.of_finite, ?_⟩
  have e : ∀ j : ℕ, ∑' _i : Fin (2 ^ j), (3 / 2 : ℝ) ^ j * (C * (1 / 2 ^ (j + 1)) ^ 2) = C / 4 * (3 / 4) ^ j := by
    intro j
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have e4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    rw [div_pow, div_pow, div_pow, e4, pow_succ]
    field_simp
    rw [pow_succ]; ring
  simp only [e]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem expansion {F : ℝ × ℂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (h0 : ∀ w, F (0, w) = 0) (h1 : ∀ w, F (1, w) = 0) :
    ∃ (b : ℕ → ℂ → ℝ) (v : ℕ → ℕ → ℝ), (∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) ∧
      (∀ n w, (∀ s, F (s, w) = 0) → b n w = 0) ∧ (∀ k, Summable (v k)) ∧
      (∀ k n w, ‖iteratedFDeriv ℝ k (b n) w‖ ≤ v k n) ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∃ d : ℕ → ℝ, Summable (fun n => |d n|) ∧ ∀ w, HasSum (fun n => d n * b n w) (F (s, w)) := by
  have : Infinite Idx := Infinite.of_injective (fun j : ℕ => (⟨j, ⟨0, by positivity⟩⟩ : Idx)) fun a b h => by
    exact congrArg Sigma.fst h
  obtain ⟨_⟩ := nonempty_denumerable Idx
  let e : ℕ ≃ Idx := (Denumerable.eqv Idx).symm
  let B : Idx → ℂ → ℝ := fun p w => (3 / 2) ^ p.1 * coef (fun s => F (s, w)) p.1 p.2
  choose C hC hb using fun k => slice_bound hF hc k
  let V : ℕ → Idx → ℝ := fun k p => (3 / 2 : ℝ) ^ p.1 * (C k * (1 / 2 ^ (p.1 + 1)) ^ 2)
  let J : Idx → ℂ → ℝ := fun p w => F (mid p.1 p.2 + 1 / 2 ^ (p.1 + 1), w) + F (mid p.1 p.2 - 1 / 2 ^ (p.1 + 1), w) -
    2 * F (mid p.1 p.2, w)
  have hsl : ∀ m : ℝ, ContDiff ℝ (⊤ : ℕ∞) fun w => F (m, w) := fun m => hF.comp (contDiff_const.prodMk contDiff_id)
  have hJ : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (J p) := fun p => ((hsl _).add (hsl _)).sub (contDiff_const.mul (hsl _))
  have hBJ : ∀ p, B p = ((3 / 2 : ℝ) ^ p.1 * -(1 / 2)) • J p := by
    intro p; funext w; simp only [B, J, coef, Pi.smul_apply, smul_eq_mul]; ring
  have hB : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (B p) := fun p => by
    rw [hBJ]; exact (contDiff_const (c := (3 / 2 : ℝ) ^ p.1 * -(1 / 2))).mul (hJ p)
  have hBV : ∀ k p w, ‖iteratedFDeriv ℝ k (B p) w‖ ≤ V k p := by
    intro k p w
    rw [hBJ, iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (R := ℝ) (f := J p) (i := k) ((hJ p).of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul]
    have a := hb k (mid p.1 p.2) (1 / 2 ^ (p.1 + 1)) w
    have a2 : ‖(3 / 2 : ℝ) ^ p.1 * -(1 / 2)‖ ≤ (3 / 2) ^ p.1 := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (by norm_num)
    exact mul_le_mul a2 a (norm_nonneg _) (by positivity)
  have hVs : ∀ k, Summable (V k) := fun k => idx_summable (C k) (hC k)
  refine ⟨fun n => B (e n), fun k n => V k (e n), fun n => hB _, ?_, fun k => (e.summable_iff (f := V k)).2 (hVs k),
    fun k n w => hBV _ _ _, ?_⟩
  · intro n w h; simp [B, coef, h]
  intro s hs
  let D : Idx → ℝ := fun p => if (p.2 : ℕ) = cell p.1 s then (2 / 3) ^ p.1 * hat p.1 s else 0
  have hD0 : ∀ p, 0 ≤ D p := fun p => by
    dsimp only [D]; split_ifs
    · exact mul_nonneg (by positivity) (hat_mem hs.1 _).1
    · exact le_rfl
  have hD1 : ∀ p, D p ≤ 1 := fun p => by
    dsimp only [D]; split_ifs
    · exact (mul_le_of_le_one_right (by positivity) (hat_mem hs.1 _).2).trans (pow_le_one₀ (by norm_num) (by norm_num))
    · exact zero_le_one
  have one : ∀ (g : ℕ → ℕ → ℝ) (j : ℕ), HasSum (fun i : Fin (2 ^ j) => D ⟨j, i⟩ * g j i)
      ((2 / 3) ^ j * hat j s * g j (cell j s)) := by
    intro g j
    have := hasSum_single (f := fun i : Fin (2 ^ j) => D ⟨j, i⟩ * g j i) ⟨cell j s, cell_lt hs j⟩ (fun i hi => by
      have : ¬ (i : ℕ) = cell j s := fun h => hi (Fin.ext h)
      simp [D, this])
    simpa [D] using this
  have hDs : Summable D := by
    refine (summable_sigma_of_nonneg hD0).2 ⟨fun j => Summable.of_finite, ?_⟩
    have e1 : ∀ j, ∑' i : Fin (2 ^ j), D ⟨j, i⟩ = (2 / 3) ^ j * hat j s := fun j => by
      have := (one (fun _ _ => 1) j).tsum_eq
      simpa using this
    simp only [e1]
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hat_mem hs.1 _).1)
      (fun j => mul_le_of_le_one_right (by positivity) (hat_mem hs.1 _).2)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
  refine ⟨fun n => D (e n), ?_, fun w => ?_⟩
  · simp only [abs_of_nonneg (hD0 _)]; exact (e.summable_iff (f := D)).2 hDs
  · refine (e.hasSum_iff (f := fun p => D p * B p w)).2 ?_
    have hS : Summable fun p => D p * B p w := by
      refine Summable.of_norm_bounded (hVs 0) fun p => ?_
      have := hBV 0 p w
      rw [norm_iteratedFDeriv_zero] at this
      rw [norm_mul, Real.norm_of_nonneg (hD0 p)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hD1 p)).trans this
    have e2 : ∀ j, HasSum (fun i : Fin (2 ^ j) => D ⟨j, i⟩ * B ⟨j, i⟩ w)
        (hat j s * coef (fun s => F (s, w)) j (cell j s)) := fun j => by
      convert one (fun j i => (3 / 2) ^ j * coef (fun s => F (s, w)) j i) j using 1
      have : ((2 : ℝ) / 3) ^ j * (3 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-(hat j s * coef (fun s => F (s, w)) j (cell j s))) * this
    have hS2 := hS.hasSum.sigma e2
    have hl := levels (φ := fun s => F (s, w)) (hF.continuous.comp (by fun_prop)) (h0 w) (h1 w) hs hS2.summable
    rw [← hS2.unique hl]
    exact hS.hasSum

end CriticalFK.P1433
