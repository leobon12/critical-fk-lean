import CriticalFK.P1302CosetLow

/-! P884: the discrete Gaussian on a coset of a fixed integer lattice, uniformly in the position of
the coset. Shifting by a lattice vector gives an exact exponential moment, so the products with the
lattice vectors are of order P, however far the coset is from zero. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P884

variable {d : ℕ}

/-- The product of two integer vectors, as a real number. -/
def dot (v o : Fin d → ℤ) : ℝ := ∑ i, (v i : ℝ) * (o i : ℝ)

/-- The weight of the whole fiber. -/
def total (F : Set (Fin d → ℤ)) (P : ℝ) : ℝ≥0∞ := ∑' o, S13.fiberMass F P 1 0 o

/-- F is invariant under the lattice L. -/
def Inv (L : Submodule ℤ (Fin d → ℤ)) (F : Set (Fin d → ℤ)) : Prop :=
  ∀ o ∈ F, ∀ v ∈ L, o + v ∈ F

theorem weight_eq (P : ℝ) (o : Fin d → ℤ) : S13.gaussianWeight P 1 0 o =
    ENNReal.ofReal (Real.exp (-(∑ i, (o i : ℝ) ^ 2) / (2 * P ^ 2))) := by
  unfold S13.gaussianWeight
  congr 2
  simp only [Pi.zero_apply, sub_zero, div_pow, one_pow, mul_one]
  rw [← Finset.sum_div]
  ring

theorem sq_shift (N : ℕ) (v o : Fin d → ℤ) : ∑ i, (((o - (N : ℤ) • v) i : ℤ) : ℝ) ^ 2 =
    ∑ i, (o i : ℝ) ^ 2 - 2 * N * dot v o + N ^ 2 * ∑ i, (v i : ℝ) ^ 2 := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Exact exponential moment: the shift by a lattice vector preserves the fiber. -/
theorem moment {L : Submodule ℤ (Fin d → ℤ)} {F : Set (Fin d → ℤ)} (hF : Inv L F)
    {v : Fin d → ℤ} (hv : v ∈ L) {P : ℝ} (hP : 0 < P) (N : ℕ) :
    ∑' o, S13.fiberMass F P 1 0 o * ENNReal.ofReal (Real.exp (N * dot v o / P ^ 2)) =
      ENNReal.ofReal (Real.exp (N ^ 2 * (∑ i, (v i : ℝ) ^ 2) / (2 * P ^ 2))) * total F P := by
  have hNv : (N : ℤ) • v ∈ L := L.smul_mem _ hv
  rw [total, ← (Equiv.subRight ((N : ℤ) • v)).tsum_eq (S13.fiberMass F P 1 0), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun o => ?_
  have hm : o - (N : ℤ) • v ∈ F ↔ o ∈ F := by
    constructor
    · intro h; simpa using hF _ h _ hNv
    · intro h; simpa [sub_eq_add_neg] using hF _ h _ (L.neg_mem hNv)
  rw [Equiv.subRight_apply]
  by_cases h : o ∈ F
  · simp only [S13.fiberMass, h, hm.2 h, ite_true]
    rw [weight_eq, weight_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, sq_shift]
    congr 2
    field_simp
    ring
  · rw [S13.fiberMass, S13.fiberMass, ite_eq_right h, ite_eq_right fun k => h (hm.1 k)]
    simp

theorem one_side {L : Submodule ℤ (Fin d → ℤ)} {F : Set (Fin d → ℤ)} (hF : Inv L F)
    {v : Fin d → ℤ} (hv : v ∈ L) {P : ℝ} (hP : 1 ≤ P) {K : ℝ} (hK : 0 ≤ K) :
    ∑' o, {o | K * P < dot v o}.indicator (S13.fiberMass F P 1 0) o ≤
      ENNReal.ofReal (Real.exp ((∑ i, (v i : ℝ) ^ 2) / 2 - K / 2)) * total F P := by
  have hP0 : 0 < P := by linarith
  set N := ⌊P⌋₊
  have hN1 : (N : ℝ) ≤ P := Nat.floor_le hP0.le
  have hN2 : P / 2 ≤ N := by
    have h1 := Nat.lt_floor_add_one P
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.floor_pos.2 hP
    linarith
  set S := ∑ i, (v i : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∀ o, {o | K * P < dot v o}.indicator (S13.fiberMass F P 1 0) o ≤
      ENNReal.ofReal (Real.exp (-K / 2)) *
        (S13.fiberMass F P 1 0 o * ENNReal.ofReal (Real.exp (N * dot v o / P ^ 2))) := by
    intro o
    by_cases h : K * P < dot v o
    · rw [indicator_of_mem (show o ∈ {o | K * P < dot v o} from h), mul_left_comm,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine le_mul_of_one_le_right' ?_
      rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
      have h2 : K / 2 ≤ N * dot v o / P ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc K / 2 * P ^ 2 = P / 2 * (K * P) := by ring
          _ ≤ N * dot v o := mul_le_mul hN2 h.le (by positivity) (by positivity)
      linarith
    · rw [indicator_of_notMem (show o ∉ {o | K * P < dot v o} from h)]; exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, moment hF hv hP0, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  have h3 : (N : ℝ) ^ 2 * S / (2 * P ^ 2) ≤ S / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (N : ℝ) ^ 2 ≤ P ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this hS0]
  linarith

theorem two_sides {L : Submodule ℤ (Fin d → ℤ)} {F : Set (Fin d → ℤ)} (hF : Inv L F)
    {v : Fin d → ℤ} (hv : v ∈ L) {P : ℝ} (hP : 1 ≤ P) {K : ℝ} (hK : 0 ≤ K) :
    ∑' o, {o | K * P < |dot v o|}.indicator (S13.fiberMass F P 1 0) o ≤
      ENNReal.ofReal (2 * Real.exp ((∑ i, (v i : ℝ) ^ 2) / 2 - K / 2)) * total F P := by
  have h1 := one_side hF hv hP hK
  have h2 := one_side hF (L.neg_mem hv) hP hK
  have hn : ∀ o, dot (-v) o = -dot v o := fun o => by simp [dot]
  simp only [Pi.neg_apply, Int.cast_neg, neg_sq, hn] at h2
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, add_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases h : K * P < |dot v o|
  · rw [indicator_of_mem (show o ∈ {o | K * P < |dot v o|} from h)]
    rcases lt_abs.1 h with h | h
    · rw [indicator_of_mem (show o ∈ {o | K * P < dot v o} from h)]; exact le_self_add
    · rw [indicator_of_mem (show o ∈ {o | K * P < -dot v o} from h)]; exact le_add_self
  · rw [indicator_of_notMem (show o ∉ {o | K * P < |dot v o|} from h)]; exact zero_le

theorem atomic_set {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (E : Set A) : S13.atomicLaw w E = ∑' a, E.indicator w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ E.to_countable.measurableSet]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ E <;> simp [h, Measure.dirac_apply' _ E.to_countable.measurableSet]

/-- The normalized Gaussian on the fiber; an empty fiber gives the atom at zero. -/
def law (F : Set (Fin d → ℤ)) (P : ℝ) : Measure (Fin d → ℤ) :=
  S13.normalizeOr 0 (S13.atomicLaw (S13.fiberMass F P 1 0))

theorem law_set {F : Set (Fin d → ℤ)} (hF : F.Nonempty) {P : ℝ} (hP : 0 < P)
    (E : Set (Fin d → ℤ)) :
    law F P E = (total F P)⁻¹ * ∑' o, E.indicator (S13.fiberMass F P 1 0) o ∧
      total F P ≠ 0 ∧ total F P ≠ ∞ := by
  have e : S13.atomicLaw (S13.fiberMass F P 1 0) univ = total F P := P309.atomicLaw_univ _
  have h0 : total F P ≠ 0 := by rw [← e]; exact (P309.fiberMass_total_pos F hF P 1 0).ne'
  have h1 : total F P ≠ ∞ := by
    rw [← e]; exact (P309.fiberMass_total_lt_top F P 1 hP one_pos 0).ne
  refine ⟨?_, h0, h1⟩
  rw [law, S13.normalizeOr, e, ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, atomic_set,
    smul_eq_mul]

theorem law_empty (P : ℝ) : law (∅ : Set (Fin d → ℤ)) P = Measure.dirac 0 := by
  rw [law, S13.normalizeOr, ite_eq_left]
  left
  rw [P309.atomicLaw_univ]
  simp [S13.fiberMass]

/-- The region where finitely many lattice products are at most K P. -/
def tube {r : ℕ} (V : Fin r → Fin d → ℤ) (K P : ℝ) : Set (Fin d → ℤ) :=
  {o | ∀ a, |dot (V a) o| ≤ K * P}

/-- **The tube has probability near one, uniformly in the coset.** -/
theorem tube_law {r : ℕ} (V : Fin r → Fin d → ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : Submodule ℤ (Fin d → ℤ)), (∀ a, V a ∈ L) → ∀ P : ℝ, 1 ≤ P →
      ∀ F : Set (Fin d → ℤ), Inv L F → law F P (tube V K P)ᶜ ≤ ENNReal.ofReal δ := by
  have hlim : Filter.Tendsto (fun K : ℝ => ∑ a, 2 * Real.exp ((∑ i, (V a i : ℝ) ^ 2) / 2 - K / 2))
      Filter.atTop (nhds 0) := by
    have : ∀ a : Fin r, Filter.Tendsto (fun K : ℝ =>
        2 * Real.exp ((∑ i, (V a i : ℝ) ^ 2) / 2 - K / 2)) Filter.atTop (nhds 0) := by
      intro a
      have h := (Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot_add_const_left Filter.atTop
        ((∑ i, (V a i : ℝ) ^ 2) / 2) (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))))).const_mul 2
      simpa [Function.comp_def, sub_eq_add_neg] using h
    simpa using tendsto_finsetSum Finset.univ fun a _ => this a
  obtain ⟨K, hK, hK0⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨K, hK0, fun L hV P hP F hF => ?_⟩
  have hP0 : 0 < P := by linarith
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [law_empty, Measure.dirac_apply' _ (Set.to_countable _).measurableSet, indicator_of_notMem]
    · exact zero_le
    · rw [mem_compl_iff, not_not]
      intro a
      simp only [dot, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, abs_zero]
      positivity
  obtain ⟨h1, h2, h3⟩ := law_set hne hP0 (tube V K P)ᶜ
  have h4 : ∑' o, (tube V K P)ᶜ.indicator (S13.fiberMass F P 1 0) o ≤
      ENNReal.ofReal δ * total F P := by
    calc _ ≤ ∑' o, ∑ a, {o | K * P < |dot (V a) o|}.indicator (S13.fiberMass F P 1 0) o := by
          refine ENNReal.tsum_le_tsum fun o => ?_
          by_cases h : o ∈ (tube V K P)ᶜ
          · rw [indicator_of_mem h]
            obtain ⟨a, ha⟩ : ∃ a, K * P < |dot (V a) o| := by
              simpa [tube] using h
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a =>
              {o | K * P < |dot (V a) o|}.indicator (S13.fiberMass F P 1 0) o)
              (fun _ _ => zero_le) (Finset.mem_univ a))
            exact (indicator_of_mem (show o ∈ {o | K * P < |dot (V a) o|} from ha) _).symm
          · rw [indicator_of_notMem h]; exact zero_le
      _ = ∑ a, ∑' o, {o | K * P < |dot (V a) o|}.indicator (S13.fiberMass F P 1 0) o :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ a, ENNReal.ofReal (2 * Real.exp ((∑ i, (V a i : ℝ) ^ 2) / 2 - K / 2)) * total F P :=
          Finset.sum_le_sum fun a _ => two_sides hF (hV a) hP hK0.le
      _ ≤ _ := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hK.le) _
  rw [h1]
  calc _ ≤ (total F P)⁻¹ * (ENNReal.ofReal δ * total F P) := mul_le_mul_right h4 _
    _ = _ := by rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel h2 h3, mul_one]

end CriticalFK.P884
