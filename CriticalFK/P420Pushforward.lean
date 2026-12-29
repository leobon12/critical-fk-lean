import CriticalFK.P420RawBins
import CriticalFK.P419Words

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P420

def pushWeight {Ω Ξ : Type*} (q : Ω → ℝ≥0∞) (f : Ω → Ξ) (y : Ξ) : ℝ≥0∞ :=
  ∑' x, if f x = y then q x else 0

theorem pushWeight_integral {Ω Ξ : Type*} (q : Ω → ℝ≥0∞) (f : Ω → Ξ)
    (F : Ξ → ℝ≥0∞) :
    (∑' x, q x * F (f x)) = ∑' y, pushWeight q f y * F y := by
  unfold pushWeight
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy
    simp [Ne.symm hy]

theorem pushWeight_support {Ω Ξ : Type*} (q : Ω → ℝ≥0∞) (f : Ω → Ξ)
    (P : Ξ → Prop) (h : ∀ x, P (f x)) {y : Ξ} (hy : ¬P y) :
    pushWeight q f y = 0 := by
  have hh (x : Ω) : f x ≠ y := by intro he; exact hy (he ▸ h x)
  simp [pushWeight, hh]

theorem tsum_pi_prod {ι : Type*} [Fintype ι] {A : ι → Type*}
    (q : ∀ i, A i → ℝ≥0∞) :
    (∑' x : ∀ i, A i, ∏ i, q i (x i)) = ∏ i, ∑' a, q i a := by
  let e := Fintype.equivFin ι
  have h := F10.tsum_prod_fin (Fintype.card ι) (fun j => A (e.symm j))
    (fun j a => q (e.symm j) a)
  rw [← (Equiv.piCongrLeft' A e).tsum_eq] at h
  rw [← e.symm.prod_comp]
  refine Eq.trans ?_ h
  apply tsum_congr
  intro x
  rw [← e.symm.prod_comp]
  rfl

theorem pushWeight_pi {ι : Type*} [Fintype ι] {A B : ι → Type*}
    (q : ∀ i, A i → ℝ≥0∞) (f : ∀ i, A i → B i) (y : ∀ i, B i) :
    pushWeight (fun x : ∀ i, A i => ∏ i, q i (x i))
      (fun x i => f i (x i)) y = ∏ i, pushWeight (q i) (f i) (y i) := by
  unfold pushWeight
  rw [← tsum_pi_prod]
  apply tsum_congr
  intro x
  by_cases h : (fun i => f i (x i)) = y
  · have hh (i) : f i (x i) = y i := congrFun h i
    simp [h, hh]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, f i (x i) ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def rangeBin (a r : ℝ) : ℕ :=
  if h : 0 < a ∧ 0 ≤ r then (P419.DyadicBinPartition_of a r h.1 h.2).exists.choose else 0

theorem rangeBin_spec {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    F10.InRangeBin a r (rangeBin a r) := by
  unfold rangeBin
  rw [dif_pos ⟨ha, hr⟩]
  exact (P419.DyadicBinPartition_of a r ha hr).exists.choose_spec

theorem rangeBin_eq_iff {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (k : ℕ) :
    rangeBin a r = k ↔ F10.InRangeBin a r k := by
  constructor
  · rintro rfl
    exact rangeBin_spec ha hr
  · intro hk
    exact (P419.DyadicBinPartition_of a r ha hr).unique (rangeBin_spec ha hr) hk

def pairRead {n : ℕ} (v : Fin n → Fin 2 × ℤ) :
    (Fin 2 → ℤ) × (Fin 2 → ℕ) :=
  (fun a => F10.partialSum (S22.shellCoordinate v a 1) n,
   fun a => rangeBin (F10.chunkScale n) (F10.oscillation (S22.shellCoordinate v a 1)))

theorem pairRead_eq_iff {n : ℕ} (hn : 4 ≤ n) (v : Fin n → Fin 2 × ℤ)
    (y : Fin 2 → ℤ) (k : Fin 2 → ℕ) :
    pairRead v = (y,k) ↔ PairFits y k v := by
  have hp : 0 < F10.chunkScale n := P421.scale_pos
    (by exact_mod_cast (show 1 < n by omega))
  simp only [pairRead, Prod.mk.injEq, funext_iff, PairFits, P419.Fits]
  constructor
  · rintro ⟨he, hb⟩ a
    exact ⟨he a, (rangeBin_eq_iff hp (P419.oscillation_nonneg _) _).mp (hb a)⟩
  · intro h
    exact ⟨fun a => (h a).1, fun a =>
      (rangeBin_eq_iff hp (P419.oscillation_nonneg _) _).mpr (h a).2⟩

theorem pairRead_weight {n : ℕ} (hn : 4 ≤ n) (y : Fin 2 → ℤ) (k : Fin 2 → ℕ) :
    pushWeight (fun v : Fin n → Fin 2 × ℤ => ∏ i, P419.stepWeight (v i))
      pairRead (y,k) = pairChunkMass n y k := by
  rw [← raw_pair_bins]
  unfold pushWeight S21.rawIntegral
  apply tsum_congr
  intro v
  rw [pairRead_eq_iff hn]
  by_cases h : PairFits y k v <;> simp [h, P419.stepWeight]

theorem pairRead_support {n : ℕ} (hn : 4 ≤ n) (v : Fin n → Fin 2 × ℤ) (a : Fin 2) :
    |((pairRead v).1 a : ℝ)| ≤ (2 : ℝ)^((pairRead v).2 a)*F10.chunkScale n := by
  have h := (pairRead_eq_iff hn v (pairRead v).1 (pairRead v).2).mp rfl a
  have he := P419.natAbs_le_oscillation (S22.shellCoordinate v a 1)
    (t := n) (u := 0) (le_refl _) (by omega)
  have hb := h.2.1
  simp only [F10.partialSum_zero, sub_zero, Nat.cast_natAbs,
    Int.cast_abs] at he
  exact he.trans hb

end CriticalFK.P420
