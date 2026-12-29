import CriticalFK.P419Raw
import Mathlib.Data.Finset.Sort

/-! The thinned words of a two-sided word: exact count-conditioning identity. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P419

/-- Positions of a word which is zero off the range of an increasing map. -/
theorem fill_sum {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (x : Fin n → ℤ)
    (hx : ∀ i, (∀ j, f j ≠ i) → x i = 0) (t : ℕ) :
    F10.partialSum x t = ∑ j : Fin c, if (f j).val < t then x (f j) else 0 := by
  unfold F10.partialSum
  refine (Finset.sum_of_injOn f hf.injective.injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun i _ hi => ?_) (fun _ _ => rfl)).symm
  rw [hx i fun j hj => hi ⟨j, by simp, hj⟩, ite_self]

theorem fill_down {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (x : Fin n → ℤ)
    (hx : ∀ i, (∀ j, f j ≠ i) → x i = 0) (t : ℕ) :
    ∃ u ≤ c, F10.partialSum x t = F10.partialSum (fun j => x (f j)) u := by
  by_cases h : ∃ u, ∃ hu : u < c, t ≤ (f ⟨u, hu⟩).val
  · obtain ⟨hu, ht⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hu.le, ?_⟩
    rw [fill_sum f hf x hx, F10.partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (f j).val < t ↔ j.val < Nat.find h := by
      constructor
      · intro hj
        by_contra hc
        have h1 : f ⟨Nat.find h, hu⟩ ≤ f j := hf.monotone (by simpa [Fin.le_def] using hc)
        have h2 : (f ⟨Nat.find h, hu⟩).val ≤ (f j).val := h1
        omega
      · intro hj
        by_contra hc
        exact Nat.find_min h hj ⟨j.isLt, by simpa using hc⟩
    simp only [this]
  · push Not at h
    refine ⟨c, le_rfl, ?_⟩
    rw [fill_sum f hf x hx, F10.partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (h j.val j.isLt), ite_eq_left j.isLt]

theorem fill_up {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (x : Fin n → ℤ)
    (hx : ∀ i, (∀ j, f j ≠ i) → x i = 0) {u : ℕ} (hu : u ≤ c) :
    ∃ t ≤ n, F10.partialSum x t = F10.partialSum (fun j => x (f j)) u := by
  rcases hu.lt_or_eq with h | rfl
  · refine ⟨(f ⟨u, h⟩).val, (f ⟨u, h⟩).isLt.le, ?_⟩
    rw [fill_sum f hf x hx, F10.partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (f j).val < (f ⟨u, h⟩).val ↔ j.val < u := by
      rw [← Fin.lt_def, hf.lt_iff_lt, Fin.lt_def]
    simp only [this]
  · refine ⟨n, le_rfl, ?_⟩
    rw [fill_sum f hf x hx, F10.partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (f j).isLt, ite_eq_left j.isLt]

theorem fill_end {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (x : Fin n → ℤ)
    (hx : ∀ i, (∀ j, f j ≠ i) → x i = 0) :
    F10.partialSum x n = F10.partialSum (fun j => x (f j)) c := by
  rw [fill_sum f hf x hx, F10.partialSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (f j).isLt, ite_eq_left j.isLt]

theorem range_sup_le {n m : ℕ} (x : Fin n → ℤ) (v : Fin m → ℤ)
    (h : ∀ t ≤ n, ∃ u ≤ m, F10.partialSum x t = F10.partialSum v u) :
    F10.oscillation x ≤ F10.oscillation v := by
  unfold F10.oscillation
  refine Nat.cast_le.mpr (Finset.sup_le fun t ht => Finset.sup_le fun s hs => ?_)
  obtain ⟨t', ht', et⟩ := h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  obtain ⟨s', hs', es⟩ := h s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
  rw [et, es]
  exact (Finset.le_sup (f := fun u => (F10.partialSum v t' - F10.partialSum v u).natAbs)
    (Finset.mem_range.mpr (by omega : s' < m + 1))).trans
    (Finset.le_sup (f := fun t => (Finset.range (m + 1)).sup fun u =>
      (F10.partialSum v t - F10.partialSum v u).natAbs)
      (Finset.mem_range.mpr (by omega : t' < m + 1)))

theorem fill_oscillation {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (x : Fin n → ℤ)
    (hx : ∀ i, (∀ j, f j ≠ i) → x i = 0) :
    F10.oscillation x = F10.oscillation (fun j => x (f j)) :=
  le_antisymm (range_sup_le _ _ fun t _ => fill_down f hf x hx t)
    (range_sup_le _ _ fun _ hu => let ⟨t, ht, e⟩ := fill_up f hf x hx hu; ⟨t, ht, e.symm⟩)

/-- The times of one side, in increasing order. -/
def sideSet {n : ℕ} (σ : Fin n → Fin 2) (a : Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ i = a

def sideTimes {n : ℕ} (σ : Fin n → Fin 2) (a : Fin 2) : Fin (sideSet σ a).card → Fin n :=
  (sideSet σ a).orderEmbOfFin rfl

theorem sideTimes_side {n : ℕ} (σ : Fin n → Fin 2) (a : Fin 2) (j) : σ (sideTimes σ a j) = a :=
  (Finset.mem_filter.mp ((sideSet σ a).orderEmbOfFin_mem rfl j)).2

theorem sideTimes_surj {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    ∃ j, sideTimes σ (σ i) j = i := by
  have h : i ∈ Set.range ((sideSet σ (σ i)).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    simp [sideSet]
  exact h

/-- All times, sorted by side. -/
def sideEquiv {n : ℕ} (σ : Fin n → Fin 2) : (Σ a, Fin (sideSet σ a).card) ≃ Fin n :=
  Equiv.ofBijective (fun p => sideTimes σ p.1 p.2) (by
    constructor
    · rintro ⟨a, j⟩ ⟨b, k⟩ h
      have hab : a = b := by
        rw [← sideTimes_side σ a j, ← sideTimes_side σ b k]; exact congrArg σ h
      subst hab
      exact congrArg _ (((sideSet σ a).orderEmbOfFin rfl).injective h)
    · intro i
      obtain ⟨j, hj⟩ := sideTimes_surj σ i
      exact ⟨⟨σ i, j⟩, hj⟩)

/-- A word of increments read as its two thinned words. -/
def thinEquiv {n : ℕ} (σ : Fin n → Fin 2) :
    (Fin n → ℤ) ≃ ((a : Fin 2) → Fin (sideSet σ a).card → ℤ) :=
  ((sideEquiv σ).symm.arrowCongr (Equiv.refl ℤ)).trans
    (Equiv.piCurry (fun a (_ : Fin (sideSet σ a).card) => ℤ))

theorem thinEquiv_apply {n : ℕ} (σ : Fin n → Fin 2) (z : Fin n → ℤ) (a : Fin 2) (j) :
    thinEquiv σ z a j = z (sideTimes σ a j) := rfl

/-- The requirement on one coordinate. -/
def Fits (n : ℕ) (y : ℤ) (k : ℕ) {c : ℕ} (v : Fin c → ℤ) : Prop :=
  F10.partialSum v c = y ∧ F10.InRangeBin (F10.chunkScale n) (F10.oscillation v) k

theorem fits_iff {n : ℕ} (σ : Fin n → Fin 2) (z : Fin n → ℤ) (a : Fin 2) (y : ℤ) (k : ℕ) :
    Fits n y k (S22.shellCoordinate (fun i => (σ i, z i)) a 1) ↔ Fits n y k (thinEquiv σ z a) := by
  have hf : StrictMono (sideTimes σ a) := ((sideSet σ a).orderEmbOfFin rfl).strictMono
  have hx : ∀ i, (∀ j, sideTimes σ a j ≠ i) →
      S22.shellCoordinate (fun i => (σ i, z i)) a 1 i = 0 := by
    intro i hi
    have : σ i ≠ a := by
      rintro rfl
      obtain ⟨j, hj⟩ := sideTimes_surj σ i
      exact hi j hj
    simp [S22.shellCoordinate, this]
  have he : (fun j => S22.shellCoordinate (fun i => (σ i, z i)) a 1 (sideTimes σ a j)) =
      thinEquiv σ z a := by
    funext j
    simp [S22.shellCoordinate, sideTimes_side, thinEquiv_apply]
  unfold Fits
  rw [fill_end _ hf _ hx, fill_oscillation _ hf _ hx, he]

theorem thin_weight {n : ℕ} (σ : Fin n → Fin 2) (z : Fin n → ℤ) :
    (∏ i, F10.rawWeight (z i)) = ∏ a, F10.wordWeight F10.rawWeight (thinEquiv σ z a) := by
  rw [← (sideEquiv σ).prod_comp, Fintype.prod_sigma]
  rfl

theorem fixed_side {n : ℕ} (σ : Fin n → Fin 2) (y : Fin 2 → ℤ) (k : Fin 2 → ℕ) :
    (∑' z : Fin n → ℤ, (∏ i, F10.rawWeight (z i)) *
      if ∀ a, Fits n (y a) (k a) (S22.shellCoordinate (fun i => (σ i, z i)) a 1) then 1 else 0) =
      ∏ a, F10.chunkMass n (sideSet σ a).card (y a) (k a) := by
  unfold F10.chunkMass F10.wordMass
  rw [← F10.tsum_prod_fin, ← (thinEquiv σ).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [thin_weight σ z]
  simp only [fits_iff]
  by_cases h : ∀ a, Fits n (y a) (k a) (thinEquiv σ z a)
  · rw [ite_eq_left h, mul_one]
    exact Finset.prod_congr rfl fun a _ => (ite_eq_left (h a)).symm
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm

theorem count_sides (n m : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 2)).filter fun σ => (sideSet σ 0).card = m).card =
      n.choose m := by
  rw [← Finset.card_fin n, ← Finset.card_powersetCard, Finset.card_fin]
  refine Finset.card_bij (fun σ _ => sideSet σ 0) (fun σ h => ?_) (fun σ _ τ _ h => ?_)
    (fun S h => ⟨fun i => if i ∈ S then 0 else 1, ?_, ?_⟩)
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp h).2⟩
  · funext i
    have hi : i ∈ sideSet σ 0 ↔ i ∈ sideSet τ 0 := by rw [h]
    simp only [sideSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  · have : sideSet (fun i => if i ∈ S then (0 : Fin 2) else 1) 0 = S := by
      ext i; by_cases h : i ∈ S <;> simp [sideSet, h]
    rw [Finset.mem_filter, this]
    exact ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp h).2⟩
  · ext i; by_cases h : i ∈ S <;> simp [sideSet, h]

theorem card_sides {n : ℕ} (σ : Fin n → Fin 2) :
    (sideSet σ 1).card = n - (sideSet σ 0).card := by
  have h : (sideSet σ 0).card + (sideSet σ 1).card = n := by
    have := Fintype.card_congr (sideEquiv σ)
    simpa [Fintype.card_sigma] using this
  omega

theorem RawAllocationIdentification_of : CriticalFK.S22.RawAllocationIdentification := by
  intro n m _ y k
  let E : (Fin n → Fin 2 × ℤ) → Prop := fun w => (sideSet (fun i => (w i).1) 0).card = m ∧
    ∀ a, Fits n (y a) (k a) (S22.shellCoordinate w a 1)
  have h1 : S08.rawWordLaw S03.cStar S03.f S03.gTilde n {x | E (S22.shellEncoding x)} =
      S21.rawIntegral n fun w => if E w then 1 else 0 := by
    rw [← wordLaw_lintegral, ← lintegral_indicator_one (.of_discrete)]
    refine lintegral_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  refine h1.trans ?_
  unfold S21.rawIntegral
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => ℤ)).symm.tsum_eq,
    ENNReal.tsum_prod', tsum_fintype]
  have h2 (σ : Fin n → Fin 2) : (∑' z : Fin n → ℤ,
      (∏ i, (1 / 2 : ℝ≥0∞) * F10.rawWeight (z i)) *
        if E (fun i => (σ i, z i)) then 1 else 0) =
      if (sideSet σ 0).card = m then (1 / 2 : ℝ≥0∞) ^ n *
        (F10.chunkMass n m (y 0) (k 0) * F10.chunkMass n (n - m) (y 1) (k 1)) else 0 := by
    split_ifs with hσ
    · have h3 := fixed_side σ y k
      rw [Fin.prod_univ_two, card_sides, hσ] at h3
      rw [← h3, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
      simp only [E, hσ, true_and]
    · simp [E, hσ]
  refine (Finset.sum_congr rfl fun σ _ => h2 σ).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, count_sides, nsmul_eq_mul, mul_assoc]

end CriticalFK.P419
