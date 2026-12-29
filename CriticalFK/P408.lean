import CriticalFK.S21StatementsRecords
import CriticalFK.F10FiniteMass
import CriticalFK.F10Normalization
import CriticalFK.F10RecordsBound

/-! Page 203: the two thinned sequences are independent, before any stopping,
and the product bound for several prescribed record depths. -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P408

/-- Total mass one of a product weight over any finite index set. -/
theorem tsum_prod_eq_one {ι : Type*} [Fintype ι] (q : ℤ → ℝ≥0∞) (hq : ∑' z, q z = 1) :
    (∑' g : ι → ℤ, ∏ i, q (g i)) = 1 := by
  rw [← ((Fintype.equivFin ι).symm.arrowCongr (Equiv.refl ℤ)).tsum_eq,
    ← F10.wordWeight_sum q hq (Fintype.card ι)]
  refine tsum_congr fun g => ?_
  unfold F10.wordWeight
  rw [← (Fintype.equivFin ι).prod_comp]
  rfl

/-- Reading an iid family along an injective list of indices gives an iid family. -/
theorem tsum_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ℤ → ℝ≥0∞) (hq : ∑' z, q z = 1) (e : κ → ι) (he : Function.Injective e)
    (F : (κ → ℤ) → ℝ≥0∞) :
    (∑' g : ι → ℤ, (∏ i, q (g i)) * F (fun k => g (e k))) =
      ∑' z : κ → ℤ, (∏ k, q (z k)) * F z := by
  let E : κ ⊕ ((Set.range e)ᶜ : Set ι) ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have hE : ∀ k, E (Sum.inl k) = e k := fun k => by simp [E]
  let G := (Equiv.sumArrowEquivProdArrow κ ((Set.range e)ᶜ : Set ι) ℤ).symm.trans
    (E.arrowCongr (Equiv.refl ℤ))
  have hG : ∀ p s, G p (E s) = Sum.elim p.1 p.2 s := fun p s => by
    simp [G, Equiv.sumArrowEquivProdArrow]
  rw [← G.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  have h : ∀ r, (∏ i, q (G (z, r) i)) * F (fun k => G (z, r) (e k)) =
      ((∏ k, q (z k)) * F z) * ∏ i, q (r i) := fun r => by
    rw [← E.prod_comp, Fintype.prod_sum_type]
    simp only [hG, ← hE, Sum.elim_inl, Sum.elim_inr]
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, tsum_prod_eq_one q hq, mul_one]

/-- The number of earlier letters on the same side. -/
def rank {n : ℕ} (side : Fin n → Fin 2) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j < i ∧ side j = side i).card

theorem rank_lt {n : ℕ} (side : Fin n → Fin 2) (i : Fin n) : rank side i < n := by
  have h := Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨i, Finset.mem_univ i, fun h => lt_irrefl i h.1⟩ :
      (Finset.univ.filter fun j : Fin n => j < i ∧ side j = side i) ⊂ Finset.univ)
  simpa [rank] using h

theorem rank_strict {n : ℕ} (side : Fin n → Fin 2) {i j : Fin n} (hij : i < j)
    (hs : side i = side j) : rank side i < rank side j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2.trans hs⟩
  · simp [hij, hs]
  · simp

/-- The place in the pair (left sequence, right sequence) which is read at time `i`. -/
def place {n : ℕ} (side : Fin n → Fin 2) (i : Fin n) : Fin n ⊕ Fin n :=
  if side i = 0 then Sum.inl ⟨rank side i, rank_lt side i⟩ else Sum.inr ⟨rank side i, rank_lt side i⟩

theorem place_injective {n : ℕ} (side : Fin n → Fin 2) : Function.Injective (place side) := by
  intro i j h
  have key : side i = side j ∧ rank side i = rank side j := by
    unfold place at h
    split_ifs at h with h1 h2 h2
    · exact ⟨h1.trans h2.symm, by simpa using h⟩
    · exact ⟨by omega, by simpa using h⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd key.2 (rank_strict side hij key.1).ne
  · exact hij
  · exact absurd key.2 (rank_strict side hij key.1.symm).ne'

theorem interleaved_eq {n : ℕ} (side : Fin n → Fin 2) (left right : Fin n → ℤ) :
    S21.interleaved side left right =
      fun i => (side i, Sum.elim left right (place side i)) := by
  funext i
  have h : (Finset.univ.filter fun j : Fin n => j < i ∧ side j = side i).card < n :=
    rank_lt side i
  unfold S21.interleaved place
  by_cases hs : side i = 0
  · simp [hs, rank, List.getElem?_ofFn] at h ⊢
    simp [h]
  · simp [hs, rank, List.getElem?_ofFn] at h ⊢
    simp [h]

/-- For one fixed side pattern the two sequences together give an iid sequence. -/
theorem thinning_side {n : ℕ} (side : Fin n → Fin 2)
    (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    (∑' left : Fin n → ℤ, ∑' right : Fin n → ℤ,
        F10.wordWeight F10.rawWeight left * F10.wordWeight F10.rawWeight right *
          F (S21.interleaved side left right)) =
      ∑' z : Fin n → ℤ, F10.wordWeight F10.rawWeight z * F (fun i => (side i, z i)) := by
  have h := tsum_comp_injective F10.rawWeight F10.rawWeight_sum (place side)
    (place_injective side) (fun z => F (fun i => (side i, z i)))
  unfold F10.wordWeight
  rw [← h, ← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) ℤ).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun left => tsum_congr fun right => ?_
  rw [interleaved_eq, Fintype.prod_sum_type]
  rfl

/-- U11.3-Thinning, p.203. -/
theorem U11_3_Thinning_of : CriticalFK.S21.U11_3_Thinning := by
  intro n F
  simp_rw [thinning_side]
  unfold S21.rawIntegral
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => ℤ)).symm.tsum_eq,
    ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun side _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rfl

/-- U11.3-MultipleRecords, p.203. -/
theorem U11_3_MultipleRecords_of : CriticalFK.S21.U11_3_MultipleRecords :=
  fun lambda h0 h1 => F10.descending_records_bound lambda h0 h1

#print axioms U11_3_Thinning_of
#print axioms U11_3_MultipleRecords_of
end CriticalFK.P408
