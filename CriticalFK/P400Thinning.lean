import CriticalFK.P419Allocation
import CriticalFK.P408

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open F10 S21 P419

lemma fill_cut {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (t : ℕ) :
    ∃ u ≤ c, ∀ j : Fin c, (f j).val < t ↔ j.val < u := by
  by_cases h : ∃ u, ∃ hu : u < c, t ≤ (f ⟨u, hu⟩).val
  · obtain ⟨hu, ht⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hu.le, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      by_contra hc
      have h1 : f ⟨Nat.find h, hu⟩ ≤ f j := hf.monotone (by simpa [Fin.le_def] using hc)
      have h2 : (f ⟨Nat.find h, hu⟩).val ≤ (f j).val := h1
      omega
    · intro hj
      by_contra hc
      exact Nat.find_min h hj ⟨j.isLt, by simpa using hc⟩
  · push Not at h
    exact ⟨c, le_rfl, fun j => iff_of_true (h j.val j.isLt) j.isLt⟩

lemma fill_record {n c : ℕ} (f : Fin c → Fin n) (hf : StrictMono f) (v : Fin n → ℤ)
    (hv : ∀ i, (∀ j, f j ≠ i) → v i = 0) {x w : ℝ} :
    recordIn v x w → recordIn (fun j => v (f j)) x w := by
  rintro ⟨t, ht0, htn, hrec, hlo, hhi⟩
  obtain ⟨u, hu, hcut⟩ := fill_cut f hf t
  have he : partialSum v t = partialSum (fun j => v (f j)) u := by
    rw [fill_sum f hf v hv, partialSum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hcut]
  have hup : 0 < u := by
    by_contra h
    have he0 : u = 0 := by omega
    have h := hrec 0 ht0
    rw [he, he0] at h
    simpa [partialSum] using h
  refine ⟨u, hup, hu, ?_, he ▸ hlo, he ▸ hhi⟩
  intro k hk
  let j : Fin c := ⟨k, by omega⟩
  have htime : (f j).val < t := (hcut j).mpr hk
  have hk' : partialSum v (f j).val = partialSum (fun j => v (f j)) k := by
    rw [fill_sum f hf v hv, partialSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : (f l).val < (f j).val ↔ l.val < k := hf.lt_iff_lt
    simp only [e]
  simpa only [he, hk'] using hrec (f j).val htime

lemma thin_record {n : ℕ} (σ : Fin n → Fin 2) (z : Fin n → ℤ) (a : Fin 2) {x w : ℝ} :
    recordIn (fun i => if σ i = a then z i else 0) x w →
      recordIn (thinEquiv σ z a) x w := by
  have hf : StrictMono (sideTimes σ a) := ((sideSet σ a).orderEmbOfFin rfl).strictMono
  have hx : ∀ i, (∀ j, sideTimes σ a j ≠ i) → (if σ i = a then z i else 0) = 0 := by
    intro i hi
    have : σ i ≠ a := by
      rintro rfl
      obtain ⟨j, hj⟩ := sideTimes_surj σ i
      exact hi j hj
    simp [this]
  have he : (fun j => if σ (sideTimes σ a j) = a then z (sideTimes σ a j) else 0) =
      thinEquiv σ z a := by
    funext j
    simp [sideTimes_side, thinEquiv_apply]
  simpa only [he] using fill_record (sideTimes σ a) hf _ hx (x := x) (w := w)

lemma fixed_record_side {n : ℕ} (σ : Fin n → Fin 2) (m : Fin 2 → ℕ)
    (x w : (a : Fin 2) → Fin (m a) → ℝ) :
    (∑' z : Fin n → ℤ, (∏ i, rawWeight (z i)) *
      if ∀ a i, recordIn (fun k => if σ k = a then z k else 0) (x a i) (w a i)
      then 1 else 0) ≤ ∏ a, recordsMass (x a) (w a) := by
  calc
    _ ≤ ∑' z : Fin n → ℤ, (∏ i, rawWeight (z i)) *
        if ∀ a, recordsIn (thinEquiv σ z a) (x a) (w a) then 1 else 0 := by
      refine ENNReal.tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
      split_ifs with h h' h'
      · exact le_rfl
      · exact False.elim (h' fun a i => thin_record σ z a (h a i))
      all_goals exact zero_le
    _ = ∏ a, wordMass rawWeight (sideSet σ a).card (fun v => recordsIn v (x a) (w a)) := by
      unfold wordMass
      rw [← F10.tsum_prod_fin, ← (thinEquiv σ).tsum_eq]
      refine tsum_congr fun z => ?_
      rw [thin_weight]
      by_cases h : ∀ a, recordsIn (thinEquiv σ z a) (x a) (w a)
      · rw [ite_eq_left h, mul_one]
        exact Finset.prod_congr rfl fun a _ => (ite_eq_left (h a)).symm
      · rw [ite_eq_right h, mul_zero]
        obtain ⟨a, ha⟩ := not_forall.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm
    _ ≤ _ := Finset.prod_le_prod' fun a _ => le_iSup
      (fun k => wordMass rawWeight k (fun v => recordsIn v (x a) (w a))) _

lemma raw_records (n : ℕ) (m : Fin 2 → ℕ) (x w : (a : Fin 2) → Fin (m a) → ℝ) :
    rawIntegral n (fun z => if ∀ a i,
      recordIn (fun k => if (z k).1 = a then (z k).2 else 0) (x a i) (w a i)
      then 1 else 0) ≤ ∏ a, recordsMass (x a) (w a) := by
  unfold rawIntegral
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => ℤ)).symm.tsum_eq,
    ENNReal.tsum_prod']
  calc
    _ ≤ ∑' σ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ^ n * ∏ a, recordsMass (x a) (w a) := by
      refine ENNReal.tsum_le_tsum fun σ => ?_
      simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, mul_assoc, ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (fixed_record_side σ m x w) zero_le
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      have he : (∑' σ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ^ n) = 1 := by
        have h := F10.tsum_prod_fin n (fun _ => Fin 2) (fun _ _ => (1 / 2 : ℝ≥0∞))
        have hh : (∑' a : Fin 2, (1 / 2 : ℝ≥0∞)) = 1 := by
          rw [tsum_fintype, Fin.sum_univ_two]
          exact ENNReal.add_halves 1
        simpa only [Finset.prod_const, Finset.card_fin, hh, Finset.prod_const_one, one_pow] using h
      rw [he, one_mul]

end CriticalFK.P400
