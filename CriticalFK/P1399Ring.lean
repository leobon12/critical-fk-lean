import CriticalFK.P1399Geo
import CriticalFK.P1399Cond

/-! P1399: several disjoint pairs of chunks of one ring, given only the number of its corners. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08 S19 P161

/-- Runs of a ring in the order of the outer corners. -/
def runsOf (x : Cell) : List ℕ :=
  match x.1 with
  | .face .left r => r
  | .face .right r => r.reverse
  | _ => []

theorem lenSum_reverse (K : ℕ) (H : List ℕ → ℝ≥0∞) :
    lenSum K (fun r => H r.reverse) = lenSum K H := by
  rw [lenSum, lenSum, ← (Equiv.ofBijective _ List.reverse_involutive.bijective).tsum_eq]
  exact tsum_congr fun r => by simp

/-- The law of the runs of one ring with `K` corners. -/
theorem cond_ring (side : Side) (K : ℕ) (hK : 1 ≤ K) (h0 : P509.mv (side, (K:ℤ) - 2) ≠ 0)
    (Ψ : List ℕ → ℝ≥0∞) :
    ringTotal S03.f K * ∫⁻ x, Ψ (runsOf x) ∂condCell (side, (K:ℤ) - 2) =
      ∫⁻ y, ENNReal.ofReal (S03.f (∑ j, y j)) * Ψ (List.ofFn y) ∂geoPi K := by
  set a : RawMove := (side, (K:ℤ) - 2)
  let b : ℝ≥0∞ := ENNReal.ofReal (S03.cStar⁻¹ ^ 2)
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.2 (by have := P75.cStar_pos; positivity)).ne'
  have key : ∀ Ψ : List ℕ → ℝ≥0∞, ∫⁻ x in fib a, Ψ (runsOf x) ∂cellLaw =
      b * ∫⁻ y, ENNReal.ofReal (S03.f (∑ j, y j)) * Ψ (List.ofFn y) ∂geoPi K := by
    intro Ψ
    rw [← lintegral_indicator (.of_discrete)]
    have h1 := cell_fst fun s => if forgetStep s = a then Ψ (runsOf (s, pointFilling)) else 0
    have h2 : ∫⁻ x, (fib a).indicator (fun x => Ψ (runsOf x)) x ∂cellLaw =
        ∑' s, rawAtom s * if forgetStep s = a then Ψ (runsOf (s, pointFilling)) else 0 := by
      rw [← h1]
      exact lintegral_congr fun x => by simp only [indicator_apply, fib, rawOf, mem_ofPred_eq]; rfl
    rw [h2]
    have hinj : Function.Injective (Step.face side) := fun r r' h => (Step.face.inj h).2
    rw [← hinj.tsum_eq]
    · have h3 : ∀ r : List ℕ, rawAtom (.face side r) *
          (if forgetStep (.face side r) = a then Ψ (runsOf (.face side r, pointFilling)) else 0) =
          b * if r.length = K then (1/2 : ℝ≥0∞)^(K + r.sum) *
            (ENNReal.ofReal (S03.f r.sum) * Ψ (runsOf (.face side r, pointFilling))) else 0 := by
        intro r
        have he : forgetStep (.face side r) = a ↔ r.length = K := by
          simp only [a, forgetStep, Step.side, Step.increment, Prod.mk.injEq, true_and]; omega
        simp only [he]
        split_ifs with hr
        · have hf := (P161.f_pos P73.E3_3_of r.sum).le
          rw [rawAtom, markedWeight, ite_eq_left (by omega), hr, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
            show ENNReal.ofReal (1/2) = (1/2 : ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos]]
          ring
        · simp
      rw [tsum_congr h3, ENNReal.tsum_mul_left]
      congr 1
      have h4 : (∫⁻ y, ENNReal.ofReal (S03.f (∑ j, y j)) * Ψ (List.ofFn y) ∂geoPi K) =
          lenSum K fun r => (1/2 : ℝ≥0∞)^(K + r.sum) * (ENNReal.ofReal (S03.f r.sum) * Ψ r) := by
        rw [geo_sum]
        exact lintegral_congr fun y => by rw [List.sum_ofFn]
      rw [h4]
      cases side
      · rfl
      · rw [← lenSum_reverse]
        exact tsum_congr fun r => by simp only [List.sum_reverse, runsOf]
    · intro s hs
      rw [Function.mem_support] at hs
      have h5 : forgetStep s = a := by by_contra h; exact hs (by simp [h])
      simp only [a, forgetStep, Prod.mk.injEq] at h5
      cases s with
      | bridge x j => simp only [Step.increment] at h5; omega
      | face x r => exact ⟨r, by simp only [Step.side] at h5; rw [h5.1]⟩
  have hmv : P509.mv a = b * ringTotal S03.f K := by
    have h := key fun _ => 1
    rw [setLIntegral_const, one_mul, fib_mass] at h
    rw [h, total_eq, geo_sum K fun r => ENNReal.ofReal (S03.f r.sum)]
    congr 1
    exact lintegral_congr fun y => by rw [mul_one, List.sum_ofFn]
  rw [condCell, lintegral_smul_measure, key, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  have h6 : ringTotal S03.f K ≠ 0 := fun h => h0 (by rw [hmv, h, mul_zero])
  have h7 : b * ringTotal S03.f K ≠ ∞ := hmv ▸ mv_ne_top a
  have h8 : ringTotal S03.f K * (P509.mv a)⁻¹ * b = 1 := by
    rw [hmv, mul_comm _ b, ← mul_assoc, mul_comm b, ENNReal.mul_inv_cancel (by
      rw [mul_comm]; exact mul_ne_zero hb0 h6) (by rw [mul_comm]; exact h7)]
  rw [h8, one_mul]

/-- The law of a pair of chunks in the reference. -/
def pairLaw (n : ℕ) (α β : ℤ) : Measure (Option (S20.SeamChunk × S20.SeamChunk)) :=
  ((chunkLaw n α).prod (chunkLaw n β)).map some

def pairOf (r : List ℕ) (p q n : ℕ) (α β : ℤ) : Option (S20.SeamChunk × S20.SeamChunk) :=
  some (seamChunk r p n α, seamChunk r q n β)

theorem chunk_ofFn {K p n : ℕ} (h : p + n ≤ K) (y : Fin K → ℕ) (α : ℤ) :
    seamChunk (List.ofFn y) p n α =
      ⟨α, 0, List.ofFn fun k : Fin n => y ⟨p + k, by omega⟩, [], [], [], []⟩ := by
  unfold seamChunk
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

/-- Two disjoint windows of independent runs are a pair of independent chunks. -/
theorem pair_geo {K p q n : ℕ} (h1 : p + n ≤ q) (h2 : q + n ≤ K) (α β : ℤ)
    (h : Option (S20.SeamChunk × S20.SeamChunk) → ℝ≥0∞) :
    ∫⁻ y, h (pairOf (List.ofFn y) p q n α β) ∂geoPi K = ∫⁻ s, h s ∂pairLaw n α β := by
  let e : Fin n ⊕ Fin n → Fin K := Sum.elim (fun k => ⟨p + k, by omega⟩) (fun k => ⟨q + k, by omega⟩)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) hab <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hab
    · congr 1; ext; omega
    · have := a.isLt; omega
    · have := b.isLt; omega
    · congr 1; ext; omega
  let c : ℤ → (Fin n → ℕ) → S20.SeamChunk := fun a x => ⟨a, 0, List.ofFn x, [], [], [], []⟩
  let G : (Fin n ⊕ Fin n → ℕ) → ℝ≥0∞ := fun x => h (some (c α (fun k => x (.inl k)), c β (fun k => x (.inr k))))
  have e1 : ∫⁻ y, h (pairOf (List.ofFn y) p q n α β) ∂geoPi K = ∫⁻ y, G (fun k => y (e k)) ∂geoPi K :=
    lintegral_congr fun y => by
      simp only [pairOf, chunk_ofFn (by omega : p + n ≤ K), chunk_ofFn h2]; rfl
  have hm := map_comp (fun _ : Fin K => geometricRun) e he
  have h5 := lintegral_map (μ := Measure.pi fun _ : Fin K => geometricRun) (f := G)
    (g := fun y k => y (e k)) (measurable_of_countable _) (measurable_of_countable _)
  rw [hm] at h5
  refine e1.trans (h5.symm.trans ?_)
  have h3 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => geometricRun)).lintegral_comp
    (f := fun z : (Fin n → ℕ) × (Fin n → ℕ) => h (some (c α z.1, c β z.2))) (measurable_of_countable _)
  refine h3.trans ?_
  have hc : ∀ a, chunkLaw n a = (geoPi n).map (c a) := fun a => rfl
  rw [pairLaw, lintegral_map (measurable_of_countable _) (measurable_of_countable _), hc, hc,
    Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem ring_chunks : ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (side : Side) (K : ℕ), 1 ≤ K →
    P509.mv (side, (K:ℤ) - 2) ≠ 0 → ∀ {I : Type} (J : Finset I) (p q n : I → ℕ) (α β : I → ℤ)
    (lo hi : ℕ), hi ≤ K → 2 * (hi - lo) ≤ K →
    (∀ i ∈ J, lo ≤ p i ∧ p i + n i ≤ q i ∧ q i + n i ≤ hi) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (p j + n j ≤ p i ∧ q i + n i ≤ q j) ∨
      (p i + n i ≤ p j ∧ q j + n j ≤ q i)) →
    ∀ h : I → Option (S20.SeamChunk × S20.SeamChunk) → ℝ≥0∞,
      ∫⁻ x, ∏ i ∈ J, h i (pairOf (runsOf x) (p i) (q i) (n i) (α i) (β i))
          ∂condCell (side, (K:ℤ) - 2) ≤ C * ∏ i ∈ J, ∫⁻ s, h i s ∂pairLaw (n i) (α i) (β i) := by
  obtain ⟨C, hC1, hC, hwin⟩ := ring_window
  refine ⟨C, hC1, hC, fun side K hK h0 I J p q n α β lo hi hhi hhalf hin hdis h => ?_⟩
  set Ψ : List ℕ → ℝ≥0∞ := fun r => ∏ i ∈ J, h i (pairOf r (p i) (q i) (n i) (α i) (β i)) with hΨ
  have hR0 : ringTotal S03.f K ≠ 0 := fun hz => by
    obtain ⟨c, hc, hlow⟩ := total_lower_all
    have := hlow K
    rw [hz] at this
    exact absurd this (not_le.2 (ENNReal.ofReal_pos.2 (mul_pos hc (dec_pos K))))
  have hRt : ringTotal S03.f K ≠ ∞ := by
    rw [total_eq, geo_sum]
    refine ((lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (P75.actual_f_le_two P73.E3_3_of _)).trans_lt ?_).ne
    simp
  let B : I → Finset (Fin K) := fun i => Finset.univ.filter fun j =>
    (p i ≤ j.val ∧ j.val < p i + n i) ∨ (q i ≤ j.val ∧ j.val < q i + n i)
  have hdep : ∀ i ∈ J, On (B i) fun y : Fin K → ℕ =>
      h i (pairOf (List.ofFn y) (p i) (q i) (n i) (α i) (β i)) := by
    intro i hi x y hxy
    have h3 := hin i hi
    simp only [pairOf, chunk_ofFn (by omega : p i + n i ≤ K), chunk_ofFn (by omega : q i + n i ≤ K)]
    have e1 : ∀ k : Fin (n i), x ⟨p i + k, by omega⟩ = y ⟨p i + k, by omega⟩ := fun k =>
      hxy _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨by simp, by simp⟩⟩)
    have e2 : ∀ k : Fin (n i), x ⟨q i + k, by omega⟩ = y ⟨q i + k, by omega⟩ := fun k =>
      hxy _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨by simp, by simp⟩⟩)
    simp only [e1, e2]
  let W : Finset (Fin K) := Finset.univ.filter fun j => lo ≤ j.val ∧ j.val < hi
  have hWcard : W.card ≤ hi - lo := by
    rw [← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) (Fin.val_injective.injOn)
    have := (Finset.mem_filter.1 hj).2
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 this)
  have hW : On W fun y : Fin K → ℕ => Ψ (List.ofFn y) := fun x y hxy =>
    Finset.prod_congr rfl fun i hi => hdep i hi x y fun j hj => hxy j (by
      have h3 := hin i hi
      have h4 := (Finset.mem_filter.1 hj).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
  have h1 := hwin K W (by omega) _ hW
  rw [← cond_ring side K hK h0 Ψ] at h1
  have h2 : ∫⁻ y, Ψ (List.ofFn y) ∂geoPi K = ∏ i ∈ J, ∫⁻ s, h i s ∂pairLaw (n i) (α i) (β i) := by
    refine (prod_dep (fun _ : Fin K => geometricRun) J B ?_ _ hdep).trans
      (Finset.prod_congr rfl fun i hi => ?_)
    · intro i hi j hj hij
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h4 := (Finset.mem_filter.1 hk1).2
      have h5 := (Finset.mem_filter.1 hk2).2
      have h6 := hdis i hi j hj hij
      have h7 := hin i hi; have h8 := hin j hj
      omega
    · have h3 := hin i hi
      exact pair_geo h3.2.1 (by omega) _ _ _
  rw [h2, mul_comm C, mul_assoc] at h1
  exact (ENNReal.mul_le_mul_iff_right hR0 hRt).1 h1

end CriticalFK.P1399
