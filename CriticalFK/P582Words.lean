import CriticalFK.P582Engine
import CriticalFK.P420Pushforward

/-! Words on a set of letters: integration, prefixes, reversal. -/
noncomputable section
open MeasureTheory Function
open scoped BigOperators ENNReal
namespace CriticalFK.P582

abbrev Mv := Fin 2 × ℤ

/-- The law of one signed move, with the masses `P419.stepWeight`. -/
def stepLaw : Measure Mv := Measure.count.withDensity P419.stepWeight

theorem stepLaw_singleton (a : Mv) : stepLaw {a} = P419.stepWeight a := by
  rw [stepLaw, withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
    Measure.count_singleton, mul_one]

instance : IsProbabilityMeasure stepLaw := by
  constructor
  rw [← lintegral_one, lintegral_countable']
  simp only [stepLaw_singleton, one_mul]
  exact P419.stepWeight_sum

theorem rawIntegral_pi (n : ℕ) (F : P419.Word n → ℝ≥0∞) :
    (∫⁻ v, F v ∂Measure.pi fun _ : Fin n => stepLaw) = S21.rawIntegral n F := by
  rw [lintegral_countable', S21.rawIntegral]
  refine tsum_congr fun v => ?_
  rw [Measure.pi_singleton, mul_comm]
  simp only [stepLaw_singleton]
  rfl

variable {H : ℕ}

/-- The letters of `A` in their order. -/
def word (A : Finset (Fin H)) (x : P419.Word H) : P419.Word A.card :=
  fun i => x (A.orderEmbOfFin rfl i)

theorem word_congr {A : Finset (Fin H)} {x y : P419.Word H} (h : ∀ m ∈ A, x m = y m) :
    word A x = word A y :=
  funext fun i => h _ (A.orderEmbOfFin_mem rfl i)

theorem word_free {A S : Finset (Fin H)} (h : Disjoint S A) : Free S (word A) :=
  fun _ _ hxy => word_congr fun m hm => hxy m (Finset.disjoint_right.mp h hm)

theorem lmarginal_word (A : Finset (Fin H)) (F : P419.Word A.card → ℝ≥0∞) (x : P419.Word H) :
    (∫⋯∫⁻_A, (fun y => F (word A y)) ∂fun _ => stepLaw) x = S21.rawIntegral A.card F := by
  let e : Fin A.card ≃ A := (A.orderIsoOfFin rfl).toEquiv
  have hw (y : A → Mv) : word A (updateFinset x A y) = fun i => y (e i) := by
    funext i
    have := A.orderEmbOfFin_mem rfl i
    simp only [word, updateFinset, this, dite_true]
    rfl
  simp only [lmarginal, hw]
  rw [lintegral_countable', S21.rawIntegral, ← (e.arrowCongr (Equiv.refl Mv)).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [Measure.pi_singleton, mul_comm]
  simp only [stepLaw_singleton, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_def, id,
    Equiv.symm_apply_apply]
  congr 1
  exact e.symm.prod_comp fun i => P419.stepWeight (v i)

theorem lmarginal_two {A B : Finset (Fin H)} (hd : Disjoint A B)
    (F : P419.Word A.card → P419.Word B.card → ℝ≥0∞) (x : P419.Word H) :
    (∫⋯∫⁻_(A ∪ B), (fun y => F (word A y) (word B y)) ∂fun _ => stepLaw) x =
      S21.rawIntegral A.card fun u => S21.rawIntegral B.card fun v => F u v := by
  rw [lmarginal_union _ _ .of_discrete hd]
  rw [show (∫⋯∫⁻_B, (fun y => F (word A y) (word B y)) ∂fun _ => stepLaw) =
      fun y => S21.rawIntegral B.card fun v => F (word A y) v by
    funext y
    rw [← lmarginal_word B _ y]
    simp only [lmarginal]
    refine lintegral_congr fun z => ?_
    rw [(word_free hd.symm).update y z]]
  exact lmarginal_word A (fun u => S21.rawIntegral B.card fun v => F u v) x

/-- The number of letters of `A` before time `t`. -/
def rank (A : Finset (Fin H)) (t : ℕ) : ℕ := (A.filter fun m => m.val < t).card

theorem rank_le (A : Finset (Fin H)) (t : ℕ) : rank A t ≤ A.card :=
  Finset.card_filter_le _ _

theorem emb_lt_iff (A : Finset (Fin H)) (t : ℕ) (i : Fin A.card) :
    (A.orderEmbOfFin rfl i).val < t ↔ i.val < rank A t := by
  let B : Finset (Fin A.card) := Finset.univ.filter fun i => (A.orderEmbOfFin rfl i).val < t
  have hB : rank A t = B.card := by
    unfold rank
    conv_lhs => rw [← A.map_orderEmbOfFin_univ rfl]
    rw [Finset.filter_map, Finset.card_map]
    rfl
  have hlow {i j : Fin A.card} (hij : i ≤ j) (hj : j ∈ B) : i ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt ((A.orderEmbOfFin rfl).monotone hij) hj
  have hmem : (A.orderEmbOfFin rfl i).val < t ↔ i ∈ B := by simp [B]
  rw [hB, hmem]
  constructor
  · intro hi
    have h := Finset.card_le_card (show Finset.Iic i ⊆ B from
      fun j hj => hlow (Finset.mem_Iic.mp hj) hi)
    rw [Fin.card_Iic] at h
    omega
  · intro hi
    by_contra hn
    have h := Finset.card_le_card (show B ⊆ Finset.Iio i from
      fun j hj => Finset.mem_Iio.mpr (lt_of_not_ge fun hij => hn (hlow hij hj)))
    rw [Fin.card_Iio] at h
    omega

/-- One coordinate of one letter. -/
abbrev letter (x : P419.Word H) (a : Fin 2) (m : Fin H) : ℤ := S22.shellCoordinate x a 1 m

theorem prefix_sum (A : Finset (Fin H)) (x : P419.Word H) (a : Fin 2) (t : ℕ) :
    ∑ m ∈ A.filter (fun m => m.val < t), letter x a m = P419.pos (word A x) a (rank A t) := by
  unfold P419.pos F10.partialSum
  rw [Finset.sum_filter]
  conv_lhs => rw [← A.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := emb_lt_iff A t i
  change (if (A.orderEmbOfFin rfl i).val < t then letter x a (A.orderEmbOfFin rfl i) else 0) = _
  by_cases h : i.val < rank A t
  · rw [ite_eq_left h, ite_eq_left (this.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mp h'))]

theorem rank_mono (A : Finset (Fin H)) {t u : ℕ} (h : t ≤ u) : rank A t ≤ rank A u :=
  Finset.card_le_card fun m hm => by
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by omega⟩

theorem segment_sum (A : Finset (Fin H)) (x : P419.Word H) (a : Fin 2) {t u : ℕ} (h : t ≤ u) :
    ∑ m ∈ A.filter (fun m => t ≤ m.val ∧ m.val < u), letter x a m =
      P419.pos (word A x) a (rank A u) - P419.pos (word A x) a (rank A t) := by
  rw [← prefix_sum, ← prefix_sum, eq_sub_iff_add_eq, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h' | h')
      · exact ⟨h'.1, h'.2.2⟩
      · exact ⟨h'.1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : t ≤ m.val
      · exact .inl ⟨h1, h3, h2⟩
      · exact .inr ⟨h1, by omega⟩
  · refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    simp only [Finset.mem_filter] at h1 h2
    omega

theorem segment_le (A : Finset (Fin H)) (x : P419.Word H) (a : Fin 2) {t u : ℕ} (h : t ≤ u) :
    |((∑ m ∈ A.filter (fun m => t ≤ m.val ∧ m.val < u), letter x a m : ℤ) : ℝ)| ≤
      F10.oscillation (S22.shellCoordinate (word A x) a 1) := by
  rw [segment_sum A x a h]
  have := P419.natAbs_le_oscillation (S22.shellCoordinate (word A x) a 1)
    (rank_le A u) (rank_le A t)
  rwa [Nat.cast_natAbs, Int.cast_abs] at this

/-- The moves of the time interval `[p,q]`. -/
def moves (H p q : ℕ) : Finset (Fin H) := Finset.univ.filter fun m => p ≤ m.val ∧ m.val < q

theorem mem_moves {p q : ℕ} {m : Fin H} : m ∈ moves H p q ↔ p ≤ m.val ∧ m.val < q := by
  simp [moves]

theorem card_moves {p q : ℕ} (hq : q ≤ H) : (moves H p q).card = q - p := by
  rw [← Nat.card_Ico p q, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, mem_moves, Fin.valEmbedding_apply, Finset.mem_Ico]
  exact ⟨by rintro ⟨m, h, rfl⟩; exact h, fun h => ⟨⟨m, by omega⟩, h, rfl⟩⟩

theorem rank_moves {p q t : ℕ} (hq : q ≤ H) (ht : t ≤ q) : rank (moves H p q) t = t - p := by
  unfold rank
  rw [← card_moves (H := H) (p := p) (ht.trans hq)]
  congr 1
  ext m
  simp only [Finset.mem_filter, mem_moves]
  omega

theorem pos_diff (x : P419.Word H) (a : Fin 2) {t u : ℕ} (h : t ≤ u) :
    P419.pos x a u - P419.pos x a t = ∑ m ∈ moves H t u, letter x a m := by
  have h1 (t : ℕ) : P419.pos x a t = ∑ m ∈ Finset.univ.filter (fun m : Fin H => m.val < t),
      letter x a m := by
    rw [Finset.sum_filter]; rfl
  rw [h1, h1, sub_eq_iff_eq_add, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_union, Finset.mem_filter, mem_moves, Finset.mem_univ, true_and]
    omega
  · refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    simp only [Finset.mem_filter, mem_moves] at h1 h2
    omega

theorem pos_moves (x : P419.Word H) (a : Fin 2) {p q t : ℕ} (hp : p ≤ t) (ht : t ≤ q)
    (hq : q ≤ H) :
    P419.pos (word (moves H p q) x) a (t - p) = P419.pos x a t - P419.pos x a p := by
  rw [← rank_moves hq ht, ← prefix_sum, pos_diff x a hp]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, mem_moves]
  omega

theorem pos_reverse {n : ℕ} (w : P419.Word n) (a : Fin 2) {k : ℕ} (hk : k ≤ n) :
    P419.pos (fun i => w (Fin.rev i)) a k = P419.pos w a n - P419.pos w a (n - k) := by
  have h : ∑ m ∈ moves n (n-k) n, letter w a m = P419.pos (fun i => w (Fin.rev i)) a k := by
    unfold P419.pos F10.partialSum moves
    rw [Finset.sum_filter, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    by_cases hi : i.val < k
    · rw [ite_eq_left hi, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
  rw [← h, pos_diff w a (Nat.sub_le n k)]

theorem oscillation_reverse_le {n : ℕ} (w : P419.Word n) (a : Fin 2) :
    F10.oscillation (S22.shellCoordinate (fun i => w (Fin.rev i)) a 1) ≤
      F10.oscillation (S22.shellCoordinate w a 1) := by
  refine P419.oscillation_le_of _ (P419.oscillation_nonneg _) fun t ht u hu => ?_
  have h1 := pos_reverse w a ht
  have h2 := pos_reverse w a hu
  unfold P419.pos at h1 h2
  rw [h1, h2, show ∀ a b c : ℤ, a - b - (a - c) = c - b by intros; ring]
  exact P419.natAbs_le_oscillation _ (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem osc_le_reverse {n : ℕ} (w : P419.Word n) :
    P419.osc w ≤ P419.osc fun i => w (Fin.rev i) := by
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using oscillation_reverse_le (fun i => w (Fin.rev i)) a

theorem rawIntegral_reverse (n : ℕ) (F : P419.Word n → ℝ≥0∞) :
    S21.rawIntegral n (fun w => F fun i => w (Fin.rev i)) = S21.rawIntegral n F := by
  unfold S21.rawIntegral
  rw [← (Fin.revPerm.arrowCongr (Equiv.refl Mv)).tsum_eq]
  refine tsum_congr fun v => ?_
  congr 1
  · rw [← Equiv.prod_comp Fin.revPerm]
    simp [Equiv.arrowCongr_apply]
  · change F _ = F _
    congr 1
    funext i
    simp [Equiv.arrowCongr_apply]

end CriticalFK.P582
