import CriticalFK.P1262Scale
import CriticalFK.P163Endpoint

/-! P1262: a stopped window at an interior base is a scaled iid word. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1262
open S08 F14

/-- The two coordinates of one signed move. -/
def moveVec (w : RawMove) (a : Fin 2) : ℤ :=
  if (if a = (0 : Fin 2) then w.1 = .left else w.1 = .right) then w.2 else 0

def extend {B : ℕ} (f : Fin B → ℤ) (i : ℕ) : ℤ := if h : i < B then f ⟨i, h⟩ else 0

lemma sum_extend {B : ℕ} (f : Fin B → ℤ) (n : ℕ) :
    (∑ i : Fin B, if i.val < n then f i else 0) = ∑ i ∈ Finset.range n, extend f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : extend f n = ∑ i : Fin B, if i.val = n then f i else 0 := by
      unfold extend
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨n, h⟩ (fun b _ hb => ite_eq_right fun e => hb (Fin.ext e))
          (by simp)]
        simp
      · exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h (by rw [← e]; exact i.isLt)).symm
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i.val n with h | h | h
    · simp [h, h.ne, h.trans n.lt_succ_self]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le, show ¬ i.val < n + 1 by omega]

lemma sum_back (V : ℕ → ℤ) (T k : ℕ) (hk : k ≤ T) :
    ∑ i ∈ Finset.range (T - k), V i - ∑ i ∈ Finset.range T, V i =
      -∑ j ∈ Finset.range k, V (T - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [Finset.sum_range_succ, show T - k = (T - (k + 1)) + 1 by omega,
      Finset.sum_range_succ] at *
    rw [show T - 1 - k = T - (k + 1) by omega]
    linarith

/-- Increments away from an interior base read distinct letters. -/
lemma exists_letters (p : ℕ) (b : Bool) (T : ℤ) (K : ℕ) (h1 : (K : ℤ) ≤ T)
    (h2 : T + K ≤ segmentBudget p) :
    ∃ σ : Fin K → Fin (segmentBudget p), Function.Injective σ ∧
      ∀ (v : P511.Prefix p) (a : Fin 2) (k : ℕ), k ≤ K →
        P511.prefixPath v (T + S20.directionSign b * k) a - P511.prefixPath v T a =
          S20.directionSign b * ∑ j : Fin K, if j.val < k then v (σ j) a else 0 := by
  lift T to ℕ using by omega
  cases b with
  | true =>
    refine ⟨fun j => ⟨T + j, by omega⟩, fun i j h => Fin.ext (by simpa using h), ?_⟩
    intro v a k hk
    have e : ((T : ℤ) + S20.directionSign true * k).toNat = T + k := by
      simp [S20.directionSign]; omega
    simp only [P511.prefixPath, e, Int.toNat_natCast, sum_extend (fun i => v i a),
      Finset.sum_range_add, sum_extend (fun j : Fin K => v ⟨T + j, by omega⟩ a)]
    rw [add_sub_cancel_left, S20.directionSign, ite_eq_left rfl, one_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [extend]
    rw [dite_eq_left (show T + j < segmentBudget p by omega), dite_eq_left (show j < K by omega)]
  | false =>
    refine ⟨fun j => ⟨T - 1 - j, by omega⟩, fun i j h => Fin.ext (by
      have := Fin.ext_iff.1 h; simp only at this; omega), ?_⟩
    intro v a k hk
    have e : ((T : ℤ) + S20.directionSign false * k).toNat = T - k := by
      simp only [S20.directionSign, Bool.false_eq_true, ite_false]; omega
    simp only [P511.prefixPath, e, Int.toNat_natCast, sum_extend (fun i => v i a),
      sum_extend (fun j : Fin K => v ⟨T - 1 - j, by omega⟩ a)]
    rw [sum_back _ _ _ (by omega)]
    simp only [S20.directionSign, Bool.false_eq_true, ite_false, neg_mul, one_mul, neg_inj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [extend]
    rw [dite_eq_left (show T - 1 - j < segmentBudget p by omega),
      dite_eq_left (show j < K by omega)]

lemma word_reindex [IsProbabilityMeasure (rawMoveLaw S03.cStar S03.f S03.gTilde)]
    {K B : ℕ} {σ : Fin K → Fin B} (hσ : Function.Injective σ) :
    (rawWordLaw S03.cStar S03.f S03.gTilde B).map (fun w j => w (σ j)) =
      rawWordLaw S03.cStar S03.f S03.gTilde K := by
  unfold rawWordLaw
  have hi : iIndepFun (fun (i : Fin B) (w : Fin B → RawMove) => w i)
      (Measure.pi fun _ => rawMoveLaw S03.cStar S03.f S03.gTilde) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (measurable_pi_apply (σ j)).aemeasurable).1
    (hi.precomp hσ)]
  congr 1
  funext j
  exact (measurePreserving_eval _ (σ j)).map_eq

lemma wordVector_coord {K : ℕ} (w : Fin K → RawMove) (k : ℕ) :
    ((wordVector w k).1 = ((∑ j : Fin K, if j.val < k then moveVec (w j) 0 else 0 : ℤ) : ℝ)) ∧
    ((wordVector w k).2 = ((∑ j : Fin K, if j.val < k then moveVec (w j) 1 else 0 : ℤ) : ℝ)) := by
  unfold wordVector
  rw [Prod.fst_sum, Prod.snd_sum]
  push_cast
  constructor <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rcases w j with ⟨s, d⟩ <;> cases s <;> by_cases h : j.val < k <;>
      simp [h, moveVec, rawVector]

lemma wordVector_min {K : ℕ} (w : Fin K → RawMove) (k : ℕ) :
    wordVector w k = wordVector w (min k K) := by
  unfold wordVector
  refine Finset.sum_congr rfl fun j _ => ?_
  have := j.isLt
  simp [lt_min_iff, this]

/-- The path identity: a stopped window is a multiple of a scaled finite word. -/
lemma window_eq {p : ℕ} {Q P : ℝ} (hQ : 1 < Q) (U : ℝ≥0) (t : ℤ) (b : Bool) (start : ℤ)
    {σ : Fin ⌊F05.peelingTime Q * (U : ℝ)⌋₊ → Fin (segmentBudget p)}
    (hσ : ∀ (v : P511.Prefix p) (a : Fin 2) (k : ℕ), k ≤ ⌊F05.peelingTime Q * (U : ℝ)⌋₊ →
      P511.prefixPath v (t + S20.directionSign b * start + S20.directionSign b * k) a -
        P511.prefixPath v (t + S20.directionSign b * start) a =
          S20.directionSign b * ∑ j, if j.val < k then v (σ j) a else 0)
    (w : Fin (segmentBudget p) → RawMove) :
    stopVector U (GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime Q)) fun k : ℕ =>
      WithLp.toLp 2 (fun a : Fin 2 =>
        ((P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * (start + k)) a -
          P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * start) a : ℤ) : ℝ)
            / P)) =
      scale ((S20.directionSign b : ℝ) * (Q / P))
        (scaledWordPath Q (0, 0) fun j => w (σ j)) := by
  have hm := P163.clockMesh_pos hQ
  have hQ0 : Q ≠ 0 := by linarith
  apply GMCTilings.CadlagPath.ext
  funext τ
  have hmin : min ⌊τ / P163.clockMesh Q⌋₊ ⌊F05.peelingTime Q * (U : ℝ)⌋₊ =
      ⌊min τ U / P163.clockMesh Q⌋₊ := by
    rw [← P163.floor_clock hQ U, ← P163.floor_min_mesh hQ]
  rw [P162.stopVector_eval, scale_apply, P162.vector_eq_pair (scaledWordPath _ _ _),
    P163.scaledWord_eval hQ, wordVector_min, hmin]
  have hk : ⌊min τ U / P163.clockMesh Q⌋₊ ≤ ⌊F05.peelingTime Q * (U : ℝ)⌋₊ := by
    rw [← P163.floor_clock hQ U]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (min_le_right _ _) zero_le)
  have hs : (GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime Q)) fun k : ℕ =>
      WithLp.toLp 2 (fun a : Fin 2 =>
        ((P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * (start + k)) a -
          P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * start) a : ℤ) : ℝ)
            / P) : VectorPath) (min τ U) = WithLp.toLp 2 (fun a : Fin 2 =>
        ((P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b *
            (start + (⌊min τ U / P163.clockMesh Q⌋₊ : ℕ))) a -
          P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * start) a : ℤ) : ℝ)
            / P) := by
    change 0 < Real.toNNReal (1 / F05.peelingTime Q) at hm
    simp only [GMCTilings.stepPath, dite_eq_left hm]
    rfl
  rw [hs]
  set k := ⌊min τ U / P163.clockMesh Q⌋₊
  obtain ⟨c0, c1⟩ := wordVector_coord (fun j => w (σ j)) k
  have h := fun a => hσ (fun i => moveVec (w i)) a k hk
  ext a
  change (((P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b *
            (start + (k : ℕ))) a -
          P511.prefixPath (fun i => moveVec (w i)) (t + S20.directionSign b * start) a : ℤ) : ℝ)
            / P) = ((S20.directionSign b : ℝ) * (Q / P)) *
      (![0 + (wordVector (fun j => w (σ j)) k).1 / Q,
        0 + (wordVector (fun j => w (σ j)) k).2 / Q] a)
  rw [mul_add, ← add_assoc, h a, Int.cast_mul]
  fin_cases a
  · change _ = _ * (0 + (wordVector (fun j => w (σ j)) k).1 / Q)
    rw [c0]; field_simp; simp
  · change _ = _ * (0 + (wordVector (fun j => w (σ j)) k).2 / Q)
    rw [c1]; field_simp; simp

end CriticalFK.P1262
