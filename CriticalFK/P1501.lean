import CriticalFK.P578Plan
import CriticalFK.P1298Disc

/-! Gap 4 of P578: one large ring with prescribed chunks. The free runs are cut into four
independent lists; each has nearly the expected total with probability at least 1/2. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1501
open CriticalFK.I01 CriticalFK.P578

theorem chunkMass_append (u v : List ℕ) : chunkMass (u ++ v) = chunkMass u * chunkMass v := by
  unfold chunkMass
  rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]
  congr 2
  simp only [List.length_append, List.sum_append]; ring

theorem chunk_eq (n : ℕ) (r : List ℕ) :
    S13.chunkMass n r = if r.length = n then chunkMass r else 0 := by
  unfold S13.chunkMass chunkMass
  split_ifs
  · rw [P1298.geometric_product, ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rfl

/-- A free list of `n` runs whose total is `n` up to `ε`. -/
def Near (n : ℕ) (ε : ℝ) (a : List ℕ) : Prop := a.length = n ∧ |(a.sum : ℝ) - n| ≤ ε

/-- Chebyshev for `n` free runs. -/
theorem near_mass {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 4 * (n : ℝ) ≤ ε ^ 2) :
    (1/2 : ℝ≥0∞) ≤ ∑' a : List ℕ, if Near n ε a then chunkMass a else 0 := by
  have h1 : ∑' r : List ℕ, S13.chunkMass n r = 1 := by
    rw [← P161.lenSum_one n]
    refine tsum_congr fun r => ?_
    unfold S13.chunkMass
    split_ifs with h
    · rw [P1298.geometric_product, h]
    · rfl
  have h2 : ∀ r : List ℕ, S13.chunkMass n r ≤ (if Near n ε r then chunkMass r else 0) +
      S13.chunkMass n r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) * ENNReal.ofReal (1/ε^2) := by
    intro r
    by_cases h : r.length = n
    · by_cases h' : |(r.sum : ℝ) - n| ≤ ε
      · rw [ite_eq_left (show Near n ε r from ⟨h,h'⟩), chunk_eq, ite_eq_left h]
        exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_right' ?_
        rw [ENNReal.one_le_ofReal, mul_one_div, one_le_div (by positivity), ← sq_abs ((r.sum : ℝ) - n)]
        exact pow_le_pow_left₀ hε.le (not_le.1 h').le 2
    · rw [chunk_eq, ite_eq_right h]; exact zero_le
  have h3 := ENNReal.tsum_le_tsum h2
  rw [h1, ENNReal.tsum_add, ENNReal.tsum_mul_right, P1298.chunk_variance] at h3
  have h4 : 2 * (n : ℝ≥0∞) * ENNReal.ofReal (1/ε^2) ≤ 1/2 := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h5 : (1/2 : ℝ≥0∞) + 1/2 ≤
      (∑' a : List ℕ, if Near n ε a then chunkMass a else 0) + 1/2 := by
    rw [ENNReal.add_halves]
    exact h3.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞)).1 h5

/-- The ring with the free lists `a`, `b`, `d`, `c`. -/
def assemble (X Y a b d c : List ℕ) : List ℕ := a ++ (X ++ (b ++ (d ++ (Y ++ c))))

theorem assemble_mass (X Y a b d c : List ℕ) : chunkMass (assemble X Y a b d c) =
    (chunkMass X * chunkMass Y) * (chunkMass a * (chunkMass b * (chunkMass d * chunkMass c))) := by
  simp only [assemble, chunkMass_append]; ring

/-- Lengths and totals of the pieces give all the clauses of `RingFits`. -/
theorem fits {e : PassageCase} {P : ℝ} {X Y a b d c : List ℕ} {k m : ℕ}
    (h1 : 1 ≤ seamNear e P) (h2 : seamNear e P ≤ seamFar e P)
    (hm : seamFar e P ≤ m) (hm' : m + seamFar e P + 1 ≤ k)
    (hk1 : (jump e : ℝ) * P ≤ k) (hk2 : (k : ℝ) ≤ 2 * jump e * P)
    (hX : ChunkFits e P X) (hY : ChunkFits e P Y)
    (hv : 12 * ((e.regime.v : ℝ) / 1000 * P) ≤ k)
    (ha : Near (m - seamFar e P) ((e.regime.v : ℝ) / 1000 * P) a)
    (hb : Near (seamNear e P - 1) ((e.regime.v : ℝ) / 1000 * P) b)
    (hd : Near (seamNear e P) ((e.regime.v : ℝ) / 1000 * P) d)
    (hc : Near (k - m - seamFar e P - 1) ((e.regime.v : ℝ) / 1000 * P) c) :
    (assemble X Y a b d c).length = k ∧ RingFits e P X Y (assemble X Y a b d c) m := by
  obtain ⟨la,ha⟩ := ha
  obtain ⟨lb,hb⟩ := hb
  obtain ⟨ld,hd⟩ := hd
  obtain ⟨lc,hc⟩ := hc
  obtain ⟨lX,hX⟩ := hX
  obtain ⟨lY,hY⟩ := hY
  set ε := (e.regime.v : ℝ) / 1000 * P with hε
  have hL : chunkLength e P = seamFar e P - seamNear e P + 1 := rfl
  set N := seamNear e P
  set F := seamFar e P
  have hlen : (assemble X Y a b d c).length = k := by
    simp only [assemble, List.length_append]; omega
  have t1 : (assemble X Y a b d c).take m = a ++ (X ++ b) := by
    have : assemble X Y a b d c = (a ++ (X ++ b)) ++ (d ++ (Y ++ c)) := by simp [assemble]
    rw [this]
    exact List.take_left' (by simp only [List.length_append]; omega)
  have t2 : (assemble X Y a b d c).take (m + N) = a ++ (X ++ (b ++ d)) := by
    have : assemble X Y a b d c = (a ++ (X ++ (b ++ d))) ++ (Y ++ c) := by simp [assemble]
    rw [this]
    exact List.take_left' (by simp only [List.length_append]; omega)
  have t3 : (assemble X Y a b d c).take (m - N) = a ++ X.take (F - N) := by
    rw [assemble, show m - N = a.length + (F - N) by omega, List.take_length_add_append,
      List.take_append_of_le_length (by omega)]
  have t4 : (assemble X Y a b d c).drop (m - F) = X ++ (b ++ (d ++ (Y ++ c))) :=
    List.drop_left' la
  have t5 : (assemble X Y a b d c).drop (m + N) = Y ++ c := by
    have : assemble X Y a b d c = (a ++ (X ++ (b ++ d))) ++ (Y ++ c) := by simp [assemble]
    rw [this]
    exact List.drop_left' (by simp only [List.length_append]; omega)
  have x1 := abs_lt.1 (hX X.length le_rfl)
  have x2 := abs_lt.1 (hX (F - N) (by omega))
  have y1 := abs_lt.1 (hY Y.length le_rfl)
  rw [List.take_length] at x1 y1
  have ha := abs_le.1 ha
  have hb := abs_le.1 hb
  have hd := abs_le.1 hd
  have hc := abs_le.1 hc
  have n1 : ((m - F : ℕ) : ℝ) = m - F := by push_cast [hm]; ring
  have n2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by push_cast [h1]; ring
  have n3 : ((k - m - F - 1 : ℕ) : ℝ) = k - m - F - 1 := by
    rw [show k - m - F - 1 = k - (m + F + 1) by omega]; push_cast [hm']; ring
  have n4 : ((F - N : ℕ) : ℝ) = F - N := by push_cast [h2]; ring
  have n5 : (X.length : ℝ) = F - N + 1 := by rw [lX, hL]; push_cast [h2]; ring
  have n6 : (Y.length : ℝ) = F - N + 1 := by rw [lY, hL]; push_cast [h2]; ring
  rw [n1] at ha
  rw [n2] at hb
  rw [n3] at hc
  rw [n4] at x2
  rw [n5] at x1
  rw [n6] at y1
  have hs : ((assemble X Y a b d c).sum : ℝ) =
      a.sum + (X.sum + (b.sum + (d.sum + (Y.sum + c.sum)))) := by
    simp only [assemble, List.sum_append, Nat.cast_add]
  have h4 : (e.regime.v : ℝ) / 250 * P = 4 * ε := by rw [hε]; ring
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact hk1
  · rw [hlen]; exact hk2
  · rw [hlen, hs]; linarith
  · rw [hlen, hs]; linarith
  · rw [t4]; exact List.take_left' lX
  · rw [t5]; exact List.take_left' lY
  · rw [t1, t3, h4, abs_le]
    simp only [List.sum_append, Nat.cast_add]
    constructor <;> linarith
  · rw [t1, t2, h4, abs_le]
    simp only [List.sum_append, Nat.cast_add]
    constructor <;> linarith

end CriticalFK.P1501
