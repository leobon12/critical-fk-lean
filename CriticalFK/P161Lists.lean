import CriticalFK.S08DefsLaws
import CriticalFK.F10BinomialKernel

/-! Sums over run vectors of a fixed length; stars and bars; exponential moments. -/
noncomputable section
open scoped NNReal ENNReal BigOperators Classical
namespace CriticalFK.P161

/-- Sum over all run vectors with exactly `k` entries. -/
def lenSum (k : ℕ) (H : List ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' r : List ℕ, if r.length = k then H r else 0

lemma lenSum_mono {k : ℕ} {H G : List ℕ → ℝ≥0∞} (h : ∀ r, r.length = k → H r ≤ G r) :
    lenSum k H ≤ lenSum k G := by
  refine ENNReal.tsum_le_tsum fun r => ?_
  split_ifs with hr
  · exact h r hr
  · exact le_rfl

lemma lenSum_congr {k : ℕ} {H G : List ℕ → ℝ≥0∞} (h : ∀ r, r.length = k → H r = G r) :
    lenSum k H = lenSum k G :=
  le_antisymm (lenSum_mono fun r hr => (h r hr).le) (lenSum_mono fun r hr => (h r hr).ge)

lemma lenSum_mul_left (k : ℕ) (a : ℝ≥0∞) (H : List ℕ → ℝ≥0∞) :
    lenSum k (fun r => a * H r) = a * lenSum k H := by
  rw [lenSum, lenSum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun r => by split_ifs <;> simp

lemma lenSum_zero (H : List ℕ → ℝ≥0∞) : lenSum 0 H = H [] := by
  rw [lenSum, tsum_eq_single []]
  · simp
  · intro r hr; rw [ite_eq_right]; simpa using hr

/-- Lists over a type: split off the first entry when the empty list has weight zero. -/
lemma tsum_list_cons {α : Type*} (H : List α → ℝ≥0∞) (h0 : H [] = 0) :
    ∑' r, H r = ∑' a, ∑' r, H (a :: r) := by
  rw [← ENNReal.tsum_prod (f := fun a r => H (a :: r))]
  have hinj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h
    simpa using h
  refine (hinj.tsum_eq (f := H) ?_).symm
  intro r hr
  cases r with
  | nil => exact absurd h0 hr
  | cons a r => exact ⟨(a, r), rfl⟩

lemma lenSum_succ (k : ℕ) (H : List ℕ → ℝ≥0∞) :
    lenSum (k + 1) H = ∑' a, lenSum k (fun r => H (a :: r)) := by
  rw [lenSum, tsum_list_cons _ (by simp)]
  simp [lenSum]

/-- Stars and bars. -/
lemma lenSum_count (k l : ℕ) :
    lenSum k (fun r => if r.sum = l then 1 else 0) = (Nat.multichoose k l : ℝ≥0∞) := by
  induction k generalizing l with
  | zero => cases l <;> simp [lenSum_zero]
  | succ k ihk =>
    induction l with
    | zero =>
      rw [lenSum_succ, tsum_eq_single 0]
      · simpa using ihk 0
      · intro a ha
        rw [lenSum]
        simp [ha]
    | succ l ihl =>
      rw [lenSum_succ, tsum_eq_zero_add' ENNReal.summable, Nat.multichoose_succ_succ, Nat.cast_add,
        ← ihl, lenSum_succ]
      congr 1
      · simpa using ihk (l + 1)
      · refine tsum_congr fun a => lenSum_congr fun r _ => ?_
        simp only [List.sum_cons]
        exact if_congr (by omega) rfl rfl

lemma lenSum_sum (k : ℕ) (φ : ℕ → ℝ≥0∞) :
    lenSum k (fun r => φ r.sum) = ∑' l, (Nat.choose (k + l - 1) l : ℝ≥0∞) * φ l := by
  have h : ∀ r : List ℕ, (if r.length = k then φ r.sum else 0) =
      ∑' l, (if r.length = k then (if r.sum = l then 1 else 0) else 0) * φ l := by
    intro r
    rw [tsum_eq_single r.sum]
    · split_ifs <;> simp_all
    · intro l hl; simp [Ne.symm hl]
  rw [lenSum, tsum_congr h, ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  rw [ENNReal.tsum_mul_right, ← Nat.multichoose_eq, ← lenSum_count, lenSum]

/-- Generating function of one geometric variable. -/
def geoM (z : ℝ≥0∞) : ℝ≥0∞ := ∑' a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * z ^ a

lemma geoM_ofReal {z : ℝ} (h0 : 0 ≤ z) (h2 : z < 2) :
    geoM (ENNReal.ofReal z) = ENNReal.ofReal (1 / (2 - z)) := by
  have hs := (hasSum_geometric_of_lt_one (r := z / 2) (by positivity) (by linarith)).mul_left (1 / 2)
  have e : ∀ a : ℕ, (1 / 2 : ℝ≥0∞) ^ (a + 1) * ENNReal.ofReal z ^ a =
      ENNReal.ofReal (1 / 2 * (z / 2) ^ a) := by
    intro a
    have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [hh, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow h0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [div_pow, pow_succ, div_pow]; ring
  rw [geoM, tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hs.summable,
    hs.tsum_eq]
  congr 1
  have : 2 - z ≠ 0 := by linarith
  have : 1 - z / 2 ≠ 0 := by intro h; apply this; linarith
  field_simp

lemma geoM_one : geoM 1 = 1 := by
  have h := geoM_ofReal (z := 1) (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_one] at h
  rw [h]; norm_num

/-- Exponential moment of a partial sum of independent geometric variables. -/
lemma lenSum_mgf (z : ℝ≥0∞) (k i : ℕ) (hi : i ≤ k) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * z ^ (r.take i).sum) = geoM z ^ i := by
  induction k generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            simp [lenSum_zero]
  | succ k ih =>
    rw [lenSum_succ]
    cases i with
    | zero =>
      have h := ih 0 (Nat.zero_le _)
      simp only [List.take_zero, List.sum_nil, pow_zero, mul_one] at h ⊢
      have e : ∀ a : ℕ, lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + 1 + (a :: r).sum)) =
          (1 / 2 : ℝ≥0∞) ^ (a + 1) * 1 ^ a := by
        intro a
        calc _ = lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (a + 1) * (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) := by
              refine lenSum_congr fun r _ => ?_
              rw [List.sum_cons, ← pow_add]; congr 1; omega
          _ = _ := by rw [lenSum_mul_left, h, one_pow]
      rw [tsum_congr e]; exact geoM_one
    | succ i =>
      have h := ih i (by omega)
      have e : ∀ a : ℕ, lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + 1 + (a :: r).sum) *
          z ^ ((a :: r).take (i + 1)).sum) = ((1 / 2 : ℝ≥0∞) ^ (a + 1) * z ^ a) * geoM z ^ i := by
        intro a
        rw [← h, ← lenSum_mul_left]
        refine lenSum_congr fun r _ => ?_
        rw [List.take_succ_cons, List.sum_cons, List.sum_cons, pow_add z,
          show k + 1 + (a + r.sum) = (a + 1) + (k + r.sum) by omega, pow_add]
        ring
      rw [tsum_congr e, ENNReal.tsum_mul_right, ← geoM, pow_succ']

end CriticalFK.P161
