import CriticalFK.P1598Env

/-! P1598: sum over all codes of one shape. The size of a caller is a function of the ring and of the coordinates
of earlier callers; its steps form a chain; its last disk has the perimeter at the end of the chain. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- Steps and last disk of one caller. -/
abbrev Coord := List Item × S08.Filling

theorem chain_tsum {A S D : Type*} (nxt : S → A → S) (w : ℕ → S → A → ℝ≥0∞) (g : D → S → ℝ≥0∞) : ∀ (l : List A) t s,
    ∑' d, chainWeight nxt w (g d) t s l = chainWeight nxt w (fun s => ∑' d, g d s) t s l := by
  intro l
  induction l with
  | nil => intro t s; rfl
  | cons a l ih => intro t s; simp only [chainWeight]; rw [ENNReal.tsum_mul_left, ih]

theorem chain_eval {A S : Type*} (nxt : S → A → S) (w : ℕ → S → A → ℝ≥0∞) (g : S → ℝ≥0∞) (σ : ℕ → S) (d : A) :
    ∀ (l : List A) t, (∀ i < l.length, σ (t+i+1) = nxt (σ (t+i)) (l.getD i d)) →
      chainWeight nxt w g t (σ t) l = (∏ i ∈ Finset.range l.length, w (t+i) (σ (t+i)) (l.getD i d)) * g (σ (t+l.length)) := by
  intro l
  induction l with
  | nil => intro t _; simp [chainWeight]
  | cons a l ih =>
    intro t h
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    simp only [chainWeight, ← h0]
    rw [ih (t+1) fun i hi => by
      have := h (i+1) (by simp; omega)
      rw [List.getD_cons_succ] at this
      rw [show t + 1 + i = t + (i+1) by omega]; exact this]
    rw [List.length_cons, Finset.prod_range_succ', List.getD_cons_zero, Nat.add_zero, mul_right_comm, mul_comm (w t _ _),
      show t + 1 + l.length = t + (l.length + 1) by omega]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.getD_cons_succ, show t + 1 + i = t + (i+1) by omega]

section
variable {n : ℕ} (rk : Fin n → ℕ) (L : Fin n → ℕ) (W : Fin n → ℕ → ℕ → Item → ℝ≥0∞) (g : Fin n → S08.Filling → ℝ≥0∞)
  (sz : List ℕ → (Fin n → Coord) → Fin n → ℕ) (ρ : List ℕ → ℝ≥0∞)

def coordWeight (i : Fin n) (s : ℕ) (v : Coord) : ℝ≥0∞ :=
  if v.1.length = L i then chainWeight nx (W i) (fun s' => if v.2.1 = s' then g i v.2 else 0) 0 s v.1 else 0

def totalWeight (q : List ℕ × (Fin n → Coord)) : ℝ≥0∞ :=
  ρ q.1 * ∏ i, coordWeight L W g i (sz q.1 q.2 i) (q.2 i)

variable {rk L W g sz ρ}

theorem coord_sum {b : ℕ → ℝ≥0∞} {τ : ℝ≥0∞} (i : Fin n) (hb : ∀ t < L i, ∀ s, ∑' z, W i t s z ≤ b t)
    (hg : ∀ s, ∑' D : S08.Filling, (if D.1 = s then g i D else 0) ≤ τ) (s : ℕ) :
    ∑' v, coordWeight L W g i s v ≤ (∏ t ∈ Finset.range (L i), b t) * τ := by
  rw [ENNReal.tsum_prod']
  have h := chain_sum nx (W i) (fun s' => ∑' D : S08.Filling, (if D.1 = s' then g i D else 0)) hg b (L i) 0
    (fun t ht s => by simpa using hb t ht s) s
  simp only [Nat.zero_add] at h
  refine le_trans (le_of_eq (tsum_congr fun l => ?_)) h
  unfold coordWeight
  dsimp only
  split_ifs with hl
  · exact chain_tsum nx (W i) (fun (D : S08.Filling) s' => if D.1 = s' then g i D else 0) l 0 s
  · simp

/-- **Sum over all codes of one shape.** -/
theorem tree_total {b : Fin n → ℕ → ℝ≥0∞} {τ : Fin n → ℝ≥0∞} {B : ℝ≥0∞}
    (hsz : ∀ R o o' i, (∀ j, rk j < rk i → o j = o' j) → sz R o i = sz R o' i)
    (hb : ∀ i, ∀ t < L i, ∀ s, ∑' z, W i t s z ≤ b i t)
    (hg : ∀ i s, ∑' D : S08.Filling, (if D.1 = s then g i D else 0) ≤ τ i) (hρ : ∑' R, ρ R ≤ B) :
    ∑' q, totalWeight L W g sz ρ q ≤ B * ∏ i, ((∏ t ∈ Finset.range (L i), b i t) * τ i) := by
  rw [ENNReal.tsum_prod']
  refine le_trans (ENNReal.tsum_le_tsum fun R => ?_) (le_trans (le_of_eq ENNReal.tsum_mul_right) (mul_le_mul_left hρ _))
  unfold totalWeight
  dsimp only
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  refine rank_sum rk (fun i o => coordWeight L W g i (sz R o i) (o i)) (fun i => (∏ t ∈ Finset.range (L i), b i t) * τ i) ?_ ?_
  · intro i o o' h1 h2
    rw [h1, hsz R o o' i h2]
  · intro i o
    refine le_trans (le_of_eq (tsum_congr fun v => ?_)) (coord_sum i (hb i) (hg i) (sz R o i))
    rw [Function.update_self, hsz R (Function.update o i v) o i fun j hj => by
      rw [Function.update_of_ne]; rintro rfl; exact lt_irrefl _ hj]

end

end CriticalFK.P1598
