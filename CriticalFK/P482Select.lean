import CriticalFK.P482Ring

/-! Selection of slots of a closed boundary walk with short pinches: a cyclic sequence `c` of slots, each beginning
at the vertex where the one before ends, which passes every vertex once. It is one with the fewest slots. -/
noncomputable section
open Set
namespace CriticalFK.P482

/-- `c` is a cyclic selection with `M` slots of the walk `v` of period `k`; the gaps are at most `m`. -/
structure Sel {V : Type*} (v : ℤ → V) (k m M : ℤ) (c : ℤ → ℤ) : Prop where
  pos : 0 < M
  per : ∀ l, c (l + M) = c l + k
  lt : ∀ l, c l < c (l + 1)
  gap : ∀ l, c (l + 1) ≤ c l + 1 + m
  glue : ∀ l, v (c l + 1) = v (c (l + 1))

variable {V : Type*} {v : ℤ → V} {k m M : ℤ} {c : ℤ → ℤ}

theorem Sel.mono (h : Sel v k m M c) : StrictMono c := strictMono_int_of_lt_succ h.lt

theorem Sel.per_mul (h : Sel v k m M c) (l n : ℤ) : c (l + n * M) = c l + n * k := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show l + ((i : ℤ) + 1) * M = l + i * M + M by ring, h.per, ih]; ring
  | pred i ih =>
    have := h.per (l + (-(i : ℤ) - 1) * M)
    rw [show l + (-(i : ℤ) - 1) * M + M = l + -(i : ℤ) * M by ring, ih] at this
    linarith

theorem Sel.diff (h : Sel v k m M c) (l : ℤ) (n : ℕ) : (n : ℤ) ≤ c (l + n) - c l ∧ c (l + n) - c l ≤ n * (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.lt (l + n)
    have h2 := h.gap (l + n)
    push_cast
    rw [← add_assoc]
    constructor <;> nlinarith

theorem emod_step {M : ℤ} (hM : 0 < M) (j : ℤ) :
    (j % M + 1 < M ∧ (j + 1) % M = j % M + 1 ∧ (j + 1) / M = j / M) ∨
    (j % M + 1 = M ∧ (j + 1) % M = 0 ∧ (j + 1) / M = j / M + 1) := by
  have h0 := Int.emod_nonneg j hM.ne'
  have h1 := Int.emod_lt_of_pos j hM
  have h2 := Int.emod_add_mul_ediv j M
  rcases (show j % M + 1 < M ∨ j % M + 1 = M by omega) with h | h
  · left
    have := (Int.ediv_emod_unique hM (a := j + 1) (r := j % M + 1) (q := j / M)).2 ⟨by linarith, by omega, h⟩
    exact ⟨h, this.2, this.1⟩
  · right
    have := (Int.ediv_emod_unique hM (a := j + 1) (r := 0) (q := j / M + 1)).2
      ⟨by rw [mul_add, mul_one]; omega, le_rfl, hM⟩
    exact ⟨h, this.2, this.1⟩

/-- If a vertex is passed twice, there is a selection with fewer slots. -/
theorem Sel.shorten (h : Sel v k m M c) (hv : ∀ i, v (i + k) = v i)
    (hp : ∀ i j, v i = v j → ∃ n : ℤ, |i - j - n * k| ≤ m) (hm : 0 ≤ m) (hk : 4 * m + 4 < k)
    {a b : ℤ} (hab : a < b) (hb : c b - c a ≤ m) (he : v (c a) = v (c b)) :
    ∃ M' < M, ∃ c', Sel v k m M' c' := by
  have hbM : b < a + M := by
    by_contra hn
    have := h.mono.monotone (not_lt.1 hn)
    rw [h.per] at this; omega
  have hM' : 0 < M - (b - a) := by omega
  refine ⟨M - (b - a), by omega, fun j => c (b + j % (M - (b - a))) + j / (M - (b - a)) * k, ?_⟩
  have hvn : ∀ i n : ℤ, v (i + n * k) = v i := by
    intro i n
    induction n using Int.induction_on with
    | zero => simp
    | succ q ih => rw [show i + ((q : ℤ) + 1) * k = i + q * k + k by ring, hv, ih]
    | pred q ih => rw [← ih, ← hv (i + (-(q : ℤ) - 1) * k)]; congr 1; ring
  have key : ∀ j : ℤ, let c' := fun j => c (b + j % (M - (b - a))) + j / (M - (b - a)) * k
      c' j < c' (j + 1) ∧ c' (j + 1) ≤ c' j + 1 + m ∧ v (c' j + 1) = v (c' (j + 1)) := by
    intro j
    dsimp only
    rcases emod_step hM' j with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h2, h3]
      have e1 := h.lt (b + j % (M - (b - a)))
      have e2 := h.gap (b + j % (M - (b - a)))
      have e3 := h.glue (b + j % (M - (b - a)))
      rw [add_assoc] at e1 e2 e3
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hvn, ← e3, show ∀ x y : ℤ, x + y + 1 = x + 1 + y by intros; ring, hvn]
    · rw [h2, h3, add_zero, show b + j % (M - (b - a)) = (a - 1) + M by omega, h.per]
      have e1 := h.lt (a - 1)
      have e2 := h.gap (a - 1)
      have e3 := h.glue (a - 1)
      rw [sub_add_cancel] at e1 e2 e3
      have e4 := h.mono hab
      obtain ⟨n, hn⟩ := hp _ _ (e3.trans he)
      rw [abs_le] at hn
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with h' | h' | h'
        · have : n * k ≤ -k := by nlinarith
          omega
        · exact h'
        · have : k ≤ n * k := by nlinarith
          omega
      subst hn0
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hvn, ← he, ← e3, show c (a - 1) + k + j / (M - (b - a)) * k + 1 =
        c (a - 1) + 1 + (j / (M - (b - a)) + 1) * k by ring, hvn]
  refine ⟨hM', fun l => ?_, fun l => (key l).1, fun l => (key l).2.1, fun l => (key l).2.2⟩
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hM'.ne']
  ring

/-- **A selection which passes every vertex once.** -/
theorem exists_sel (hv : ∀ i, v (i + k) = v i) (hp : ∀ i j, v i = v j → ∃ n : ℤ, |i - j - n * k| ≤ m)
    (hm : 0 ≤ m) (hk : 4 * m + 4 < k) :
    ∃ M c, Sel v k m M c ∧ 3 ≤ M ∧ ∀ a b, v (c a) = v (c b) → M ∣ a - b := by
  classical
  have h0 : ∃ N : ℕ, ∃ c, Sel v k m N c := ⟨k.toNat, id, by
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨by omega, fun l => rfl, fun l => by simp, fun l => by simp [hm], fun l => rfl⟩⟩
  obtain ⟨c, hc⟩ := Nat.find_spec h0
  have hmin : ∀ M' < (Nat.find h0 : ℤ), ¬ ∃ c', Sel v k m M' c' := by
    rintro M' hM' ⟨c', hc'⟩
    have hp := hc'.pos
    refine Nat.find_min h0 (m := M'.toNat) (by omega) ⟨c', ?_⟩
    rwa [Int.toNat_of_nonneg hp.le]
  set M : ℤ := (Nat.find h0 : ℤ) with hM
  refine ⟨M, c, hc, ?_, fun a b e => ?_⟩
  · by_contra hn
    have h1 := (hc.diff 0 (Nat.find h0)).2
    have h2 := hc.per 0
    have h3 := hc.pos
    rw [← hM, h2] at h1
    have : M * (m + 1) ≤ 2 * (m + 1) := by nlinarith
    linarith
  · by_contra hd
    obtain ⟨n, hn⟩ := hp _ _ e
    rw [show c a - c b - n * k = c a - (c b + n * k) by ring, ← hc.per_mul, abs_le] at hn
    have hvn : v (c (b + n * M)) = v (c a) := by
      rw [e, hc.per_mul]
      have : Function.Periodic v k := hv
      simpa using this.int_mul n (c b)
    rcases lt_trichotomy a (b + n * M) with h | h | h
    · obtain ⟨M', h1, h2⟩ := hc.shorten hv hp hm hk h (by linarith) hvn.symm
      exact hmin M' h1 h2
    · exact hd ⟨n, by rw [h]; ring⟩
    · obtain ⟨M', h1, h2⟩ := hc.shorten hv hp hm hk h (by linarith) hvn
      exact hmin M' h1 h2

/-! The same for a ring. `k` slots; the inner side has only the pinches of a boundary of a map: vertices, and
edges passed in both directions. -/

structure Slots (Q : ℝ → ℝ → ℂ) (k m : ℤ) : Prop where
  ring : Ring Q
  nonneg : 0 ≤ m
  large : 4 * m + 4 < k
  coin : ∀ i j : ℤ, ∀ x ∈ Ico (0:ℝ) 1, ∀ x' ∈ Ico (0:ℝ) 1, Q ((i + x) / k) 0 = Q ((j + x') / k) 0 →
    (x = x' ∧ (k ∣ i - j ∨ x = 0)) ∨
    (Q (i / k) 0 = Q ((j + 1 : ℤ) / k) 0 ∧ Q ((i + 1 : ℤ) / k) 0 = Q (j / k) 0)
  pinch : ∀ i j : ℤ, Q (i / k) 0 = Q (j / k) 0 → ∃ n : ℤ, |i - j - n * k| ≤ m

variable {Q : ℝ → ℝ → ℂ}

/-- What the selection gives: the selected parts of the inner side form a simple closed curve. -/
structure Good (Q : ℝ → ℝ → ℂ) (k m M : ℤ) (c : ℤ → ℤ) : Prop where
  ring : Ring Q
  sel : Sel (fun i : ℤ => Q (i / k) 0) k m M c
  three : 3 ≤ M
  kpos : 0 < k
  short : 2 * (m + 1) < k
  inj : ∀ l l' : ℤ, ∀ x ∈ Ico (0:ℝ) 1, ∀ x' ∈ Ico (0:ℝ) 1,
    Q ((c l + x) / k) 0 = Q ((c l' + x') / k) 0 → M ∣ l - l' ∧ x = x'

theorem Slots.good {k m : ℤ} (h : Slots Q k m) : ∃ M c, Good Q k m M c := by
  have hk : 0 < k := by linarith [h.nonneg, h.large]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨M, c, hs, h3, hd⟩ := exists_sel (v := fun i : ℤ => Q (i / k) 0) (k := k) (m := m)
    (fun i => by
      have := h.ring.per (i / k) 0
      rwa [show (i : ℝ) / k + 1 = ((i + k : ℤ) : ℝ) / k by push_cast; field_simp] at this)
    h.pinch h.nonneg h.large
  refine ⟨M, c, h.ring, hs, h3, hk, by linarith [h.nonneg, h.large], fun l l' x hx x' hx' e => ?_⟩
  rcases h.coin _ _ x hx x' hx' e with ⟨rfl, ⟨n, hn⟩ | rfl⟩ | ⟨h1, h2⟩
  · refine ⟨⟨n, ?_⟩, rfl⟩
    have := hs.per_mul l' n
    have := hs.mono.injective ((show c l = c l' + n * k by linarith [mul_comm k n]).trans this.symm)
    rw [this]; ring
  · simp only [add_zero] at e
    exact ⟨hd _ _ e, rfl⟩
  · have e1 := hd _ _ (h1.trans (hs.glue l'))
    have e2 := hd _ _ ((hs.glue l).symm.trans h2)
    have h4 := dvd_sub e2 e1
    rw [show (l + 1 - l') - (l - (l' + 1)) = (2 : ℤ) by ring] at h4
    have : M ∣ 2 := h4
    exact absurd (Int.le_of_dvd (by norm_num) this) (by omega)

#print axioms Slots.good
end CriticalFK.P482
