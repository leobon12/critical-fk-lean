import CriticalFK.P2023Law
import CriticalFK.P1691Slim

/-! P2023: names and areas fix the perimeters. A child which shares infinitely many labels with its parent has a perimeter whose ratio to that of the
parent is read from the places of the labels (`ratio_eq`); the unit is fixed by the law of large numbers for the unit areas of the children near the target
(`even_unit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2023
open P1691 (Slim)

/-- Reading of one node: it goes on with the list of its parent; places of the labels; perimeter; area. -/
def goes (s : Slim) : Prop := s.1 = true ∧ s.2.1 = 0
def pl (s : Slim) (j : ℕ) : ℝ := s.2.2.2.2 j
def here (s : Slim) (j : ℕ) : Prop := pl s j < 1
def pr (s : Slim) : ℝ := s.2.2.2.1
def ar (s : Slim) : ℝ≥0∞ := s.2.2.1
/-- The first label on the rim (the target). -/
def first (s : Slim) (i : ℕ) : Prop := here s i ∧ ∀ j < i, ¬ here s j

theorem first.unique {s : Slim} {i j : ℕ} (h : first s i) (h' : first s j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h.1 (h'.2 i h1)
  · exact h1
  · exact absurd h'.1 (h.2 j h1)

/-- A node A and its children C: labels which go on. The modulus M is a perimeter (not known). -/
structure Ties (A : Slim) (C : ℕ → Slim) : Prop where
  pos : 0 < pr A
  kid : ∀ k, goes (C k) → 0 < pr (C k)
  up : ∀ k j, goes (C k) → here (C k) j → here A j
  rel : ∃ M > 0, ∀ k, goes (C k) → ∀ i j, here (C k) i → here (C k) j → ∃ z : ℤ, (pl (C k) i - pl (C k) j) * pr (C k) - (pl A i - pl A j) * pr A = z * M
  many : ∀ k, goes (C k) → (∃ j, here (C k) j) → {j | here (C k) j}.Infinite
  inj : ∀ k, goes (C k) → ∀ i j, here (C k) i → pl (C k) i = pl (C k) j → i = j
  low : ∃ L ≥ 0, ∀ j, here A j → -L ≤ pl A j
  nonneg' : ∀ k j, goes (C k) → here (C k) j → 0 ≤ pl (C k) j

/-- Children all of whose labels lie at most δ behind the target. -/
def Near (A : Slim) (C : ℕ → Slim) (δ : ℝ) : Set ℕ :=
  {k | goes (C k) ∧ (∃ j, here (C k) j) ∧ ∀ i, first A i → ∀ j, here (C k) j → Int.fract (pl A j - pl A i) ≤ δ}

def unitArea (C : ℕ → Slim) (k : ℕ) : ℝ := (ar (C k)).toReal / pr (C k) ^ 2

/-- The unit areas of the children near the target have the empirical law F. -/
def Even (F : ℝ → ℝ) (A : Slim) (C : ℕ → Slim) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (Near A C (1 / ((n : ℝ) + 1))).Infinite ∧ Fair F (unitArea C) (Near A C (1 / ((n : ℝ) + 1)))

/-- Two points of an infinite set of pairs in the unit square which are close to each other. -/
theorem close_pair {J : Set ℕ} (hJ : J.Infinite) {f g : ℕ → ℝ} (hf : ∀ j ∈ J, f j ∈ Icc (0 : ℝ) 1) (hg : ∀ j ∈ J, g j ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ |f i - f j| < ε ∧ |g i - g j| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hn0 : (0 : ℝ) < n := (inv_pos.2 hε).trans hn
  let φ : ℕ → ℕ × ℕ := fun j => (⌊f j * n⌋₊, ⌊g j * n⌋₊)
  have hm : MapsTo φ J (Iic n ×ˢ Iic n) := fun j hj => by
    refine ⟨?_, ?_⟩
    · exact Nat.floor_le_of_le (by nlinarith [(hf j hj).2])
    · exact Nat.floor_le_of_le (by nlinarith [(hg j hj).2])
  obtain ⟨i, hi, j, hj, hij, he⟩ := hJ.exists_ne_map_eq_of_mapsTo hm ((finite_Iic n).prod (finite_Iic n))
  have key : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ⌊x * n⌋₊ = ⌊y * n⌋₊ → |x - y| < ε := fun {x y} hx hy h => by
    have a1 := Nat.floor_le (mul_nonneg hx hn0.le)
    have a2 := Nat.lt_floor_add_one (x * n)
    have a3 := Nat.floor_le (mul_nonneg hy hn0.le)
    have a4 := Nat.lt_floor_add_one (y * n)
    rw [h] at a1 a2
    have h1 : |x - y| * n < 1 := by
      rw [show |x - y| * (n : ℝ) = |(x - y) * n| by rw [abs_mul, abs_of_pos hn0], abs_lt]; constructor <;> nlinarith
    have h2 : 1 < ε * n := by rwa [inv_lt_iff_one_lt_mul₀ hε, mul_comm] at hn
    exact lt_of_mul_lt_mul_right (h1.trans h2) hn0.le
  exact ⟨i, hi, j, hj, hij, key (hf i hi).1 (hf j hj).1 (congrArg Prod.fst he), key (hg i hi).1 (hg j hj).1 (congrArg Prod.snd he)⟩

/-- The same names: presence, source and places of the labels. -/
def Alike (s s' : Slim) : Prop := s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ ∀ j, pl s' j = pl s j

theorem Alike.goes {s s' : Slim} (h : Alike s s') : goes s' ↔ goes s := by unfold P2023.goes; rw [h.1, h.2.1]
theorem Alike.here {s s' : Slim} (h : Alike s s') (j : ℕ) : here s' j ↔ here s j := by unfold P2023.here; rw [h.2.2]
theorem Alike.first {s s' : Slim} (h : Alike s s') (j : ℕ) : first s' j ↔ first s j := by unfold P2023.first; simp only [h.here]

theorem Alike.near {A A' : Slim} {C C' : ℕ → Slim} (h : Alike A A') (hC : ∀ k, Alike (C k) (C' k)) (δ : ℝ) : Near A' C' δ = Near A C δ := by
  ext k
  simp only [Near, mem_ofPred_eq, (hC k).goes, (hC k).here, h.first, h.2.2]

/-- **Names give the ratio.** -/
theorem ratio_eq {A A' : Slim} {C C' : ℕ → Slim} (h : Ties A C) (h' : Ties A' C') (hA : Alike A A') (hC : ∀ k, Alike (C k) (C' k)) {k : ℕ}
    (hk : goes (C k)) (hj : ∃ j, here (C k) j) : pr (C' k) * pr A = pr (C k) * pr A' := by
  obtain ⟨M, hM, r⟩ := h.rel
  obtain ⟨M', hM', r'⟩ := h'.rel
  have hk' := (hC k).goes.2 hk
  have p1 := h.pos
  have p2 := h'.pos
  have q1 := h.kid k hk
  have q2 := h'.kid k hk'
  obtain ⟨L, hL, hlow⟩ := h.low
  have hL1 : 0 < 1 + L := by linarith
  set ε := min (M / (pr (C k) + pr A)) (M' / (pr (C' k) + pr A')) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨i, hi, j, hj, hij, d1, d2⟩ := close_pair (h.many k hk hj) (f := pl (C k)) (g := fun j => (pl A j + L) / (1 + L))
    (fun j hj => ⟨h.nonneg' k j hk hj, hj.le⟩)
    (fun j hj => ⟨div_nonneg (by linarith [hlow j (h.up k j hk hj)]) hL1.le, (div_le_one hL1).2 (by
      have : pl A j < 1 := h.up k j hk hj
      linarith)⟩) (ε := ε / (1 + L)) (by positivity)
  replace d1 : |pl (C k) i - pl (C k) j| < ε := d1.trans_le (div_le_self hε0.le (by linarith))
  replace d2 : |pl A i - pl A j| < ε := by
    have e : (pl A i + L) / (1 + L) - (pl A j + L) / (1 + L) = (pl A i - pl A j) / (1 + L) := by ring
    simp only [e] at d2
    rw [abs_div, abs_of_pos hL1] at d2
    exact (div_lt_div_iff_of_pos_right hL1).1 d2
  set x := pl (C k) i - pl (C k) j with hx
  set y := pl A i - pl A j with hy
  have hx0 : x ≠ 0 := fun h0 => hij (h.inj k hk i j hi (sub_eq_zero.1 h0))
  have key : ∀ {p q M : ℝ}, 0 < p → 0 < q → 0 < M → |x| < M / (p + q) → |y| < M / (p + q) → (∃ z : ℤ, x * p - y * q = z * M) → x * p = y * q := by
    intro p q M hp hq hM b1 b2 ⟨z, hz⟩
    have hz0 : |(z : ℝ)| < 1 := by
      have c1 : |(z : ℝ)| * M < M := by
        rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, ← hz]
        calc |x * p - y * q| ≤ |x * p| + |y * q| := abs_sub _ _
          _ = |x| * p + |y| * q := by rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq]
          _ < M / (p + q) * p + M / (p + q) * q := by gcongr
          _ = M := by field_simp
      exact lt_of_mul_lt_mul_right (by rwa [one_mul]) hM.le
    have : z = 0 := by
      have : |z| < 1 := by exact_mod_cast hz0
      exact Int.abs_lt_one_iff.1 this
    rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hz
    exact hz
  have e1 := key q1 p1 hM (d1.trans_le (min_le_left _ _)) (d2.trans_le (min_le_left _ _)) (r k hk i j hi hj)
  have e2 := key q2 p2 hM' (d1.trans_le (min_le_right _ _)) (d2.trans_le (min_le_right _ _)) (by
    have := r' k hk' i j (((hC k).here i).2 hi) (((hC k).here j).2 hj)
    rwa [(hC k).2.2, (hC k).2.2, hA.2.2, hA.2.2] at this)
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, zero_mul] at e1; exact mul_ne_zero hx0 q1.ne' e1
  have : (x * y) * (pr (C' k) * pr A) = (x * y) * (pr (C k) * pr A') := by linear_combination (y * pr A) * e2 - (y * pr A') * e1
  exact mul_left_cancel₀ (mul_ne_zero hx0 hy0) this

/-- **Areas give the unit.** -/
theorem even_unit {F : ℝ → ℝ} (hF : Proper F) {A A' : Slim} {C C' : ℕ → Slim} (h : Ties A C) (h' : Ties A' C') (hA : Alike A A')
    (hC : ∀ k, Alike (C k) (C' k)) (e : Even F A C) (e' : Even F A' C') (hp : ∀ k, goes (C k) → 0 < (ar (C k)).toReal) {t : ℝ} (ht : 0 < t)
    (ha : ∀ k, ar (C' k) = ar (C k) / ENNReal.ofReal (t ^ 2)) : pr A' = pr A / t := by
  obtain ⟨N, hN⟩ := e
  obtain ⟨N', hN'⟩ := e'
  obtain ⟨i1, f1⟩ := hN _ (le_max_left N N')
  obtain ⟨-, f2⟩ := hN' _ (le_max_right N N')
  rw [hA.near hC] at f2
  set K := Near A C (1 / (((max N N' : ℕ) : ℝ) + 1))
  have p1 := h.pos
  have p2 := h'.pos
  have hc : ∀ k ∈ K, unitArea C' k = (pr A / (t * pr A')) ^ 2 * unitArea C k := fun k hk => by
    have q1 := h.kid k hk.1
    have q2 := h'.kid k ((hC k).goes.2 hk.1)
    have r := ratio_eq h h' hA hC hk.1 hk.2.1
    have r2 : pr (C' k) = pr (C k) * pr A' / pr A := by field_simp; exact r
    unfold unitArea
    rw [ha, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), r2]
    field_simp
  have := unit_eq hF (X := unitArea C) (X' := unitArea C') (K := K) f1 f2 (c := (pr A / (t * pr A')) ^ 2) (by positivity)
    hc (fun k hk => div_pos (hp k hk.1) (pow_pos (h.kid k hk.1) 2))
  have h1 : pr A / (t * pr A') = 1 := (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 this
  field_simp at h1 ⊢
  linarith

/-! ### Renumbered labels -/

/-- B is A with the labels numbered by σ. -/
structure Ren (σ : ℕ → Option ℕ) (A B : Slim) : Prop where
  there : B.1 = A.1
  source : B.2.1 = A.2.1
  area : ar B = ar A
  per : pr B = pr A
  onto : ∀ n j, σ n = some j → pl B n = pl A j
  off : ∀ n, σ n = none → 1 ≤ pl B n

variable {σ : ℕ → Option ℕ} {A B : Slim} {C D : ℕ → Slim}

theorem Ren.goes (h : Ren σ A B) : goes B ↔ goes A := by unfold P2023.goes; rw [h.there, h.source]

theorem Ren.here (h : Ren σ A B) (n : ℕ) : here B n ↔ ∃ j, σ n = Option.some j ∧ here A j := by
  unfold P2023.here
  cases hσ : σ n with
  | none => exact ⟨fun h1 => absurd h1 (not_lt.2 (h.off n hσ)), fun ⟨j, h1, _⟩ => by cases h1⟩
  | some j => rw [h.onto n j hσ]; exact ⟨fun h1 => ⟨j, rfl, h1⟩, fun ⟨j', h1, h2⟩ => by cases h1; exact h2⟩

/-- The numbers keep the order and cover the labels of A. -/
structure Good (σ : ℕ → Option ℕ) (A : Slim) : Prop where
  order : ∀ n n' j j', σ n = some j → σ n' = some j' → (n < n' ↔ j < j')
  cover : ∀ j, here A j → ∃ n, σ n = some j

theorem Good.inj (g : Good σ A) {n n' j : ℕ} (h : σ n = some j) (h' : σ n' = some j) : n = n' := by
  have h1 := (g.order n n' j j h h').not.2 (lt_irrefl _)
  have h2 := (g.order n' n j j h' h).not.2 (lt_irrefl _)
  omega

theorem Ren.first (h : Ren σ A B) (g : Good σ A) (n : ℕ) : P2023.first B n ↔ ∃ j, σ n = some j ∧ P2023.first A j := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, h3, h4⟩ := (h.here n).1 h1
    refine ⟨j, h3, h4, fun i hi h5 => ?_⟩
    obtain ⟨m, hm⟩ := g.cover i h5
    exact h2 m ((g.order m n i j hm h3).2 hi) ((h.here m).2 ⟨i, hm, h5⟩)
  · rintro ⟨j, h3, h4, h5⟩
    refine ⟨(h.here n).2 ⟨j, h3, h4⟩, fun m hm h6 => ?_⟩
    obtain ⟨i, h7, h8⟩ := (h.here m).1 h6
    exact h5 i ((g.order m n i j h7 h3).1 hm) h8

/-- A node with its children, both renumbered. -/
structure Rens (σ : ℕ → Option ℕ) (A B : Slim) (C D : ℕ → Slim) : Prop where
  top : Ren σ A B
  good : Good σ A
  same : ∀ k, goes (D k) ↔ goes (C k)
  kid : ∀ k, P2023.goes (C k) → Ren σ (C k) (D k)

theorem Rens.ties (h : Rens σ A B C D) (t : Ties A C) : Ties B D := by
  have hh : ∀ {k n}, P2023.goes (D k) → P2023.here (D k) n → ∃ j, σ n = some j ∧ here (C k) j ∧ pl (D k) n = pl (C k) j ∧ here B n ∧ pl B n = pl A j := fun {k n} hg hn => by
    have hg' := (h.same k).1 hg
    obtain ⟨j, h1, h2⟩ := ((h.kid k hg').here n).1 hn
    exact ⟨j, h1, h2, (h.kid k hg').onto n j h1, (h.top.here n).2 ⟨j, h1, t.up k j hg' h2⟩, h.top.onto n j h1⟩
  refine ⟨by rw [h.top.per]; exact t.pos, fun k hk => ?_, fun k n hg hn => ?_, ?_, fun k hg ⟨n, hn⟩ => ?_, fun k hg n n' hn he => ?_, ?_, fun k n hg hn => ?_⟩
  · have := (h.same k).1 hk
    rw [(h.kid k this).per]; exact t.kid k this
  · obtain ⟨_, _, _, _, h1, _⟩ := hh hg hn; exact h1
  · obtain ⟨M, hM, hr⟩ := t.rel
    refine ⟨M, hM, fun k hg n n' hn hn' => ?_⟩
    have hg' := (h.same k).1 hg
    obtain ⟨j, _, h2, h3, _, h4⟩ := hh hg hn
    obtain ⟨j', _, h2', h3', _, h4'⟩ := hh hg hn'
    rw [h3, h3', h4, h4', h.top.per, (h.kid k hg').per]
    exact hr k hg' j j' h2 h2'
  · have hg' := (h.same k).1 hg
    obtain ⟨j, _, h2, _⟩ := hh hg hn
    have hinf := t.many k hg' ⟨j, h2⟩
    refine fun hfin => hinf ((hfin.image fun n => (σ n).getD 0).subset fun i hi => ?_)
    obtain ⟨m, hm⟩ := h.good.cover i (t.up k i hg' hi)
    exact ⟨m, ((h.kid k hg').here m).2 ⟨i, hm, hi⟩, by simp [hm]⟩
  · have hg' := (h.same k).1 hg
    have hn' : here (D k) n' := by unfold P2023.here at hn ⊢; rwa [← he]
    obtain ⟨j, h1, h2, h3, _⟩ := hh hg hn
    obtain ⟨j', h1', h2', h3', _⟩ := hh hg hn'
    have := t.inj k hg' j j' h2 (by rw [← h3, ← h3', he])
    subst this
    exact h.good.inj h1 h1'
  · obtain ⟨L, hL, hl⟩ := t.low
    refine ⟨L, hL, fun n hn => ?_⟩
    obtain ⟨j, h1, h2⟩ := (h.top.here n).1 hn
    rw [h.top.onto n j h1]; exact hl j h2
  · obtain ⟨j, _, h2, h3, _⟩ := hh hg hn
    rw [h3]; exact t.nonneg' k j ((h.same k).1 hg) h2

theorem Rens.some_kid (h : Rens σ A B C D) (t : Ties A C) (hs : ∃ k, P2023.goes (C k) ∧ ∃ j, here (C k) j) : ∃ k, P2023.goes (D k) ∧ ∃ j, here (D k) j := by
  obtain ⟨k, h1, j, h2⟩ := hs
  obtain ⟨n, hn⟩ := h.good.cover j (t.up k j h1 h2)
  exact ⟨k, (h.same k).2 h1, n, ((h.kid k h1).here n).2 ⟨j, hn, h2⟩⟩

theorem Rens.near (h : Rens σ A B C D) (t : Ties A C) (δ : ℝ) : Near B D δ = Near A C δ := by
  ext k
  by_cases hg : P2023.goes (C k)
  swap
  · exact ⟨fun h1 => absurd ((h.same k).1 h1.1) hg, fun h1 => absurd h1.1 hg⟩
  have hD := (h.same k).2 hg
  constructor
  · rintro ⟨-, ⟨n, hn⟩, h2⟩
    obtain ⟨j, h3, h4⟩ := ((h.kid k hg).here n).1 hn
    refine ⟨hg, ⟨j, h4⟩, fun i hi l hl => ?_⟩
    obtain ⟨n₁, e1⟩ := h.good.cover i hi.1
    obtain ⟨n₂, e2⟩ := h.good.cover l (t.up k l hg hl)
    have := h2 n₁ ((h.top.first h.good n₁).2 ⟨i, e1, hi⟩) n₂ (((h.kid k hg).here n₂).2 ⟨l, e2, hl⟩)
    rwa [h.top.onto _ _ e1, h.top.onto _ _ e2] at this
  · rintro ⟨-, ⟨j, hj⟩, h2⟩
    obtain ⟨n, hn⟩ := h.good.cover j (t.up k j hg hj)
    refine ⟨hD, ⟨n, ((h.kid k hg).here n).2 ⟨j, hn, hj⟩⟩, fun n₁ h1 n₂ h3 => ?_⟩
    obtain ⟨i, e1, hi⟩ := (h.top.first h.good n₁).1 h1
    obtain ⟨l, e2, hl⟩ := ((h.kid k hg).here n₂).1 h3
    rw [h.top.onto _ _ e1, h.top.onto _ _ e2]
    exact h2 i hi l hl

theorem Fair.congr {F : ℝ → ℝ} {X X' : ℕ → ℝ} {K : Set ℕ} (h : Fair F X K) (he : ∀ k ∈ K, X' k = X k) : Fair F X' K := by
  intro s
  rw [show {i | i ∈ K ∧ X' i ≤ s} = {i | i ∈ K ∧ X i ≤ s} by
    ext i; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [he i h1] at h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [he i h1]⟩⟩]
  exact h s

theorem Rens.even {F : ℝ → ℝ} (h : Rens σ A B C D) (t : Ties A C) (e : Even F A C) : Even F B D := by
  obtain ⟨N, hN⟩ := e
  refine ⟨N, fun n hn => ?_⟩
  rw [h.near t]
  refine ⟨(hN n hn).1, (hN n hn).2.congr fun k hk => ?_⟩
  unfold unitArea
  rw [(h.kid k hk.1).per, (h.kid k hk.1).area]

end CriticalFK.P2023
