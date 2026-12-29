import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! P1739, the combinatorial half of p. 178. Good centres `i ∈ F` own open intervals `(l i, r i)` which
contain `[i-G, i+G]`; the grid points of the window which are not in `F` are in `B`. Going from `u` to
`v` greedily (always the interval which reaches furthest) costs `κ` for each interval, `ωb` for each
bad grid point, and `ωa` at both ends. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1739

/-- The data of a chain of intervals. -/
structure Chain (D : ℝ → ℝ → ℝ) (F B : Finset ℕ) (l r : ℕ → ℝ) (G : ℕ) (P : Set ℝ)
    (u v κ ωa ωb : ℝ) : Prop where
  tri : ∀ x y z, D x z ≤ D x y + D y z
  self : ∀ x, D x x = 0
  conv : P.OrdConnected
  G_pos : 0 < G
  u0 : 0 ≤ u
  uP : u ∈ P
  vP : v ∈ P
  κ0 : 0 ≤ κ
  a0 : 0 ≤ ωa
  b0 : 0 ≤ ωb
  short : ∀ x ∈ P, ∀ y ∈ P, x ≤ y → y - x ≤ G → D x y ≤ ωb
  rP : ∀ i ∈ F, r i ∈ P
  left : ∀ i ∈ F, l i + G < i
  right : ∀ i ∈ F, (i:ℝ) + G < r i
  low : ∀ i ∈ F, u - G < i
  high : ∀ i ∈ F, (i:ℝ) ≤ v
  grid : ∀ t : ℕ, G ∣ t → u - G < t → (t:ℝ) ≤ v → t ∈ F ∨ t ∈ B
  same : ∀ i ∈ F, D (l i) (r i) ≤ κ
  touch : ∀ i ∈ F, ∀ j ∈ F, l i < l j → l j < r i → r i < r j → D (r i) (r j) ≤ κ
  start : ∀ i ∈ F, l i < u → u < r i → D u (r i) ≤ ωa
  stop : ∀ i ∈ F, v ≤ r i → D (r i) v ≤ ωa

variable {D : ℝ → ℝ → ℝ} {F B : Finset ℕ} {l r : ℕ → ℝ} {G : ℕ} {P : Set ℝ} {u v κ ωa ωb : ℝ}

theorem steps {D : ℝ → ℝ → ℝ} {P : Set ℝ} {g w : ℝ} (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (self : ∀ x, D x x = 0) (conv : P.OrdConnected) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (short : ∀ x ∈ P, ∀ y ∈ P, x ≤ y → y - x ≤ g → D x y ≤ w) :
    ∀ n : ℕ, ∀ x ∈ P, ∀ y ∈ P, x ≤ y → y - x ≤ n * g → D x y ≤ n * w := by
  intro n
  induction n with
  | zero =>
    intro x hx y hy hxy h
    have : x = y := by simp at h; linarith
    subst this; simp [self]
  | succ n ih =>
    intro x hx y hy hxy h
    push_cast at h ⊢
    by_cases h1 : y - x ≤ g
    · have := short x hx y hy hxy h1
      have : 0 ≤ (n:ℝ) * w := by positivity
      linarith
    · have hz : x + g ∈ P := conv.out hx hy ⟨by linarith, by linarith⟩
      have a := short x hx _ hz (by linarith) (by linarith)
      have b := ih _ hz y hy (by linarith) (by linarith)
      linarith [tri x (x+g) y]

/-- A gap which no good interval meets is paid by its bad grid points. -/
theorem Chain.gap (h : Chain D F B l r G P u v κ ωa ωb) {x y : ℝ} (hx : x ∈ P) (hy : y ∈ P)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v)
    (hun : ∀ i ∈ F, ∀ z, x ≤ z → z ≤ y → l i < z → z < r i → False) :
    D x y ≤ (B.filter fun t : ℕ => x - G < t ∧ (t:ℝ) ≤ y).card * ωb := by
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  have hx0 : 0 ≤ x := h.u0.trans hux
  have hy0 : 0 ≤ y := hx0.trans hxy
  set p := ⌊x/G⌋₊
  set q := ⌊y/G⌋₊
  have p1 : (p:ℝ) * G ≤ x := (le_div_iff₀ hG).1 (Nat.floor_le (by positivity))
  have p2 : x < (p+1:ℝ) * G := (div_lt_iff₀ hG).1 (Nat.lt_floor_add_one _)
  have q1 : (q:ℝ) * G ≤ y := (le_div_iff₀ hG).1 (Nat.floor_le (by positivity))
  have q2 : y < (q+1:ℝ) * G := (div_lt_iff₀ hG).1 (Nat.lt_floor_add_one _)
  have hpq : p ≤ q := Nat.floor_le_floor (by gcongr)
  have hcard : q + 1 - p ≤ (B.filter fun t : ℕ => x - G < t ∧ (t:ℝ) ≤ y).card := by
    rw [← Nat.card_Icc]
    refine Finset.card_le_card_of_injOn (fun i => i * G) ?_
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right h.G_pos hab)
    intro i hi
    have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have i1 : (p:ℝ) * G ≤ i * G := by gcongr; exact_mod_cast hi'.1
    have i2 : (i:ℝ) * G ≤ q * G := by gcongr; exact_mod_cast hi'.2
    have t1 : x - G < ((i * G : ℕ):ℝ) := by push_cast; linarith
    have t2 : ((i * G : ℕ):ℝ) ≤ y := by push_cast; linarith
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, t1, t2⟩)
    refine (h.grid _ (Dvd.intro_left _ rfl) (by linarith) (by linarith)).resolve_left fun hF => ?_
    have a := h.left _ hF
    have b := h.right _ hF
    rcases le_total x ((i * G : ℕ):ℝ) with c | c
    · exact hun _ hF _ c t2 (by linarith) (by linarith)
    · exact hun _ hF x le_rfl hxy (by linarith) (by linarith)
  have hs := steps h.tri h.self h.conv hG.le h.b0 h.short (q+1-p) x hx y hy hxy
    (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h.b0)

/-- After a point `x` which no good interval contains: the next interval, and the gap before it. -/
theorem Chain.next (h : Chain D F B l r G P u v κ ωa ωb) {x : ℝ} (hx : x ∈ P) (hux : u ≤ x)
    (hun : ∀ i ∈ F, l i < x → x < r i → False) (hex : ∃ i ∈ F, x < r i) :
    ∃ j ∈ F, x < r j ∧ x ≤ l j ∧ (∀ i ∈ F, l i < r j → r j < r i → l j < l i) ∧
      D x (r j) ≤ (B.filter fun t : ℕ => x - G < t ∧ (t:ℝ) ≤ r j - G).card * ωb + κ := by
  obtain ⟨i, hi, hxi⟩ := hex
  obtain ⟨a, ha, hmin⟩ := (F.filter fun i => x < r i).exists_min_image l
    ⟨i, Finset.mem_filter.2 ⟨hi, hxi⟩⟩
  obtain ⟨j, hj, hmax⟩ := ((F.filter fun i => x < r i).filter fun i => l i = l a).exists_max_image r
    ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  obtain ⟨hj1, hla⟩ := Finset.mem_filter.1 hj
  obtain ⟨hjF, hxj⟩ := Finset.mem_filter.1 hj1
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  have hxl : x ≤ l j := not_lt.1 fun hlt => hun j hjF hlt hxj
  have lj := h.left j hjF
  have rj := h.right j hjF
  have hv := h.high j hjF
  refine ⟨j, hjF, hxj, hxl, ?_, ?_⟩
  · intro i hi h1 h2
    have hiS : i ∈ F.filter fun i => x < r i := Finset.mem_filter.2 ⟨hi, hxj.trans h2⟩
    refine lt_of_le_of_ne (hla.trans_le (hmin i hiS)) fun he => ?_
    exact absurd (hmax i (Finset.mem_filter.2 ⟨hiS, he.symm.trans hla⟩)) (not_le.2 h2)
  · have hg := h.gap hx (h.conv.out hx h.vP ⟨hxl, by linarith⟩) hux hxl (by linarith) (by
      intro i hi z z1 z2 z3 z4
      have := hmin i (Finset.mem_filter.2 ⟨hi, z1.trans_lt z4⟩)
      linarith)
    have hc : (B.filter fun t : ℕ => x - G < t ∧ (t:ℝ) ≤ l j).card ≤
        (B.filter fun t : ℕ => x - G < t ∧ (t:ℝ) ≤ r j - G).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩
    have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hc) h.b0
    linarith [h.tri x (l j) (r j), h.same j hjF]

theorem Chain.walk (h : Chain D F B l r G P u v κ ωa ωb) : ∀ n : ℕ, ∀ i ∈ F, u ≤ r i →
    (∀ j ∈ F, l j < r i → r i < r j → l i < l j) → (F.filter fun j => r i < r j).card ≤ n →
    D (r i) v ≤ n * κ + (B.filter fun t : ℕ => r i - G < t).card * ωb + ωa := by
  intro n
  induction n with
  | zero =>
    intro i hi hu _ hc
    have he : ∀ j ∈ F, ¬ r i < r j := fun j hj hlt => by
      have hm : j ∈ F.filter fun j => r i < r j := Finset.mem_filter.2 ⟨hj, hlt⟩
      have := Finset.card_pos.2 ⟨j, hm⟩
      omega
    have h0 : 0 ≤ ((B.filter fun t : ℕ => r i - G < t).card:ℝ) * ωb :=
      mul_nonneg (Nat.cast_nonneg _) h.b0
    rcases le_total v (r i) with hv | hv
    · have := h.stop i hi hv
      simp only [Nat.cast_zero, zero_mul]; linarith
    · have hg := h.gap (h.rP i hi) h.vP hu hv le_rfl
        (fun j hj z z1 _ _ z4 => he j hj (z1.trans_lt z4))
      have hc : (B.filter fun t : ℕ => r i - G < t ∧ (t:ℝ) ≤ v).card ≤
          (B.filter fun t : ℕ => r i - G < t).card :=
        Finset.card_le_card fun t ht => by
          simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
      have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hc) h.b0
      simp only [Nat.cast_zero, zero_mul]; linarith [h.a0]
  | succ n ih =>
    intro i hi hu hinv hc
    have less : ∀ j ∈ F, r i < r j → (F.filter fun m => r j < r m).card ≤ n := by
      intro j hj hij
      have : (F.filter fun m => r j < r m) ⊂ F.filter fun m => r i < r m := by
        refine (Finset.ssubset_iff_of_subset fun m hm => ?_).2
          ⟨j, Finset.mem_filter.2 ⟨hj, hij⟩, by simp⟩
        simp only [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hij.trans hm.2⟩
      have := Finset.card_lt_card this
      omega
    by_cases hcov : ∃ j ∈ F, l j < r i ∧ r i < r j
    · obtain ⟨a, ha, ha'⟩ := hcov
      obtain ⟨j, hj, hmax⟩ := (F.filter fun j => l j < r i ∧ r i < r j).exists_max_image r
        ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩
      obtain ⟨hjF, hj1, hj2⟩ := Finset.mem_filter.1 hj
      have w := ih j hjF (hu.trans hj2.le) (fun m hm m1 m2 => by
        by_contra hle
        exact absurd (hmax m (Finset.mem_filter.2 ⟨hm, (not_lt.1 hle).trans_lt hj1, hj2.trans m2⟩))
          (not_le.2 m2)) (less j hjF hj2)
      have hc : (B.filter fun t : ℕ => r j - G < t).card ≤ (B.filter fun t : ℕ => r i - G < t).card :=
        Finset.card_le_card fun t ht => by
          simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, by linarith [ht.2]⟩
      have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hc) h.b0
      have := h.touch i hi j hjF (hinv j hjF hj1 hj2) hj1 hj2
      push_cast; linarith [h.tri (r i) (r j) v]
    · by_cases hex : ∃ j ∈ F, r i < r j
      · obtain ⟨j, hjF, hij, -, jinv, hd⟩ := h.next (h.rP i hi) hu
          (fun m hm m1 m2 => hcov ⟨m, hm, m1, m2⟩) hex
        have w := ih j hjF (hu.trans hij.le) jinv (less j hjF hij)
        have hc : (B.filter fun t : ℕ => r i - G < t ∧ (t:ℝ) ≤ r j - G).card +
            (B.filter fun t : ℕ => r j - G < t).card ≤ (B.filter fun t : ℕ => r i - G < t).card := by
          rw [← Finset.card_union_of_disjoint]
          · refine Finset.card_le_card fun t ht => ?_
            simp only [Finset.mem_union, Finset.mem_filter] at ht ⊢
            rcases ht with ht | ht
            · exact ⟨ht.1, ht.2.1⟩
            · exact ⟨ht.1, by linarith [ht.2]⟩
          · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
            simp only [Finset.mem_filter] at h1 h2
            linarith [h1.2.2, h2.2]
        have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hc) h.b0
        push_cast at hc' ⊢
        linarith [h.tri (r i) (r j) v]
      · have w := ih i hi hu hinv (by
          rw [Finset.filter_eq_empty_iff.2 fun j hj hlt => hex ⟨j, hj, hlt⟩]; simp)
        push_cast; linarith [h.κ0]

/-- **The greedy walk.** -/
theorem Chain.bound (h : Chain D F B l r G P u v κ ωa ωb) (huv : u ≤ v) :
    D u v ≤ F.card * κ + κ + 2 * (B.card * ωb) + 2 * ωa := by
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  have sub : ∀ p : ℕ → Prop, ((B.filter p).card:ℝ) * ωb ≤ B.card * ωb := fun p =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) h.b0
  have hB : 0 ≤ (B.card:ℝ) * ωb := mul_nonneg (Nat.cast_nonneg _) h.b0
  have hF : 0 ≤ (F.card:ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) h.κ0
  have := h.a0; have := h.κ0
  by_cases hcov : ∃ j ∈ F, l j < u ∧ u < r j
  · obtain ⟨a, ha, ha'⟩ := hcov
    obtain ⟨j, hj, hmax⟩ := (F.filter fun j => l j < u ∧ u < r j).exists_max_image r
      ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩
    obtain ⟨hjF, hj1, hj2⟩ := Finset.mem_filter.1 hj
    have w := h.walk F.card j hjF hj2.le (fun m hm m1 m2 => by
      by_contra hle
      exact absurd (hmax m (Finset.mem_filter.2 ⟨hm, (not_lt.1 hle).trans_lt hj1, hj2.trans m2⟩))
        (not_le.2 m2)) (Finset.card_filter_le _ _)
    linarith [h.tri u (r j) v, h.start j hjF hj1 hj2, sub fun t : ℕ => r j - G < t]
  · by_cases hex : ∃ j ∈ F, u < r j
    · obtain ⟨j, hjF, hij, -, jinv, hd⟩ := h.next h.uP le_rfl
        (fun m hm m1 m2 => hcov ⟨m, hm, m1, m2⟩) hex
      have w := h.walk F.card j hjF hij.le jinv (Finset.card_filter_le _ _)
      have hd' : D u (r j) ≤ B.card * ωb + κ := hd.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) h.b0) _)
      linarith [h.tri u (r j) v, sub fun t : ℕ => r j - G < t]
    · have hg := h.gap h.uP h.vP le_rfl huv le_rfl
        (fun j hj z z1 _ _ z4 => hex ⟨j, hj, z1.trans_lt z4⟩)
      have hg' : D u v ≤ B.card * ωb := hg.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) h.b0)
      linarith

end CriticalFK.P1739
