import CriticalFK.P467Num

/-! P467, part 4: the canonical list of a good chain. If the sizes are positive with a finite sum and no two entries have the same size, then the canonical
list is the same ordered chain (`same_cl`) and it is numbered (`nb_cl`); a numbered list is its own canonical list (`cl_of_nb`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467

variable {X : Type} {ℓ : X → ℝ≥0∞} {r : RawChain X}

/-- Numbered by decreasing size without gaps; the label is the size of the entries before. -/
def Nb (ℓ : X → ℝ≥0∞) (r : RawChain X) : Prop := ∀ k p, r k = some p →
  p.1 = (before ℓ r p.1).toReal ∧ ∀ j < k, ∃ q, r j = some q ∧ ℓ p.2 < ℓ q.2

theorem big_nb (h : Nb ℓ r) {k : ℕ} {p : ℝ × X} (hk : r k = some p) : big ℓ r (ℓ p.2) = k := by
  unfold big
  have e : ∀ j, ((r j).elim 0 fun q => if ℓ p.2 < ℓ q.2 then (1 : ℝ≥0∞) else 0) = if j < k then 1 else 0 := fun j => by
    rcases lt_trichotomy j k with hj | hj | hj
    · obtain ⟨q, hq, hl⟩ := (h k p hk).2 j hj
      simp [hq, hl, hj]
    · subst hj; simp [hk]
    · cases hq : r j with
      | none => simp [hj.not_gt]
      | some q =>
        obtain ⟨p', hp', hl⟩ := (h j q hq).2 k hj
        rw [hk] at hp'; cases hp'
        simp [hl.not_gt, hj.not_gt]
  simp only [e]
  rw [tsum_eq_sum (s := Finset.range k) fun j hj => by simp [Finset.mem_range.not.1 hj]]
  rw [Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)]
  simp

theorem at_nb (h : Nb ℓ r) {k n : ℕ} (ha : At ℓ r k n) : n = k := by
  obtain ⟨p, hp, h1⟩ := ha.ex
  rw [big_nb h hp] at h1
  exact_mod_cast h1

/-- **A numbered list is its own canonical list.** -/
theorem cl_of_nb (h : Nb ℓ r) : cl ℓ r = r := by
  funext k
  cases hk : r k with
  | none =>
    refine cl_none fun ⟨n, hn, _⟩ => ?_
    obtain ⟨p, hp, -⟩ := hn.ex
    rw [at_nb h hn, hk] at hp
    exact absurd hp (by simp)
  | some p =>
    rw [cl_eq hk ((at_some hk).2 (big_nb h hk)) fun m hm => at_nb h hm, ← (h k p hk).1]

/-! ## Good chains -/

/-- Positive sizes with a finite sum, all different. -/
structure Tame (ℓ : X → ℝ≥0∞) (r : RawChain X) : Prop where
  pos : ∀ n p, r n = some p → 0 < ℓ p.2
  fin : ∑' n, (r n).elim 0 (fun p => ℓ p.2) < ⊤
  inj : ∀ m n p q, r m = some p → r n = some q → ℓ p.2 = ℓ q.2 → m = n

theorem Tame.lt_top (h : Tame ℓ r) {n : ℕ} {p : ℝ × X} (hp : r n = some p) : ℓ p.2 < ⊤ :=
  (le_trans (by simp [hp]) (ENNReal.le_tsum (f := fun n => (r n).elim 0 fun p => ℓ p.2) n)).trans_lt h.fin

/-- The entries which are larger than `a`. -/
def Lg (ℓ : X → ℝ≥0∞) (r : RawChain X) (a : ℝ≥0∞) : Set ℕ := {n | ∃ p, r n = some p ∧ a < ℓ p.2}

theorem big_card (a : ℝ≥0∞) : big ℓ r a = ((Lg ℓ r a).encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype (Lg ℓ r a) fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => rw [indicator_of_notMem]; · rfl
            rintro ⟨p, hp, -⟩; rw [h] at hp; exact absurd hp (by simp)
  | some p =>
    by_cases hp : a < ℓ p.2
    · rw [indicator_of_mem (show n ∈ Lg ℓ r a from ⟨p, h, hp⟩)]; simp [hp]
    · rw [indicator_of_notMem]; · simp [hp]
      rintro ⟨q, hq, hl⟩; rw [h] at hq; cases hq; exact hp hl

theorem Tame.finite (h : Tame ℓ r) {a : ℝ≥0∞} (ha : 0 < a) : (Lg ℓ r a).Finite := by
  by_contra hn
  have h1 : (⊤ : ℝ≥0∞) ≤ ∑' n, (r n).elim 0 fun p => ℓ p.2 := by
    have h2 : ∑' _ : Lg ℓ r a, a ≤ ∑' n, (r n).elim 0 fun p => ℓ p.2 := by
      rw [tsum_subtype (Lg ℓ r a) fun _ => a]
      refine ENNReal.tsum_le_tsum fun n => ?_
      by_cases hn : n ∈ Lg ℓ r a
      · rw [indicator_of_mem hn]
        obtain ⟨p, hp, hl⟩ := hn
        simp [hp, hl.le]
      · rw [indicator_of_notMem hn]; exact zero_le
    have : Infinite (Lg ℓ r a) := infinite_coe_iff.2 hn
    rwa [ENNReal.tsum_const_eq_top_of_ne_zero ha.ne'] at h2
  exact absurd h.fin (not_lt.2 h1)

/-- The rank of an entry. -/
def rk (ℓ : X → ℝ≥0∞) (r : RawChain X) (a : ℝ≥0∞) : ℕ := (Lg ℓ r a).ncard

theorem Tame.big_eq (h : Tame ℓ r) {a : ℝ≥0∞} (ha : 0 < a) : big ℓ r a = (rk ℓ r a : ℝ≥0∞) := by
  rw [big_card, rk, ← (h.finite ha).cast_ncard_eq]; simp

theorem Tame.at_rk (h : Tame ℓ r) {n : ℕ} {p : ℝ × X} (hp : r n = some p) : At ℓ r (rk ℓ r (ℓ p.2)) n := (at_some hp).2 (h.big_eq (h.pos n p hp))

theorem Tame.rk_lt (h : Tame ℓ r) {n : ℕ} {q : ℝ × X} (hq : r n = some q) {a : ℝ≥0∞} (ha : 0 < a) (hl : a < ℓ q.2) : rk ℓ r (ℓ q.2) < rk ℓ r a := by
  refine Set.ncard_lt_ncard ⟨?_, fun hs => ?_⟩ (h.finite ha)
  · rintro m ⟨p, hp, h1⟩; exact ⟨p, hp, hl.trans h1⟩
  · obtain ⟨p, hp, h1⟩ := hs (show n ∈ Lg ℓ r a from ⟨q, hq, hl⟩)
    rw [hq] at hp; cases hp; exact lt_irrefl _ h1

theorem Tame.uniq (h : Tame ℓ r) {k m n : ℕ} (hm : At ℓ r k m) (hn : At ℓ r k n) : m = n := by
  obtain ⟨p, hp, h1⟩ := hm.ex
  obtain ⟨q, hq, h2⟩ := hn.ex
  rw [h.big_eq (h.pos m p hp)] at h1
  rw [h.big_eq (h.pos n q hq)] at h2
  have e : rk ℓ r (ℓ p.2) = rk ℓ r (ℓ q.2) := by exact_mod_cast h1.trans h2.symm
  refine h.inj m n p q hp hq ?_
  rcases lt_trichotomy (ℓ p.2) (ℓ q.2) with hl | hl | hl
  · exact absurd e (h.rk_lt hq (h.pos m p hp) hl).ne'
  · exact hl
  · exact absurd e (h.rk_lt hp (h.pos n q hq) hl).ne

theorem Tame.cl_at (h : Tame ℓ r) {k n : ℕ} {p : ℝ × X} (hp : r n = some p) (ha : At ℓ r k n) : cl ℓ r k = some ((before ℓ r p.1).toReal, p.2) :=
  cl_eq hp ha fun _ hm => h.uniq hm ha

theorem Tame.cl_rk (h : Tame ℓ r) {n : ℕ} {p : ℝ × X} (hp : r n = some p) : cl ℓ r (rk ℓ r (ℓ p.2)) = some ((before ℓ r p.1).toReal, p.2) := h.cl_at hp (h.at_rk hp)

/-- There are no gaps. -/
theorem Tame.gap (h : Tame ℓ r) {k n : ℕ} {p : ℝ × X} (hp : r n = some p) (ha : At ℓ r k n) {j : ℕ} (hj : j < k) : ∃ m q, r m = some q ∧ At ℓ r j m ∧ ℓ p.2 < ℓ q.2 := by
  have hk : rk ℓ r (ℓ p.2) = k := by
    have := (at_some hp).1 ha
    rw [h.big_eq (h.pos n p hp)] at this; exact_mod_cast this
  let A := Lg ℓ r (ℓ p.2)
  have hA : A.Finite := h.finite (h.pos n p hp)
  let f : ℕ → ℕ := fun m => (r m).elim 0 fun q => rk ℓ r (ℓ q.2)
  have hf : ∀ {m q}, r m = some q → f m = rk ℓ r (ℓ q.2) := fun hq => by simp only [f, hq]; rfl
  have h1 : MapsTo f A (Iio k) := by
    rintro m ⟨q, hq, hl⟩
    rw [hf hq, ← hk]; exact h.rk_lt hq (h.pos n p hp) hl
  have h2 : InjOn f A := by
    rintro m ⟨q, hq, hl⟩ m' ⟨q', hq', hl'⟩ e
    rw [hf hq, hf hq'] at e
    exact h.uniq (h.at_rk hq) (e ▸ h.at_rk hq')
  have h3 : f '' A = Iio k := by
    refine Set.eq_of_subset_of_ncard_le h1.image_subset ?_ (finite_Iio k)
    rw [h2.ncard_image, show A.ncard = k from hk]
    simp [Set.ncard_eq_toFinset_card']
  obtain ⟨m, ⟨q, hq, hl⟩, e⟩ := h3.symm ▸ (show j ∈ Iio k from hj)
  rw [hf hq] at e
  exact ⟨m, q, hq, e ▸ h.at_rk hq, hl⟩

/-- Labels are kept in order. -/
theorem Tame.before_lt (h : Tame ℓ r) {m n : ℕ} {p q : ℝ × X} (hp : r m = some p) (hl : p.1 < q.1) :
    (before ℓ r p.1).toReal < (before ℓ r q.1).toReal := by
  have fin : ∀ t, before ℓ r t ≠ ⊤ := fun t => (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => by
    cases r n with
    | none => exact le_rfl
    | some p => show (if p.1 < t then ℓ p.2 else 0) ≤ ℓ p.2; split_ifs <;> simp) h.fin).ne
  refine (ENNReal.toReal_lt_toReal (fin _) (fin _)).2 ?_
  have h1 : before ℓ r p.1 + ℓ p.2 ≤ before ℓ r q.1 := by
    unfold before
    have : ℓ p.2 = ∑' j, if j = m then ℓ p.2 else 0 := (tsum_ite_eq m fun _ => ℓ p.2).symm
    rw [this, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j = m
    · subst hj; simp [hp, hl]
    · cases hr : r j with
      | none => simp [hj]
      | some s =>
        simp only [Option.elim_some, hj, ite_false, add_zero]
        split_ifs with h2 h3
        · exact le_rfl
        · exact absurd (h2.trans hl) h3
        · exact zero_le
        · exact le_rfl
  exact (ENNReal.lt_add_right (fin _) (h.pos m p hp).ne').trans_le h1

theorem Tame.before_iff (h : Tame ℓ r) {m n : ℕ} {p q : ℝ × X} (hp : r m = some p)
    (hq : r n = some q) : p.1 < q.1 ↔ (before ℓ r p.1).toReal < (before ℓ r q.1).toReal := by
  refine ⟨fun h1 => h.before_lt (n := n) hp h1, fun h1 => ?_⟩
  rcases lt_trichotomy p.1 q.1 with h2 | h2 | h2
  · exact h2
  · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd h1 (h.before_lt (n := m) hq h2).not_gt

/-- **The canonical list is the same ordered chain.** -/
theorem Tame.same_cl (h : Tame ℓ r) : SameChain r (cl ℓ r) := by
  have g : ∀ {t : RawChain X} {n : ℕ} (hn : (t n).isSome), t n = some ((t n).get hn) := fun hn => (Option.some_get hn).symm
  let f : {n // (r n).isSome} → {n // (cl ℓ r n).isSome} := fun n => ⟨rk ℓ r (ℓ ((r n).get n.2).2), by rw [h.cl_rk (g n.2)]; rfl⟩
  have hf : ∀ n : {n // (r n).isSome}, (cl ℓ r (f n)).get (f n).2 = ((before ℓ r ((r n).get n.2).1).toReal, ((r n).get n.2).2) := fun n =>
    Option.get_of_eq_some _ (h.cl_rk (g n.2))
  have hb : Function.Bijective f := by
    constructor
    · intro m n e
      have e' : rk ℓ r (ℓ ((r m).get m.2).2) = rk ℓ r (ℓ ((r n).get n.2).2) := congrArg Subtype.val e
      exact Subtype.ext (h.uniq (h.at_rk (g m.2)) (e' ▸ h.at_rk (g n.2)))
    · rintro ⟨k, hk⟩
      obtain ⟨n, p, hp, ha, -, -⟩ := cl_some (g hk)
      refine ⟨⟨n, by rw [hp]; rfl⟩, Subtype.ext ?_⟩
      have h1 := (at_some hp).1 ha
      rw [h.big_eq (h.pos n p hp)] at h1
      have h2 : rk ℓ r (ℓ p.2) = k := by exact_mod_cast h1
      show rk ℓ r (ℓ ((r n).get _).2) = k
      rw [Option.get_of_eq_some _ hp, h2]
  refine ⟨Equiv.ofBijective f hb, fun n => ?_, fun m n => ?_⟩
  · show _ = ((cl ℓ r (f n)).get (f n).2).2
    rw [hf]
  · show _ ↔ ((cl ℓ r (f m)).get (f m).2).1 < ((cl ℓ r (f n)).get (f n).2).1
    rw [hf, hf]
    exact h.before_iff (g m.2) (g n.2)

theorem before_same {s : RawChain X} (h : SameChain r s) : ∃ e : {n // (r n).isSome} ≃ {n // (s n).isSome},
    (∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2) ∧
    ∀ n : {n // (r n).isSome}, before ℓ r ((r n).get n.2).1 = before ℓ s ((s (e n)).get (e n).2).1 := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨e, h1, fun n => ?_⟩
  unfold before
  rw [tsum_get, tsum_get, ← e.tsum_eq]
  exact tsum_congr fun m => by simp only [h1 m, h2 m n]

/-- **The canonical list is numbered.** -/
theorem Tame.nb_cl (h : Tame ℓ r) : Nb ℓ (cl ℓ r) := by
  have hs := cl_same (ℓ := ℓ) h.same_cl
  intro k p hk
  constructor
  · have h1 : cl ℓ (cl ℓ r) k = some p := by rw [← hs]; exact hk
    obtain ⟨n, q, hq, ha, -, e⟩ := cl_some h1
    obtain ⟨n', q', hq', ha', -, e'⟩ := cl_some hq
    -- the entry `n` of the canonical list has rank `n`
    have h2 : n = k := by
      have b : big ℓ (cl ℓ r) (ℓ q.2) = big ℓ r (ℓ q'.2) := by
        have : ∀ a, big ℓ r a = big ℓ (cl ℓ r) a := fun a => by
          obtain ⟨e, h1, -⟩ := h.same_cl
          unfold big
          rw [tsum_get, tsum_get, ← e.tsum_eq]
          exact tsum_congr fun n => by rw [h1 n]
        rw [← this, e']
      have a1 := (at_some hq).1 ha
      rw [b, (at_some hq').1 ha'] at a1
      exact_mod_cast a1
    subst h2
    rw [hk] at hq; cases hq
    exact congrArg Prod.fst e
  · intro j hj
    obtain ⟨n, q, hq, ha, -, rfl⟩ := cl_some hk
    obtain ⟨m, s, hs', ha', hlt⟩ := h.gap hq ha hj
    exact ⟨_, h.cl_at hs' ha', hlt⟩

end CriticalFK.P467
