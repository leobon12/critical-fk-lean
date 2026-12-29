import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Slots of a finite multiset of points which are ordered by an injective real
function: the slot `i` is read off from the counts below rational levels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P140
variable {X : Type*} (S : Finset X) (m : X → ℕ) (f : X → ℝ)

/-- The number of points, with multiplicity, up to the level `s`. -/
def upTo (s : ℝ) : ℕ := ∑ a ∈ S with f a ≤ s, m a
/-- The number of points, with multiplicity, strictly before `a`. -/
def before (a : X) : ℕ := ∑ b ∈ S with f b < f a, m b
/-- The copy `j` of the point `a` is in the slot `i`. -/
def InSlot (i : ℕ) (p : X × ℕ) : Prop := p.1 ∈ S ∧ p.2 < m p.1 ∧ i = before S m f p.1 + p.2

variable {S m f}

theorem before_add_le {a : X} (ha : a ∈ S) {s : ℝ} (h : f a ≤ s) :
    before S m f a + m a ≤ upTo S m f s := by
  have hn : a ∉ S.filter (fun b => f b < f a) := by simp
  rw [before, add_comm, ← Finset.sum_insert hn]
  refine Finset.sum_le_sum_of_subset fun b hb => ?_
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact Finset.mem_filter.2 ⟨ha, h⟩
  · have := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨this.1, this.2.le.trans h⟩

theorem upTo_le_before {a : X} {s : ℝ} (h : s < f a) : upTo S m f s ≤ before S m f a := by
  refine Finset.sum_le_sum_of_subset fun b hb => ?_
  have := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨this.1, this.2.trans_lt h⟩

theorem InSlot.lt_iff {i : ℕ} {p : X × ℕ} (h : InSlot S m f i p) (s : ℝ) :
    i < upTo S m f s ↔ f p.1 ≤ s := by
  obtain ⟨hS, hj, hi⟩ := h
  constructor
  · intro hlt
    by_contra hc
    have := upTo_le_before (S := S) (m := m) (not_le.1 hc)
    omega
  · intro hle
    have := before_add_le (m := m) hS hle
    omega

theorem InSlot.unique (hf : Function.Injective f) {i : ℕ} {p q : X × ℕ}
    (hp : InSlot S m f i p) (hq : InSlot S m f i q) : p = q := by
  have h1 := (hq.lt_iff _).1 ((hp.lt_iff (f p.1)).2 le_rfl)
  have h2 := (hp.lt_iff _).1 ((hq.lt_iff (f q.1)).2 le_rfl)
  have h : p.1 = q.1 := hf (le_antisymm h2 h1)
  refine Prod.ext h ?_
  have e1 := hp.2.2
  have e2 := hq.2.2
  rw [h] at e1
  omega

/-- The level just before `a` is seen at a rational number. -/
theorem before_eq_upTo (a : X) : ∃ q : ℚ, (q : ℝ) < f a ∧ upTo S m f q = before S m f a := by
  have key : ∃ t < f a, ∀ b ∈ S, f b < f a → f b ≤ t := by
    rcases (S.filter (fun b => f b < f a)).eq_empty_or_nonempty with h | h
    · refine ⟨f a - 1, by linarith, fun b hb hlt => ?_⟩
      have : b ∈ S.filter (fun b => f b < f a) := Finset.mem_filter.2 ⟨hb, hlt⟩
      rw [h] at this
      simp at this
    · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ f h
      exact ⟨f c, (Finset.mem_filter.1 hc).2, fun b hb hlt =>
        hmax b (Finset.mem_filter.2 ⟨hb, hlt⟩)⟩
  obtain ⟨t, ht, hb⟩ := key
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ht
  refine ⟨q, h2, ?_⟩
  unfold upTo before
  congr 1
  ext b
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.trans_lt h2⟩, fun h => ⟨h.1, (hb b h.1 h.2).trans h1.le⟩⟩

theorem InSlot.before_le_iff {i : ℕ} {p : X × ℕ} (h : InSlot S m f i p) (n : ℕ) :
    before S m f p.1 ≤ n ↔ ∀ q : ℚ, i < upTo S m f q ∨ upTo S m f q ≤ n := by
  constructor
  · intro hn q
    rcases le_or_gt (f p.1) q with hq | hq
    · exact Or.inl ((h.lt_iff _).2 hq)
    · exact Or.inr ((upTo_le_before hq).trans hn)
  · intro hq
    obtain ⟨q, hlt, he⟩ := before_eq_upTo (S := S) (m := m) (f := f) p.1
    rcases hq q with h1 | h1
    · exact absurd ((h.lt_iff _).1 h1) (not_le.2 hlt)
    · exact he ▸ h1

/-- Every slot below the count is filled. -/
theorem exists_inSlot (hf : Function.Injective f) {i : ℕ} {s : ℝ} (h : i < upTo S m f s) : ∃ p, InSlot S m f i p := by
  have hne : (S.filter (fun a => i < upTo S m f (f a))).Nonempty := by
    have h1 : (S.filter (fun a => f a ≤ s)).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [upTo, hc] at h
      simp at h
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ f h1
    refine ⟨c, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, h.trans_le ?_⟩⟩
    refine Finset.sum_le_sum_of_subset fun b hb => ?_
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, hmax b hb⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ f hne
  obtain ⟨haS, hai⟩ := Finset.mem_filter.1 ha
  have hb : before S m f a ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : (S.filter (fun b => f b < f a)).Nonempty := by
      by_contra hc'
      rw [Finset.not_nonempty_iff_eq_empty] at hc'
      rw [before, hc'] at hc
      simp at hc
    obtain ⟨c, hcm, hmax⟩ := Finset.exists_max_image _ f h1
    obtain ⟨hcS, hca⟩ := Finset.mem_filter.1 hcm
    have h2 : before S m f a ≤ upTo S m f (f c) :=
      Finset.sum_le_sum_of_subset fun b hb =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, hmax b hb⟩
    exact absurd hca (not_lt.2 (hmin c (Finset.mem_filter.2 ⟨hcS, hc.trans_le h2⟩)))
  have hu : upTo S m f (f a) ≤ before S m f a + ∑ b ∈ S with f b = f a, m b := by
    rw [upTo, before, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset fun b hb => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      rcases h2.lt_or_eq with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h3⟩)
    · rw [Finset.disjoint_filter]
      exact fun b _ h1 h2 => h1.ne h2
  have he : S.filter (fun b => f b = f a) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hf h.2, fun h => by rw [h]; exact ⟨haS, rfl⟩⟩
  rw [he, Finset.sum_singleton] at hu
  exact ⟨(a, i - before S m f a), haS, by
    show i - before S m f a < m a; omega, by
    show i = before S m f a + (i - before S m f a); omega⟩

end CriticalFK.P140
