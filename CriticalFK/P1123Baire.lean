import CriticalFK.P1082Plan

/-! Baire construction in one abstract tree: generic points of the root lie
on an infinite addressed branch whose heights are unbounded above. Baire is
applied in the whole sphere, after adding the exterior of the root to every
open set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1123
open S10 P801 P1082

/-- The union of the active cells of one generation. -/
def level (D : JordanHierarchy) (n : ℕ) : Set ST3.Sphere :=
  {z | ∃ a : Address, D.tree.active a ∧ a.length = n ∧ z ∈ D.tree.domain a}

/-- The union of the active cells of height above `M`. -/
def highSet (D : JordanHierarchy) (M : ℝ) : Set ST3.Sphere :=
  {z | ∃ a : Address, D.tree.active a ∧ M < D.height a ∧ z ∈ D.tree.domain a}

theorem isOpen_level (D : JordanHierarchy) (n : ℕ) : IsOpen (level D n) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨a, ha, hn, hz⟩
  exact mem_of_superset ((D.tree.isOpen a).mem_nhds hz) fun x hx => ⟨a, ha, hn, hx⟩

theorem isOpen_highSet (D : JordanHierarchy) (M : ℝ) : IsOpen (highSet D M) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨a, ha, hn, hz⟩
  exact mem_of_superset ((D.tree.isOpen a).mem_nhds hz) fun x hx => ⟨a, ha, hn, hx⟩

theorem root_subset_closure_level (D : JordanHierarchy) (n : ℕ) :
    D.tree.domain [] ⊆ closure (level D n) := by
  induction n with
  | zero => exact fun z hz => subset_closure ⟨[], D.root_active, rfl, hz⟩
  | succ n ih =>
    refine ih.trans (closure_minimal ?_ isClosed_closure)
    rintro z ⟨a, ha, hn, hz⟩
    refine closure_mono ?_ (D.dense_children a ha hz)
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i :: a, hi, by simp [hn], hx⟩

/-- Baire relative to an open set, stated in the ambient space. -/
theorem baire_open {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {R : Set X} (hR : IsOpen R) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hd : ∀ n, R ⊆ closure (U n)) : R ⊆ closure (R ∩ ⋂ n, U n) := by
  have hD : Dense (⋂ n, (U n ∪ (closure R)ᶜ)) := by
    refine dense_iInter_of_isOpen (fun n => (hU n).union isClosed_closure.isOpen_compl) ?_
    intro n x
    by_cases hx : x ∈ closure R
    · exact closure_mono subset_union_left (closure_minimal (hd n) isClosed_closure hx)
    · exact subset_closure (Or.inr hx)
  refine (hD.open_subset_closure_inter hR).trans (closure_mono ?_)
  rintro x ⟨hxR, hx⟩
  refine ⟨hxR, mem_iInter.2 fun n => ?_⟩
  exact (mem_iInter.1 hx n).resolve_right fun h => h (subset_closure hxR)

/-- A point covered at every depth has a unique, hence coherent, branch. -/
theorem exists_branch (D : JordanHierarchy) {z : ST3.Sphere}
    (hz : ∀ n, z ∈ level D n) :
    ∃ a : ℕ → Address, a 0 = [] ∧ (∀ n, D.tree.active (a n)) ∧
      (∀ n, ∃ i, a (n + 1) = i :: a n) ∧ (∀ n, z ∈ D.tree.domain (a n)) ∧
      ∀ n, (a n).length = n := by
  choose a ha hl hm using hz
  refine ⟨a, List.length_eq_zero_iff.1 (hl 0), ha, fun n => ?_, hm, hl⟩
  obtain ⟨i, b, hb⟩ := List.exists_cons_of_length_eq_add_one (hl (n + 1))
  have hac : D.tree.active (i :: b) := hb ▸ ha (n + 1)
  have hzb : z ∈ D.tree.domain b :=
    D.tree.child_closure i b hac (subset_closure (hb ▸ hm (n + 1)))
  have hlb : b.length = n := by simpa [hb] using hl (n + 1)
  exact ⟨i, by rw [hb, overlap_eq_of_length D.tree (D.tree.parent_active i b hac)
    (ha n) hzb (hm n) (hlb.trans (hl n).symm)]⟩

/-- Below every active cell there are nonroot cells of arbitrary height. -/
theorem exists_high (D : JordanHierarchy)
    (hp : ∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap)
    {a : Address} (ha : D.tree.active a) (M : ℝ) :
    ∃ b, b ≠ [] ∧ D.tree.active b ∧ D.tree.domain b ⊆ D.tree.domain a ∧
      M < D.height b := by
  have hk : ∀ k : ℕ, ∃ b, b ≠ [] ∧ D.tree.active b ∧
      D.tree.domain b ⊆ D.tree.domain a ∧
      D.height b = D.height a + ((k : ℝ) + 1) * (2 * heightGap) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨i, hi, he⟩ := hp a ha
      exact ⟨i :: a, List.cons_ne_nil _ _, hi,
        subset_closure.trans (D.tree.child_closure i a hi), by simpa using he⟩
    | succ k ih =>
      obtain ⟨b, _, hb, hs, he⟩ := ih
      obtain ⟨i, hi, hh⟩ := hp b hb
      refine ⟨i :: b, List.cons_ne_nil _ _, hi,
        (subset_closure.trans (D.tree.child_closure i b hi)).trans hs, ?_⟩
      rw [hh, he]
      push_cast
      ring
  have hg : 0 < 2 * heightGap := mul_pos two_pos heightGap_pos
  obtain ⟨k, hk'⟩ := exists_nat_gt ((M - D.height a) / (2 * heightGap))
  obtain ⟨b, hb0, hb, hs, he⟩ := hk k
  refine ⟨b, hb0, hb, hs, ?_⟩
  rw [div_lt_iff₀ hg] at hk'
  rw [he]
  nlinarith

theorem root_subset_closure_highSet (D : JordanHierarchy)
    (hp : ∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap) (M : ℝ) :
    D.tree.domain [] ⊆ closure (highSet D M) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hb := baire_open (D.tree.isOpen []) (level D) (isOpen_level D)
    (root_subset_closure_level D) hx
  obtain ⟨z, ⟨_, hz⟩, hxz⟩ := Metric.mem_closure_iff.1 hb (ε / 2) (half_pos hε)
  obtain ⟨a, _, ha, hc, hm, _⟩ := exists_branch D (mem_iInter.1 hz)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (D.shrink a ha hc)).2 (ε / 2) (half_pos hε)).exists
  obtain ⟨b, hb0, hb, hs, hM⟩ := exists_high D hp (ha n) M
  obtain ⟨y, hy⟩ : (D.tree.domain b).Nonempty := by
    obtain ⟨f, ⟨⟨_, hV, _⟩, _⟩, _⟩ := D.jordan b hb0 hb
    exact hV.2.nonempty
  refine ⟨y, ⟨b, hb, hM, hy⟩, ?_⟩
  have hzy : dist z y ≤ Metric.diam (D.tree.domain (a n)) :=
    Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (hm n) (hs hy)
  linarith [dist_triangle x z y]

/-- The target: a dense G-delta of the root carrying high branches. -/
theorem Gap1_of : CriticalFK.P1082.Gap1 := by
  intro D hp
  let U : ℕ → Set ST3.Sphere := fun n => level D n ∩ highSet D n
  have hU : ∀ n, IsOpen (U n) := fun n => (isOpen_level D n).inter (isOpen_highSet D n)
  have hd : ∀ n, D.tree.domain [] ⊆ closure (U n) := by
    intro n x hx
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨y, ⟨hyV, hyR⟩, hy⟩ := mem_closure_iff.1 (root_subset_closure_level D n hx)
      (V ∩ D.tree.domain []) (hV.inter (D.tree.isOpen [])) ⟨hxV, hx⟩
    obtain ⟨w, ⟨hwV, hwl⟩, hw⟩ := mem_closure_iff.1 (root_subset_closure_highSet D hp n hyR)
      (V ∩ level D n) (hV.inter (isOpen_level D n)) ⟨hyV, hy⟩
    exact ⟨w, hwV, hwl, hw⟩
  refine ⟨D.tree.domain [] ∩ ⋂ n, U n,
    (D.tree.isOpen []).isGδ.inter (.iInter_of_isOpen hU), inter_subset_left,
    baire_open (D.tree.isOpen []) U hU hd, ?_⟩
  rintro z ⟨_, hz⟩
  have hz' := mem_iInter.1 hz
  obtain ⟨a, h0, ha, hc, hm, hl⟩ := exists_branch D fun n => (hz' n).1
  refine ⟨⟨a, h0, ha, hc, hm, fun M => ?_⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨b, hb, hkb, hzb⟩ := (hz' k).2
  refine ⟨b.length, ?_⟩
  rw [overlap_eq_of_length D.tree (ha b.length) hb (hm _) hzb (hl _)]
  exact hk.trans hkb

end CriticalFK.P1123
