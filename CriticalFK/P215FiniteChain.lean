import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! The finite-chain argument in L6.9, p. 99. Open equivalence classes
on a compact set of hitting times are insufficient by themselves: the two
endpoints of each complementary gap must also be equivalent. -/
noncomputable section
open Set Topology
namespace CriticalFK.P215

/-- A compact partition that separates two ordered points has a gap with
one endpoint in each part. -/
theorem compact_partition_gap {A B : Set ℝ}
    (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) (hxy : x < y) :
    ∃ a ∈ A, ∃ b ∈ B, a < b ∧ Disjoint (Ioo a b) (A ∪ B) := by
  obtain ⟨a, ha, hmax⟩ := (hA.inter_right isClosed_Icc).exists_isGreatest
    (show (A ∩ Icc x y).Nonempty from ⟨x, hx, le_rfl, hxy.le⟩)
  obtain ⟨b, hb, hmin⟩ := (hB.inter_right isClosed_Icc).exists_isLeast
    (show (B ∩ Icc a y).Nonempty from ⟨y, hy, ha.2.2, le_rfl⟩)
  refine ⟨a, ha.1, b, hb.1, ?_, ?_⟩
  · exact lt_of_le_of_ne hb.2.1 (fun he =>
      Set.disjoint_left.mp hd ha.1 (he ▸ hb.1))
  · rw [Set.disjoint_left]
    intro z hz hzAB
    rcases hzAB with hzA | hzB
    · exact (not_le_of_gt hz.1) (hmax ⟨hzA, ha.2.1.trans hz.1.le,
        hz.2.le.trans hb.2.2⟩)
    · exact (not_le_of_gt hz.2) (hmin ⟨hzB, hz.1.le,
        hz.2.le.trans hb.2.2⟩)

/-- Finite joinability is global on a compact hitting-time set once its
classes are relatively open and every excursion gap has joinable endpoints.
No infinite concatenation is taken in this argument. -/
theorem compact_gap_equivalence {K : Set ℝ} (hK : IsCompact K)
    (R : K → K → Prop) (hr : ∀ x, R x x)
    (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z)
    (ho : ∀ x, IsOpen {y | R x y})
    (hg : ∀ x y : K, (x : ℝ) < y → Disjoint (Ioo (x : ℝ) y) K → R x y) :
    ∀ x y, R x y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hforward : ∀ x y : K, (x : ℝ) < y → R x y := by
    intro x y hxy
    by_contra hn
    have hc : IsClosed {z | R x z} := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      refine ⟨{w | R z w}, ?_, ho z, hr z⟩
      intro w hzw hxw
      exact hz (ht hxw (hs hzw))
    let A : Set ℝ := Subtype.val '' {z | R x z}
    let B : Set ℝ := Subtype.val '' {z | ¬ R x z}
    have hA : IsCompact A := hc.isCompact.image continuous_subtype_val
    have hB : IsCompact B := (ho x).isClosed_compl.isCompact.image
      continuous_subtype_val
    have hd : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro z ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      exact hb ((Subtype.val_injective he) ▸ ha)
    obtain ⟨a, ⟨a', ha, rfl⟩, b, ⟨b', hb, rfl⟩, hab, hgap⟩ :=
      compact_partition_gap hA hB hd
        (show (x : ℝ) ∈ A from ⟨x, hr x, rfl⟩)
        (show (y : ℝ) ∈ B from ⟨y, hn, rfl⟩) hxy
    apply hb
    apply ht ha
    apply hg a' b' hab
    apply hgap.mono_right
    intro z hz
    by_cases hh : R x ⟨z, hz⟩
    · exact Or.inl ⟨⟨z, hz⟩, hh, rfl⟩
    · exact Or.inr ⟨⟨z, hz⟩, hh, rfl⟩
  intro x y
  rcases lt_trichotomy (x : ℝ) y with h | h | h
  · exact hforward x y h
  · exact Subtype.val_injective h ▸ hr x
  · exact hs (hforward y x h)

end CriticalFK.P215
