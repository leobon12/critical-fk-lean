import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Convex hulls of compact plane sets are compact (Carathéodory), and a closed
family of compact sets has a closed family of convex hulls. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P144

/-- All segments from `A` to `B`. -/
theorem compact_join {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  have he : convexJoin ℝ A B =
      (fun p : (ℂ × ℂ) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2) '' ((A ×ˢ B) ×ˢ Icc 0 1) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image_lineMap, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, t, ht, rfl⟩
      exact ⟨a, b, t, ⟨⟨ha, hb⟩, ht⟩, rfl⟩
    · rintro ⟨a, b, t, ⟨⟨ha, hb⟩, ht⟩, rfl⟩
      exact ⟨a, ha, b, hb, t, ht, rfl⟩
  rw [he]
  apply ((hA.prod hB).prod isCompact_Icc).image
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

theorem compact_hull {s : Set ℂ} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s = convexJoin ℝ s (convexJoin ℝ s s) := by
    apply Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion] at hx
      obtain ⟨t, ht, hi, hx⟩ := hx
      have hc := AffineIndependent.card_le_finrank_succ hi
      have hf : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → ℂ))) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [Complex.finrank_real_complex])
      have hc3 : t.card ≤ 3 := by
        have : Fintype.card t = t.card := Fintype.card_coe t
        omega
      have hself (a b : ℂ) (ha : a ∈ s) (hb : b ∈ s) : segment ℝ a b ⊆ convexJoin ℝ s s :=
        segment_subset_convexJoin ha hb
      rcases Nat.lt_or_ge t.card 1 with h0 | h1
      · have : t = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [this] at hx
      · obtain h | h | h : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
          have ha : a ∈ s := ht (by simp)
          rw [Finset.coe_singleton, convexHull_singleton] at hx
          rw [mem_singleton_iff.mp hx]
          exact mem_convexJoin.mpr ⟨a, ha, a, hself a a ha ha (left_mem_segment _ _ _),
            left_mem_segment _ _ _⟩
        · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
          have ha : a ∈ s := ht (by simp)
          have hb : b ∈ s := ht (by simp)
          rw [Finset.coe_pair, convexHull_pair] at hx
          exact mem_convexJoin.mpr ⟨a, ha, x, hself a b ha hb hx, right_mem_segment _ _ _⟩
        · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
          have ha : a ∈ s := ht (by simp)
          have hb : b ∈ s := ht (by simp)
          have hc : c ∈ s := ht (by simp)
          rw [Finset.coe_insert, Finset.coe_pair, convexHull_insert (by simp),
            convexHull_pair] at hx
          exact convexJoin_mono (singleton_subset_iff.mpr ha) (hself b c hb hc) hx
    · have h1 : convexJoin ℝ s s ⊆ convexHull ℝ s := fun z hz => by
        obtain ⟨a, ha, b, hb, hz⟩ := mem_convexJoin.mp hz
        exact segment_subset_convexHull ha hb hz
      intro z hz
      obtain ⟨a, ha, b, hb, hz⟩ := mem_convexJoin.mp hz
      exact (convex_convexHull ℝ s).segment_subset (subset_convexHull ℝ s ha) (h1 hb) hz
  rw [he]
  exact compact_join hs (compact_join hs hs)

/-- Hulls of the fibres of a compact relation form a closed relation. -/
theorem closed_hull_relation {X : Type*} [MetricSpace X] {f : ℝ → ℂ} (hf : Continuous f)
    {R : Set (X × ℝ)} (hR : IsCompact R) :
    IsClosed {p : ℂ × X | p.1 ∈ convexHull ℝ (f '' {w | (p.2, w) ∈ R})} := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  by_contra hn
  have hfib : IsCompact {w | (p.2, w) ∈ R} := by
    have h1 : IsCompact (Prod.snd '' (R ∩ (Prod.fst ⁻¹' {p.2}))) :=
      (hR.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
    convert h1 using 1
    ext w
    constructor
    · exact fun h => ⟨(p.2, w), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, w'⟩, ⟨h, hx⟩, rfl⟩
      have hx' : x = p.2 := hx
      subst hx'
      exact h
  obtain ⟨g, α, hg, hα⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (compact_hull (hfib.image hf)).isClosed hn
  have hex : ∀ n, ∃ w, ((q n).2, w) ∈ R ∧ g (q n).1 ≤ g (f w) := by
    intro n
    by_contra hc
    push Not at hc
    have hs : convexHull ℝ (f '' {w | ((q n).2, w) ∈ R}) ⊆ {z | g z < g (q n).1} := by
      apply convexHull_min
      · rintro _ ⟨w, hw, rfl⟩
        exact hc w hw
      · exact convex_halfSpace_lt g.toLinearMap.isLinear _
    exact lt_irrefl (g (q n).1) (show g (q n).1 < g (q n).1 from hs (hq n))
  choose w hw hgw using hex
  obtain ⟨⟨x, u⟩, hxu, φ, hφ, hl⟩ := hR.tendsto_subseq hw
  have hx : Tendsto (fun n => (q (φ n)).2) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hl
  have hu : Tendsto (fun n => w (φ n)) atTop (𝓝 u) := (continuous_snd.tendsto _).comp hl
  have hx' : Tendsto (fun n => (q (φ n)).2) atTop (𝓝 p.2) :=
    ((continuous_snd.tendsto _).comp hlim).comp hφ.tendsto_atTop
  have hz : Tendsto (fun n => (q (φ n)).1) atTop (𝓝 p.1) :=
    ((continuous_fst.tendsto _).comp hlim).comp hφ.tendsto_atTop
  have hxp := tendsto_nhds_unique hx hx'
  subst hxp
  have h1 : g p.1 ≤ g (f u) := le_of_tendsto_of_tendsto' ((g.continuous.tendsto _).comp hz)
    (((g.continuous.comp hf).tendsto _).comp hu) fun n => hgw (φ n)
  have h2 := hg (f u) (subset_convexHull ℝ _ ⟨u, hxu, rfl⟩)
  linarith

end CriticalFK.P144
