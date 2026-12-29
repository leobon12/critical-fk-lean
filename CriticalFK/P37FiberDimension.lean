import CriticalFK.P37Defs
import ThickPoints.DcFinal
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Topology
namespace CriticalFK.P37

theorem singleton_of_countable_compact_cover
    {E : Type*} [MetricSpace E] {F : Set E} (hF : IsConnected F)
    (K : ℕ → Set E) (hK : ∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n))
    (hcover : F ⊆ ⋃ n, K n) : ∃ x, F = {x} := by
  have hdim := ThickPoints.Dc.coveringDim_le_zero_of_subset_iUnion hK hcover
  haveI : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hF.isPreconnected
  have hsub : Subsingleton F := by
    by_contra hn
    haveI : Nontrivial F := not_subsingleton_iff_nontrivial.mp hn
    have h1 := ThickPoints.one_le_coveringDim_of_connected (X := F)
    exact (by norm_num : ¬ (1 : WithBot ℕ∞) ≤ 0) (h1.trans hdim)
  obtain ⟨x, hx⟩ := hF.nonempty
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩⟩
  intro y hy
  exact congrArg Subtype.val (hsub.elim (⟨y, hy⟩ : F) ⟨x, hx⟩)

namespace Dimension

theorem interval_free_totally_disconnected {E : Type*} (F : Set E) (a : ℝ → E)
    (hfree : IntervalFreeSection F a) :
    IsTotallyDisconnected (Icc 0 1 ∩ a ⁻¹' F) := by
  intro T hT hTc s hs t ht
  by_contra hne
  wlog hst : s < t generalizing s t
  · exact this ht hs (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hst) (Ne.symm hne))
  apply hfree s t (hT hs).1 (hT ht).1 hst
  rintro _ ⟨u, hu, rfl⟩
  exact (hT (hTc.Icc_subset hs ht hu)).2

theorem compact_arc_section {E : Type*} [MetricSpace E] {F : Set E}
    (hF : IsCompact F) (a : ℝ → E)
    (ha : ContinuousOn a (Icc 0 1)) (hinj : InjOn a (Icc 0 1))
    (hfree : IntervalFreeSection F a) :
    IsCompact (F ∩ a '' Icc 0 1) ∧ IsTotallyDisconnected (F ∩ a '' Icc 0 1) := by
  let S : Set ℝ := Icc 0 1 ∩ a ⁻¹' F
  have hS : IsCompact S := by
    have hc : IsCompact {t : Icc (0 : ℝ) 1 | a t.val ∈ F} :=
      (hF.isClosed.preimage (continuousOn_iff_continuous_restrict.mp ha)).isCompact
    have he : Subtype.val '' {t : Icc (0 : ℝ) 1 | a t.val ∈ F} = S := by
      ext z
      simp [S]
      tauto
    simpa only [he] using hc.image continuous_subtype_val
  have hSc : IsTotallyDisconnected S := interval_free_totally_disconnected F a hfree
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr hSc
  let b : S → E := fun z => a z.val
  have hb : Continuous b := ha.comp_continuous continuous_subtype_val (fun z => z.property.1)
  have hbi : Function.Injective b := fun u v h =>
    Subtype.ext (hinj u.property.1 v.property.1 h)
  have hbemb : IsEmbedding b := (hb.isClosedEmbedding hbi).isEmbedding
  have hr : b '' univ = F ∩ a '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨u, _, rfl⟩
      exact ⟨u.property.2, u.val, u.property.1, rfl⟩
    · rintro ⟨hzF, u, hu, rfl⟩
      exact ⟨⟨u, hu, hzF⟩, mem_univ _, rfl⟩
  rw [← hr]
  exact ⟨isCompact_univ.image hb,
    hbemb.isTotallyDisconnected_image.mpr (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end Dimension

theorem singleton_of_interval_free_arcs
    {E : Type*} [MetricSpace E] {F : Set E}
    (hF : IsCompact F) (hconn : IsConnected F) (a : ℕ → ℝ → E)
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 1) ∧ Set.InjOn (a n) (Icc 0 1))
    (hcover : F ⊆ ⋃ n, a n '' Icc 0 1)
    (hfree : ∀ n, IntervalFreeSection F (a n)) : ∃ x, F = {x} := by
  apply singleton_of_countable_compact_cover hconn (fun n => F ∩ a n '' Icc 0 1)
    (fun n => Dimension.compact_arc_section hF (a n) (ha n).1 (ha n).2 (hfree n))
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨n, hx, hn⟩

end CriticalFK.P37
