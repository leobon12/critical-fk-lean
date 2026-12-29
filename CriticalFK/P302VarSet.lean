import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# P302, the count of disjoint connected pieces: set level

`Cnt A`: disjoint connected subsets of `A` of diameter at least `D`: at most `C D^(-15/8)`. It passes to subsets, to injective
Lipschitz images of compact sets, and it is local in the time of a simple path.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology

namespace CriticalFK.P302

def Cnt (A : Set ℂ) : Prop := ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ D ∈ Ioo 0 D₀, ∀ 𝒜 : Finset (Set ℂ),
  (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ A ∧ D ≤ diam a) → (𝒜 : Set (Set ℂ)).PairwiseDisjoint id →
    (𝒜.card : ℝ) ≤ C * D ^ (-(15 / 8 : ℝ))

theorem Cnt.mono {A B : Set ℂ} (h : Cnt B) (hAB : A ⊆ B) : Cnt A := by
  obtain ⟨C, D₀, hD₀, h1⟩ := h
  exact ⟨C, D₀, hD₀, fun D hD 𝒜 h𝒜 => h1 D hD 𝒜 fun a ha => ⟨(h𝒜 a ha).1, (h𝒜 a ha).2.1.trans hAB, (h𝒜 a ha).2.2⟩⟩

/-- Preimages of connected sets under an injective continuous map of a compact set. -/
theorem preconn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Set X} (hI : IsCompact I)
    {g : X → Y} (hg : ContinuousOn g I)
    (hi : InjOn g I) {a : Set Y} (ha : IsPreconnected a) (hsub : a ⊆ g '' I) : IsPreconnected (I ∩ g ⁻¹' a) := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have hc : Continuous (I.domRestrict g) := hg.domRestrict
  have h1 : IsPreconnected (I.domRestrict g ⁻¹' a) :=
    ha.preimage_of_isClosedMap (injOn_iff_injective.1 hi) hc.isClosedMap (by rwa [range_domRestrict])
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨hx, hxa⟩; exact ⟨⟨x, hx⟩, hxa, rfl⟩
  · rintro ⟨⟨y, hy⟩, hya, rfl⟩; exact ⟨hy, hya⟩

/-- Disjoint sets which each contain one of finitely many points. -/
theorem card_le_points {ι κ X : Type*} (s : Finset ι) (J : ι → Set X) (hJ : (s : Set ι).PairwiseDisjoint J)
    (G : Finset κ) (x : κ → X) (h : ∀ a ∈ s, ∃ k ∈ G, x k ∈ J a) : s.card ≤ G.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have : Nonempty κ := ⟨(h a₀ ha₀).choose⟩
  choose! k hk hx using h
  refine Finset.card_le_card_of_injOn k hk fun a ha b hb hab => ?_
  by_contra hne
  exact Set.disjoint_left.1 (hJ ha hb hne) (hx a ha) (hab ▸ hx b hb)

/-- **Images** under an injective Lipschitz map of a compact set. -/
theorem Cnt.image {E : Set ℂ} (h : Cnt E) (hE : IsCompact E) {f : ℂ → ℂ} {L : NNReal} (hf : LipschitzOnWith L f E)
    (hi : InjOn f E) : Cnt (f '' E) := by
  classical
  obtain ⟨C, D₀, hD₀, h1⟩ := h
  have hL : (0 : ℝ) < L + 1 := by positivity
  refine ⟨C * ((L : ℝ) + 1) ^ (15 / 8 : ℝ), D₀, hD₀, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  set b : Set ℂ → Set ℂ := fun a => E ∩ f ⁻¹' a with hb
  have him : ∀ a ∈ 𝒜, f '' b a = a := by
    intro a ha
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (h𝒜 a ha).2.1 hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hdb : ∀ a ∈ 𝒜, ∀ a' ∈ 𝒜, a ≠ a' → Disjoint (b a) (b a') := fun a ha a' ha' hne =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdis ha ha' hne) hx.2 hx'.2
  have hcon : ∀ a ∈ 𝒜, IsConnected (b a) := fun a ha => by
    refine ⟨?_, preconn hE hf.continuousOn hi (h𝒜 a ha).1.isPreconnected (h𝒜 a ha).2.1⟩
    have := (h𝒜 a ha).1.nonempty
    rw [← him a ha] at this
    exact this.of_image
  have hbi : InjOn b (𝒜 : Set (Set ℂ)) := by
    intro a ha a' ha' hab
    rw [← him a ha, ← him a' ha', hab]
  have hdiam : ∀ a ∈ 𝒜, D / (L + 1) ≤ diam (b a) := by
    intro a ha
    have h2 : diam a ≤ L * diam (b a) := by
      conv_lhs => rw [← him a ha]
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hf.dist_le_mul x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem (hE.isBounded.subset inter_subset_left) hx hy) L.coe_nonneg)
    rw [div_le_iff₀ hL]
    nlinarith [(h𝒜 a ha).2.2, diam_nonneg (s := b a)]
  have hD' : D / (L + 1) ∈ Ioo 0 D₀ := by
    refine ⟨by positivity, lt_of_le_of_lt (div_le_self hD0.le ?_) hD.2⟩
    linarith [L.coe_nonneg]
  rw [← Finset.card_image_of_injOn hbi]
  refine (h1 _ hD' (𝒜.image b) ?_ ?_).trans (le_of_eq ?_)
  · intro b' hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
    exact ⟨hcon a ha, inter_subset_left, hdiam a ha⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₁)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₂)
    exact hdb a ha a' ha' fun h => hne (by rw [h])
  · rw [Real.div_rpow hD0.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul]; ring

/-- An ordered connected set of times without a point of the mesh `δ/2` is short. -/
theorem short_of_grid {J : Set ℝ} (hJ : J.OrdConnected) {h : ℝ} (hh : 0 < h) {T : ℝ} (hT : J ⊆ Icc 0 T) {M : ℕ}
    (hM : T ≤ M * h) (hg : ∀ k ∈ Finset.range (M + 1), (k : ℝ) * h ∉ J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    |x - y| < h := by
  by_contra hne
  push Not at hne
  wlog hxy : x ≤ y generalizing x y with H
  · exact H hy hx (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hne
  have hx0 := (hT hx).1
  set k := ⌈x / h⌉₊ with hk
  have h1 : x ≤ k * h := (div_le_iff₀ hh).1 (Nat.le_ceil _)
  have h2 : (k : ℝ) * h < x + h := by
    have := Nat.ceil_lt_add_one (div_nonneg hx0 hh.le)
    have h3 : (k : ℝ) * h < (x / h + 1) * h := by gcongr
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h3
  refine hg k (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)) (hJ.out hx hy ⟨h1, by linarith⟩)
  refine Nat.ceil_le.2 ((div_le_iff₀ hh).2 (le_trans (hT hx).2 hM))

/-- **The count is local in time.** -/
theorem cnt_of_cover {γ : ℝ → ℂ} {T : ℝ} {V : Set ℝ} (hV : IsCompact V) (hVT : V ⊆ Icc 0 T)
    (hγ : ContinuousOn γ V) (hi : InjOn γ V) {ι : Type*} (F : Finset ι) (O : ι → Set ℝ) (A : ι → Set ℂ)
    (hO : ∀ i ∈ F, IsOpen (O i)) (hcov : V ⊆ ⋃ i ∈ F, O i) (hA : ∀ i ∈ F, γ '' (V ∩ O i) ⊆ A i)
    (hc : ∀ i ∈ F, Cnt (A i)) : Cnt (γ '' V) := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := V) (c := fun i : F => O i) hV (fun i => hO i i.2) (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  obtain ⟨M, hM⟩ := exists_nat_ge (T / δ)
  rw [div_le_iff₀ hδ] at hM
  choose! C D₀ hD₀ h1 using hc
  have hmin : ∃ d > (0 : ℝ), d ≤ 1 ∧ ∀ i ∈ F, d ≤ D₀ i := by
    clear hcov hO hA hleb
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
    | insert i s his ih =>
      obtain ⟨d, hd, hd1, hds⟩ := ih (fun j hj => hD₀ j (Finset.mem_insert_of_mem hj)) (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      refine ⟨min d (D₀ i), lt_min hd (hD₀ i (Finset.mem_insert_self _ _)), (min_le_left _ _).trans hd1, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hds j hj)
  obtain ⟨d, hd, hd1, hdF⟩ := hmin
  refine ⟨(M + 1 : ℕ) + ∑ i ∈ F, C i, d, hd, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  set J : Set ℂ → Set ℝ := fun a => V ∩ γ ⁻¹' a with hJ
  have hJo : ∀ a ∈ 𝒜, (J a).OrdConnected := fun a ha =>
    (preconn hV hγ hi (h𝒜 a ha).1.isPreconnected (h𝒜 a ha).2.1).ordConnected
  have hJd : (𝒜 : Set (Set ℂ)).PairwiseDisjoint J := fun a ha a' ha' hne =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdis ha ha' hne) hx.2 hx'.2
  set 𝒜₀ := 𝒜.filter fun a => ∃ k ∈ Finset.range (M + 1), (k : ℝ) * δ ∈ J a with h𝒜₀
  have hsub : 𝒜 ⊆ 𝒜₀ ∪ F.biUnion fun i => 𝒜.filter fun a => a ⊆ A i := by
    intro a ha
    by_cases hg : ∃ k ∈ Finset.range (M + 1), (k : ℝ) * δ ∈ J a
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hg⟩)
    push Not at hg
    refine Finset.mem_union_right _ ?_
    obtain ⟨z, hz⟩ := (h𝒜 a ha).1.nonempty
    obtain ⟨x, hx, rfl⟩ := (h𝒜 a ha).2.1 hz
    obtain ⟨⟨i, hiF⟩, hb⟩ := hleb x hx
    refine Finset.mem_biUnion.2 ⟨i, hiF, Finset.mem_filter.2 ⟨ha, fun w hw => ?_⟩⟩
    obtain ⟨y, hy, rfl⟩ := (h𝒜 a ha).2.1 hw
    refine hA i hiF ⟨y, ⟨hy, hb ?_⟩, rfl⟩
    rw [mem_ball, Real.dist_eq]
    exact short_of_grid (hJo a ha) hδ (inter_subset_left.trans hVT) hM hg ⟨hy, hw⟩ ⟨hx, hz⟩
  have hone : (1 : ℝ) ≤ D ^ (-(15 / 8 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD0 (hD.2.le.trans hd1) (by norm_num)
  have h𝒜₀c : (𝒜₀.card : ℝ) ≤ (M + 1 : ℕ) := by
    have := card_le_points 𝒜₀ J (hJd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))) (Finset.range (M + 1))
      (fun k => (k : ℝ) * δ) fun a ha => (Finset.mem_filter.1 ha).2
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hFc : ∀ i ∈ F, ((𝒜.filter fun a => a ⊆ A i).card : ℝ) ≤ C i * D ^ (-(15 / 8 : ℝ)) := fun i hiF =>
    h1 i hiF D ⟨hD0, hD.2.trans_le (hdF i hiF)⟩ _
      (fun a ha => ⟨(h𝒜 a (Finset.mem_filter.1 ha).1).1, (Finset.mem_filter.1 ha).2, (h𝒜 a (Finset.mem_filter.1 ha).1).2.2⟩)
      (hdis.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have hcard : 𝒜.card ≤ 𝒜₀.card + ∑ i ∈ F, (𝒜.filter fun a => a ⊆ A i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc (𝒜.card : ℝ) ≤ 𝒜₀.card + ∑ i ∈ F, ((𝒜.filter fun a => a ⊆ A i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ (M + 1 : ℕ) * D ^ (-(15 / 8 : ℝ)) + ∑ i ∈ F, C i * D ^ (-(15 / 8 : ℝ)) :=
        add_le_add (h𝒜₀c.trans (le_mul_of_one_le_right (by positivity) hone)) (Finset.sum_le_sum hFc)
    _ = _ := by rw [← Finset.sum_mul]; ring

end CriticalFK.P302
