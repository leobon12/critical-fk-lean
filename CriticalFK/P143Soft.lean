import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real

/-! # P143, part 3. The abstract second-moment argument

Two independent families of events with a renewal property. If they occur together
for some index of a window, then in expectation they occur together again
`∑ g r * g' r` times. The borderline case is settled by a soft divergence argument. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P143

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- After an occurrence at `k`, with any prescribed non-occurrences before `k`, the event
occurs again at `k + r` with conditional probability at least `g r`. -/
def Renews (μ : Measure Ω) (H : ℕ → Set Ω) (g : ℕ → ℝ≥0∞) (r₀ r₁ : ℕ) : Prop :=
  ∀ k r, r₀ ≤ r → r ≤ r₁ → ∀ J : Finset ℕ, (∀ j ∈ J, j < k) →
    g r * μ (H k ∩ ⋂ j ∈ J, (H j)ᶜ) ≤ μ ((H k ∩ ⋂ j ∈ J, (H j)ᶜ) ∩ H (k + r))

lemma measurableSet_first {H : ℕ → Set Ω} (hH : ∀ k, MeasurableSet (H k)) (k : ℕ) (J : Finset ℕ) :
    MeasurableSet (H k ∩ ⋂ j ∈ J, (H j)ᶜ) :=
  (hH k).inter (Finset.measurableSet_biInter _ fun j _ => (hH j).compl)

/-- First common index `k` in the window starting at `a`. -/
def firstAt (H : ℕ → Set Ω) (H' : ℕ → Set Ω') (a k : ℕ) : Set (Ω × Ω') :=
  (H k ×ˢ H' k) ∩ ⋂ j ∈ Finset.Ico a k, (H j ×ˢ H' j)ᶜ

lemma measurableSet_firstAt {H : ℕ → Set Ω} {H' : ℕ → Set Ω'} (hH : ∀ k, MeasurableSet (H k))
    (hH' : ∀ k, MeasurableSet (H' k)) (a k : ℕ) : MeasurableSet (firstAt H H' a k) :=
  ((hH k).prod (hH' k)).inter
    (Finset.measurableSet_biInter _ fun j _ => ((hH j).prod (hH' j)).compl)

lemma section_right (H : ℕ → Set Ω) (H' : ℕ → Set Ω') (a k : ℕ) (y : Ω') :
    (fun x => (x, y)) ⁻¹' firstAt H H' a k =
      if y ∈ H' k then H k ∩ ⋂ j ∈ (Finset.Ico a k).filter (fun j => y ∈ H' j), (H j)ᶜ else ∅ := by
  ext x
  by_cases hy : y ∈ H' k
  · simp only [firstAt, mem_preimage, mem_inter_iff, mem_prod, hy, and_true, mem_iInter,
      mem_compl_iff, not_and, if_true, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h j hj hx => h j hj.1 hx hj.2, fun h j hj hx hy' => h j ⟨hj, hy'⟩ hx⟩
  · simp [firstAt, hy]

lemma section_left (H : ℕ → Set Ω) (H' : ℕ → Set Ω') (a k : ℕ) (x : Ω) :
    (fun y => (x, y)) ⁻¹' firstAt H H' a k =
      if x ∈ H k then H' k ∩ ⋂ j ∈ (Finset.Ico a k).filter (fun j => x ∈ H j), (H' j)ᶜ else ∅ := by
  ext y
  by_cases hx : x ∈ H k
  · simp only [firstAt, mem_preimage, mem_inter_iff, mem_prod, hx, true_and, mem_iInter,
      mem_compl_iff, not_and, if_true, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j hj hx' => h j ⟨hj, hx'⟩⟩
  · simp [firstAt, hx]

variable {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

lemma renews_pair {H : ℕ → Set Ω} {H' : ℕ → Set Ω'} {g g' : ℕ → ℝ≥0∞} {r₀ r₁ : ℕ}
    (hH : ∀ k, MeasurableSet (H k)) (hH' : ∀ k, MeasurableSet (H' k))
    (h : Renews μ H g r₀ r₁) (h' : Renews μ' H' g' r₀ r₁) (a k r : ℕ) (h0 : r₀ ≤ r) (h1 : r ≤ r₁) :
    g r * g' r * (μ.prod μ') (firstAt H H' a k) ≤
      (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ H' (k + r))) := by
  have hF := measurableSet_firstAt hH hH' a k
  -- first coordinate
  have s1 : g r * (μ.prod μ') (firstAt H H' a k) ≤
      (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ univ)) := by
    rw [Measure.prod_apply_symm hF, Measure.prod_apply_symm (hF.inter ((hH _).prod .univ)),
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hF)]
    apply lintegral_mono
    intro y
    simp only [preimage_inter]
    have e : (fun x => (x, y)) ⁻¹' (H (k + r) ×ˢ (univ : Set Ω')) = H (k + r) := by ext; simp
    rw [e, section_right]
    split_ifs with hy
    · exact h k r h0 h1 _ fun j hj => (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
    · simp
  have s2 : g' r * (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ univ)) ≤
      (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ H' (k + r))) := by
    have hG := hF.inter ((hH (k + r)).prod (MeasurableSet.univ (α := Ω')))
    rw [Measure.prod_apply hG, Measure.prod_apply (hF.inter ((hH _).prod (hH' _))),
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hG)]
    apply lintegral_mono
    intro x
    simp only [preimage_inter]
    rw [section_left]
    by_cases hx : x ∈ H (k + r)
    · have e : Prod.mk x ⁻¹' (H (k + r) ×ˢ (univ : Set Ω')) = univ := by ext; simp [hx]
      have e' : Prod.mk x ⁻¹' (H (k + r) ×ˢ H' (k + r)) = H' (k + r) := by ext; simp [hx]
      rw [e, e', inter_univ]
      split_ifs with hy
      · exact h' k r h0 h1 _ fun j hj => (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
      · simp
    · have e : Prod.mk x ⁻¹' (H (k + r) ×ˢ (univ : Set Ω')) = ∅ := by ext; simp [hx]
      simp [e]
  calc _ = g' r * (g r * (μ.prod μ') (firstAt H H' a k)) := by ring
    _ ≤ _ := (mul_le_mul_right s1 _).trans s2

/-- **The second-moment bound.** -/
theorem second_moment {H : ℕ → Set Ω} {H' : ℕ → Set Ω'} {g g' : ℕ → ℝ≥0∞} {r₀ r₁ : ℕ}
    (hH : ∀ k, MeasurableSet (H k)) (hH' : ∀ k, MeasurableSet (H' k))
    (h : Renews μ H g r₀ r₁) (h' : Renews μ' H' g' r₀ r₁) (a n : ℕ) :
    (∑ r ∈ Finset.Icc r₀ r₁, g r * g' r) *
        (μ.prod μ') (⋃ k ∈ Finset.Ico a (a + n), H k ×ˢ H' k) ≤
      ∑ l ∈ Finset.range (a + n + r₁), if a ≤ l then μ (H l) * μ' (H' l) else 0 := by
  have hF := measurableSet_firstAt hH hH' a
  have hd : ∀ k ∈ Finset.Ico a (a + n), ∀ l ∈ Finset.Ico a (a + n), k ≠ l →
      Disjoint (firstAt H H' a k) (firstAt H H' a l) := by
    intro k hk l hl hkl
    rw [Set.disjoint_left]
    intro p hp hq
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · exact mem_iInter₂.1 hq.2 k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1, hlt⟩) hp.1
    · exact mem_iInter₂.1 hp.2 l (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hl).1, hlt⟩) hq.1
  have hcover : (⋃ k ∈ Finset.Ico a (a + n), H k ×ˢ H' k) ⊆
      ⋃ k ∈ Finset.Ico a (a + n), firstAt H H' a k := by
    intro p hp
    simp only [mem_iUnion, exists_prop] at hp
    have hex : ∃ k, a ≤ k ∧ p ∈ H k ×ˢ H' k := by
      obtain ⟨k, hk, hpk⟩ := hp
      exact ⟨k, (Finset.mem_Ico.1 hk).1, hpk⟩
    have hs := Nat.find_spec hex
    obtain ⟨k, hk, hpk⟩ := hp
    have hle := Nat.find_min' hex ⟨(Finset.mem_Ico.1 hk).1, hpk⟩
    simp only [mem_iUnion, exists_prop]
    refine ⟨Nat.find hex, Finset.mem_Ico.2 ⟨hs.1, hle.trans_lt (Finset.mem_Ico.1 hk).2⟩, hs.2, ?_⟩
    simp only [mem_iInter]
    intro j hj hjp
    exact Nat.find_min hex (Finset.mem_Ico.1 hj).2 ⟨(Finset.mem_Ico.1 hj).1, hjp⟩
  have hsum : (μ.prod μ') (⋃ k ∈ Finset.Ico a (a + n), H k ×ˢ H' k) ≤
      ∑ k ∈ Finset.Ico a (a + n), (μ.prod μ') (firstAt H H' a k) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
  calc _ ≤ (∑ r ∈ Finset.Icc r₀ r₁, g r * g' r) *
        ∑ k ∈ Finset.Ico a (a + n), (μ.prod μ') (firstAt H H' a k) := mul_le_mul_right hsum _
    _ = ∑ r ∈ Finset.Icc r₀ r₁, ∑ k ∈ Finset.Ico a (a + n),
        g r * g' r * (μ.prod μ') (firstAt H H' a k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ Finset.Icc r₀ r₁, ∑ k ∈ Finset.Ico a (a + n),
        (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ H' (k + r))) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun k _ => ?_
      exact renews_pair hH hH' h h' a k r (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2
    _ = ∑ k ∈ Finset.Ico a (a + n), ∑ r ∈ Finset.Icc r₀ r₁,
        (μ.prod μ') (firstAt H H' a k ∩ (H (k + r) ×ˢ H' (k + r))) := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.Ico a (a + n), ∑ l ∈ Finset.range (a + n + r₁), if a ≤ l then
        (μ.prod μ') (firstAt H H' a k ∩ (H l ×ˢ H' l)) else 0 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ico.1 hk
      rw [← Finset.sum_image (f := fun l => (μ.prod μ') (firstAt H H' a k ∩ (H l ×ˢ H' l)))
        (g := fun r => k + r) (fun x _ y _ hxy => Nat.add_left_cancel hxy), ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset
      intro l hl
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hl
      have := Finset.mem_Icc.1 hr
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    _ = ∑ l ∈ Finset.range (a + n + r₁), ∑ k ∈ Finset.Ico a (a + n), if a ≤ l then
        (μ.prod μ') (firstAt H H' a k ∩ (H l ×ˢ H' l)) else 0 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hl
      · have hm := (hH l).prod (hH' l)
        rw [← Measure.prod_prod, ← measure_biUnion_finset
          (fun k hk j hj hkj => (hd k hk j hj hkj).mono inter_subset_left inter_subset_left)
          (fun k _ => (hF k).inter hm)]
        exact measure_mono (iUnion₂_subset fun k _ => inter_subset_right)
      · simp

/-- **The divergence argument.** -/
theorem soft_zero {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {C A c : ℝ} (hc : 0 ≤ c) (hA : 0 < A) (r₀ : ℕ)
    (hC : ∀ n, n * f n ≤ C) (h1 : ∀ n, 1 ≤ n → r₀ ≤ n → c ≤ A * (n * f n))
    (h2 : ∀ n, 1 ≤ n → r₀ ≤ n → c * ∑ r ∈ Finset.Icc r₀ n, f r ≤ A * (n * f n)) : c = 0 := by
  by_contra hne
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
  have hlow : ∀ r ∈ {r : ℕ | r₀ + 1 ≤ r}, c / A * (1 / r) ≤ f r := by
    intro r hr
    have hr' : r₀ + 1 ≤ r := hr
    have h := h1 r (by omega) (by omega)
    have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    linarith
  -- the partial sums of `f` are bounded, so the harmonic series converges
  have hb : ∀ n, ∑ r ∈ Finset.range n, f r ≤ ∑ r ∈ Finset.range (r₀ + 1), f r + A * C / c := by
    intro n
    have hC0 : 0 ≤ C := by simpa using hC 0
    have hB : 0 ≤ A * C / c := by positivity
    have hs : ∑ r ∈ Finset.Icc r₀ (n + r₀ + 1), f r ≤ A * C / c := by
      rw [le_div_iff₀ hc']
      have := h2 (n + r₀ + 1) (by omega) (by omega)
      have := mul_le_mul_of_nonneg_left (hC (n + r₀ + 1)) hA.le
      linarith
    calc ∑ r ∈ Finset.range n, f r
        ≤ ∑ r ∈ Finset.range (r₀ + 1) ∪ Finset.Icc r₀ (n + r₀ + 1), f r := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hr ⊢
            omega
          · intro r _ _
            exact hf r
      _ ≤ _ := by
          have := Finset.sum_union_inter (s₁ := Finset.range (r₀ + 1))
            (s₂ := Finset.Icc r₀ (n + r₀ + 1)) (f := f)
          have h0 : 0 ≤ ∑ r ∈ Finset.range (r₀ + 1) ∩ Finset.Icc r₀ (n + r₀ + 1), f r :=
            Finset.sum_nonneg fun r _ => hf r
          linarith
  have hsum : Summable f := summable_of_sum_range_le hf hb
  have hh : Summable fun r : ℕ => c / A * (1 / ((r + (r₀ + 1) : ℕ) : ℝ)) :=
    ((summable_nat_add_iff (r₀ + 1)).2 hsum).of_nonneg_of_le (fun r => by positivity)
      fun r => hlow _ (show r₀ + 1 ≤ r + (r₀ + 1) by omega)
  have hh' : Summable fun r : ℕ => (1 / ((r + (r₀ + 1) : ℕ) : ℝ)) :=
    (summable_mul_left_iff (by positivity)).1 hh
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun r : ℕ => 1 / (r : ℝ))
    (r₀ + 1)).1 hh')

end CriticalFK.P143
