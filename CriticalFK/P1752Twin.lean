import CriticalFK.P1752Main

/-! P1752: two realized pairs of two keys which are the same sums of recorded sizes (twins). Off the zeros of
finitely many forms a pair is determined by its twin, so keys with twins on both sides have equally many
realized pairs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

variable {c : FiniteChartCode}

/-- The same ranks, and each mark stands behind the same slices of its ring, or behind the same sweeps and
the same number of jumps. -/
def Twin (c : FiniteChartCode) (k : RawChartKey c) (z : List ℕ × (Mark c → Spot)) (k' : RawChartKey c)
    (z' : List ℕ × (Mark c → Spot)) : Prop :=
  z'.1 = z.1 ∧ ∀ κ, (isCut (endA κ) = true ∧ ∃ J ⊆ ring κ,
      (z.2 κ).1 = ∑ j ∈ J, outerOf c k j ∧ (z'.2 κ).1 = ∑ j ∈ J, outerOf c k' j) ∨
    (isCut (endA κ) = false ∧ ∃ J ⊆ sweepSet c, ∃ g ≤ (reqs c).length,
      (z.2 κ).1 = ∑ j ∈ J, durOf c k j + g ∧ (z'.2 κ).1 = ∑ j ∈ J, durOf c k' j + g)

abbrev Part (c : FiniteChartCode) := {J // J ∈ (Finset.range (reqs c).length).powerset}

def gap (J J' : Finset ℕ) (j : ℕ) : ℝ := (if j ∈ J then 1 else 0) - if j ∈ J' then 1 else 0

theorem gap_sum {J J' S : Finset ℕ} (h : J ⊆ S) (h' : J' ⊆ S) (f : ℕ → ℝ) :
    ∑ j ∈ S, gap J J' j * f j = ∑ j ∈ J, f j - ∑ j ∈ J', f j := by
  simp only [gap, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 h, Finset.inter_eq_right.2 h']

theorem gap_ne {J J' S : Finset ℕ} (h : J ⊆ S) (h' : J' ⊆ S) (hne : J ≠ J') : ∃ j ∈ S, gap J J' j ≠ 0 := by
  by_contra hn
  push Not at hn
  refine hne (Finset.ext fun j => ?_)
  by_cases hj : j ∈ S
  · have := hn j hj
    unfold gap at this
    by_cases h1 : j ∈ J <;> by_cases h2 : j ∈ J' <;> simp [h1, h2] at this ⊢
  · exact ⟨fun h1 => absurd (h h1) hj, fun h1 => absurd (h' h1) hj⟩

def ringGap (i : Mark c × Part c × Part c) (s : ChartScales) : ℝ :=
  if i.2.1.1 ⊆ ring i.1 ∧ i.2.2.1 ⊆ ring i.1 ∧ i.2.1.1 ≠ i.2.2.1 then
    ∑ j ∈ ring i.1, gap i.2.1.1 i.2.2.1 j * oS c s j else 1

def clockGap (i : Part c × Part c) (s : ChartScales) : ℝ :=
  if i.1.1 ⊆ sweepSet c ∧ i.2.1 ⊆ sweepSet c ∧ i.1.1 ≠ i.2.1 then
    ∑ j ∈ sweepSet c, gap i.1.1 i.2.1 j * dS c s j else 1

theorem ringGap_continuous (i : Mark c × Part c × Part c) : Continuous (ringGap i) := by
  have h1 := oS_continuous (c := c)
  unfold ringGap; split_ifs <;> fun_prop

theorem clockGap_continuous (i : Part c × Part c) : Continuous (clockGap i) := by
  have h1 := dS_continuous (c := c)
  unfold clockGap; split_ifs <;> fun_prop

/-- Scales at which different sums are different. -/
def Apart (c : FiniteChartCode) : Set ChartScales :=
  {s | (∀ i : Mark c × Part c × Part c, ringGap i s ≠ 0) ∧ ∀ i : Part c × Part c, clockGap i s ≠ 0}

theorem apart_full (h1 : SpreadOuter) (h2 : SpreadDurations) : OnScales fun c _ P => Full c P (Apart c) := by
  intro c hc bound P hP hlim
  have h0 : ∀ R₀ : Measure ChartScales, R₀ {s : ChartScales | (1:ℝ) = 0} = 0 := by simp
  refine ⟨?_, fun R₀ hR => ?_⟩
  · unfold Apart
    rw [ofPred_and, ofPred_forall, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_ne_fun (ringGap_continuous i) continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_ne_fun (clockGap_continuous i) continuous_const)
  · have e : (Apart c)ᶜ = (⋃ i : Mark c × Part c × Part c, {s | ringGap i s = 0}) ∪
        ⋃ i : Part c × Part c, {s | clockGap i s = 0} := by
      ext s; simp only [Apart, mem_compl_iff, mem_ofPred_eq, mem_union, mem_iUnion, not_and_or, not_forall, not_not]
    rw [e]
    refine measure_union_null (measure_iUnion_null fun i => ?_) (measure_iUnion_null fun i => ?_)
    · unfold ringGap
      split_ifs with h
      · exact h1 c hc bound P hP hlim _ _ (fun j hj => ring_cut hj) (gap_ne h.1 h.2.1 h.2.2) R₀ hR
      · exact h0 R₀
    · unfold clockGap
      split_ifs with h
      · exact h2 c hc bound P hP hlim _ subset_rfl (gap i.1.1 i.2.1) (gap_ne h.1 h.2.1 h.2.2) 0 R₀ hR
      · exact h0 R₀

/-- A pair is determined by its twin. -/
theorem twin_inj {bound : ℕ} {P P' : ℝ} (hP' : 1 < P') {k k' : RawChartKey c}
    {z₁ z₂ z' : List ℕ × (Mark c → Spot)} (h₁ : z₁ ∈ types c bound P k) (h₂ : z₂ ∈ types c bound P k)
    (h' : z' ∈ types c bound P' k') (t₁ : Twin c k z₁ k' z') (t₂ : Twin c k z₂ k' z')
    (hr : ∀ i : Mark c × Part c × Part c, ringGap i (keyScales c P' k') ≠ 0)
    (hs : ∀ i : Part c × Part c, 1 + ((reqs c).length:ℝ) ≤ |clockGap i (keyScales c P' k')| * F05.peelingTime P') :
    z₁ = z₂ := by
  have hP0 : 0 < P' := by linarith
  have hT := P1302.peelingTime_pos hP'
  obtain ⟨x, u, hx, hB, hk, -⟩ := type_map h'
  refine Prod.ext (t₁.1.symm.trans t₂.1) (funext fun κ => Prod.ext ?_
    ((spot_read h₁ κ).1.trans (spot_read h₂ κ).1.symm))
  have part : ∀ {J : Finset ℕ}, J ⊆ ring κ ∨ J ⊆ sweepSet c → J ∈ (Finset.range (reqs c).length).powerset := by
    rintro J (h | h) <;> exact Finset.mem_powerset.2 (h.trans (Finset.filter_subset _ _))
  rcases t₁.2 κ with ⟨hc, J₁, hJ₁, a₁, b₁⟩ | ⟨hc, J₁, hJ₁, g₁, hg₁, a₁, b₁⟩
  · rcases t₂.2 κ with ⟨-, J₂, hJ₂, a₂, b₂⟩ | ⟨hc', -⟩
    swap
    · rw [hc] at hc'; cases hc'
    by_cases hJ : J₁ = J₂
    · rw [a₁, a₂, hJ]
    · exfalso
      have h := hr (κ, ⟨J₁, part (.inl hJ₁)⟩, ⟨J₂, part (.inl hJ₂)⟩)
      simp only [ringGap] at h
      rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨hJ₁, hJ₂, hJ⟩), gap_sum hJ₁ hJ₂] at h
      have ho : ∀ J ⊆ ring κ, ∑ j ∈ J, oS c (keyScales c P' k') j = ((∑ j ∈ J, outerOf c k' j : ℕ) : ℝ) / P' := by
        intro J hJ
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨b, hb, hb'⟩ := ring_cut (hJ hj)
        rw [← hk, oS_key hb hb']
      rw [ho _ hJ₁, ho _ hJ₂, ← b₁, ← b₂, sub_self] at h
      exact h rfl
  · rcases t₂.2 κ with ⟨hc', -⟩ | ⟨-, J₂, hJ₂, g₂, hg₂, a₂, b₂⟩
    · rw [hc] at hc'; cases hc'
    have hd : ∀ J ⊆ sweepSet c, (∑ j ∈ J, dS c (keyScales c P' k') j) * F05.peelingTime P' =
        ((∑ j ∈ J, durOf c k' j : ℕ) : ℝ) := by
      intro J hJ
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dS_key (hJ hj)]; field_simp
    by_cases hJ : J₁ = J₂
    · subst hJ
      omega
    · exfalso
      have h := hs (⟨J₁, part (.inr hJ₁)⟩, ⟨J₂, part (.inr hJ₂)⟩)
      simp only [clockGap] at h
      rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨hJ₁, hJ₂, hJ⟩), gap_sum hJ₁ hJ₂] at h
      have habs : ∀ y : ℝ, |y| * F05.peelingTime P' = |y * F05.peelingTime P'| := fun y => by
        rw [abs_mul, abs_of_pos hT]
      rw [habs, sub_mul, hd _ hJ₁, hd _ hJ₂] at h
      have e : ((∑ j ∈ J₁, durOf c k' j : ℕ) : ℝ) + g₁ = ((∑ j ∈ J₂, durOf c k' j : ℕ) : ℝ) + g₂ := by
        exact_mod_cast b₁.symm.trans b₂
      have h1 : (g₁:ℝ) ≤ (reqs c).length := by exact_mod_cast hg₁
      have h2 : (g₂:ℝ) ≤ (reqs c).length := by exact_mod_cast hg₂
      have h3 : (0:ℝ) ≤ g₁ := Nat.cast_nonneg _
      have h4 : (0:ℝ) ≤ g₂ := Nat.cast_nonneg _
      rcases le_abs'.1 h with h | h <;> linarith

/-- Twins on both sides: equally many realized pairs. -/
theorem same_count {A B : Type} {S : Set A} {S' : Set B} {R : A → B → Prop} {R' : B → A → Prop}
    (h : ∀ z ∈ S, ∃ z' ∈ S', R z z') (h' : ∀ z ∈ S', ∃ z' ∈ S, R' z z')
    (i : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ z' ∈ S', R z₁ z' → R z₂ z' → z₁ = z₂)
    (i' : ∀ z₁ ∈ S', ∀ z₂ ∈ S', ∀ z' ∈ S, R' z₁ z' → R' z₂ z' → z₁ = z₂) : S.ncard = S'.ncard := by
  choose f hf hR using h
  choose g hg hR' using h'
  obtain ⟨e⟩ := Function.Embedding.antisymm (α := S) (β := S')
    ⟨fun z => ⟨f z z.2, hf _ _⟩, fun z w e => Subtype.ext
      (i _ z.2 _ w.2 _ (hf _ w.2) (by have := congrArg Subtype.val e; simp only at this; rw [← this]; exact hR _ z.2) (hR _ w.2))⟩
    ⟨fun z => ⟨g z z.2, hg _ _⟩, fun z w e => Subtype.ext
      (i' _ z.2 _ w.2 _ (hg _ w.2) (by have := congrArg Subtype.val e; simp only at this; rw [← this]; exact hR' _ z.2) (hR' _ w.2))⟩
  exact Nat.card_congr e

end CriticalFK.P1752
