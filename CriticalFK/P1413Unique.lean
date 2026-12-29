import CriticalFK.P1413Tie
import CriticalFK.P570Gain
import CriticalFK.P02WeightedRestriction

/-! P1413: two different minimizing paths with the same ends give a tie at some small disk (deterministic). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1413
open P02

/-- Internal distances of subsets of a smaller window, read in either window. -/
theorem internal_restrict {V O : Window} (hVO : V ≤ O) {d : Distance O} {d' : Distance V} (hd : IsLocalLengthMetric d)
    (hd' : IsLocalLengthMetric d') (hr : ∀ x y : V, internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVO x.2⟩ ⟨y, hVO y.2⟩ = d' (x, y)) {A : Set ℂ} (hA : A ⊆ (V : Set ℂ)) (x y : V) :
    internalDistance d {z | z.1 ∈ A} ⟨x, hVO x.2⟩ ⟨y, hVO y.2⟩ = internalDistance d' {z | z.1 ∈ A} x y := by
  have hlen : ∀ p : C(unitInterval, V), curveLength d ((P46.windowInclusion hVO).comp p) = curveLength d' p :=
    curveLength_comp_eq_of_local d' d hd' hd (P46.windowInclusion hVO) (restriction_germs hVO d d' hd hr)
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
    refine iInf_le_of_le ((P46.windowInclusion hVO).comp p) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVO) h0) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVO) h1) <| iInf_le_of_le (fun t => hp t) (hlen p).le
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
    let w : C(unitInterval, V) :=
      ⟨fun t => ⟨p t, hA (hp t)⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    have hw0 : w 0 = x := Subtype.ext (congrArg (fun z : O => z.1) h0)
    have hw1 : w 1 = y := Subtype.ext (congrArg (fun z : O => z.1) h1)
    have heq : (P46.windowInclusion hVO).comp w = p := by ext t; rfl
    rw [← heq, hlen]
    exact iInf_le_of_le w <| iInf_le_of_le hw0 <| iInf_le_of_le hw1 <| iInf_le_of_le (fun t => hp t) le_rfl

section
variable {O : Window} {d : Distance O} {W : Set O} {p q : O} {L : ℝ} {γ γ' : C(ℝ, O)}

theorem mem_clamp (h : S18.ArcGeodesic d W p q L γ) (s : ℝ) : ∃ t ∈ Icc 0 L, γ t = γ s := by
  obtain ⟨hL, h0, h1, -, h2, h3, -⟩ := h
  rcases le_total s 0 with hs | hs
  · exact ⟨0, ⟨le_rfl, hL⟩, h0.trans (h2 s hs).symm⟩
  rcases le_total L s with hs' | hs'
  · exact ⟨L, ⟨hL, le_rfl⟩, h1.trans (h3 s hs').symm⟩
  · exact ⟨s, ⟨hs, hs'⟩, rfl⟩

theorem range_eq (h : S18.ArcGeodesic d W p q L γ) : range γ = γ '' Icc 0 L := by
  refine subset_antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht, e⟩ := mem_clamp h s
  exact ⟨t, ht, e⟩

theorem compact_range (h : S18.ArcGeodesic d W p q L γ) : IsCompact (Subtype.val '' range γ : Set ℂ) := by
  rw [range_eq h]
  exact (isCompact_Icc.image γ.continuous).image continuous_subtype_val

/-- A point of one minimizing path which the other one does not have at the same time is not on the other one. -/
theorem not_mem_range (h : S18.ArcGeodesic d W p q L γ) (h' : S18.ArcGeodesic d W p q L γ') {t : ℝ}
    (ht : t ∈ Icc 0 L) (hne : γ t ≠ γ' t) : γ t ∉ range γ' := by
  rintro ⟨s, hs⟩
  obtain ⟨u, hu, e⟩ := mem_clamp h' s
  have a1 := h.2.2.2.2.2.2.1 0 ⟨le_rfl, h.1⟩ t ht
  have a2 := h'.2.2.2.2.2.2.1 0 ⟨le_rfl, h.1⟩ u hu
  rw [h.2.1] at a1
  rw [h'.2.1, e, hs, a1, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg ht.1, abs_of_nonneg hu.1,
    ENNReal.ofReal_eq_ofReal_iff ht.1 hu.1] at a2
  exact hne (by rw [a2, e, hs, ← a2])

theorem eq_of_no_tie (hd : IsLocalLengthMetric d) (h : S18.ArcGeodesic d W p q L γ)
    (h' : S18.ArcGeodesic d W p q L γ') {V : Window} (hVO : V ≤ O) (hVW : {z : O | z.1 ∈ (V : Set ℂ)} ⊆ W)
    (hγ : range γ ⊆ {z : O | z.1 ∈ (V : Set ℂ)}) (hγ' : range γ' ⊆ {z : O | z.1 ∈ (V : Set ℂ)})
    {d' : Distance V} (hd' : IsLocalLengthMetric d') (hr : ∀ x y : V, internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVO x.2⟩ ⟨y, hVO y.2⟩ = d' (x, y)) {e : ℕ → V} (he : DenseRange e) (hp : p.1 ∈ (V : Set ℂ))
    (hq : q.1 ∈ (V : Set ℂ))
    (hno : ∀ (n : ℕ) (s : ℚ), 0 < (s : ℝ) →
      Metric.closedBall (TopologicalSpace.denseSeq ℂ n) (3 * (s : ℝ)) ⊆ (V : Set ℂ) →
      p.1 ∉ Metric.closedBall (TopologicalSpace.denseSeq ℂ n) (3 * (s : ℝ)) →
      ¬ Tie e (TopologicalSpace.denseSeq ℂ n) s ⟨p.1, hp⟩ ⟨q.1, hq⟩ d') : γ = γ' := by
  by_contra hn
  obtain ⟨t, hne⟩ : ∃ t, γ t ≠ γ' t := by
    by_contra hh
    push Not at hh
    exact hn (ContinuousMap.ext hh)
  have ht : t ∈ Icc 0 L := by
    refine ⟨not_lt.1 fun hh => hne ?_, not_lt.1 fun hh => hne ?_⟩
    · rw [h.2.2.2.2.1 t hh.le, h'.2.2.2.2.1 t hh.le]
    · rw [h.2.2.2.2.2.1 t hh.le, h'.2.2.2.2.2.1 t hh.le]
  have hz := not_mem_range h h' ht hne
  have hzV : (γ t).1 ∈ (V : Set ℂ) := hγ ⟨t, rfl⟩
  have hzr : (γ t).1 ∈ (Subtype.val '' range γ' : Set ℂ)ᶜ := by
    rintro ⟨y, hy, e⟩
    exact hz (Subtype.ext e ▸ hy)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (V.isOpen.inter (compact_range h').isClosed.isOpen_compl) _ ⟨hzV, hzr⟩
  obtain ⟨s, hs0, hs⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨_, hcn, ⟨n, rfl⟩⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) (γ t).1 s hs0
  set c := TopologicalSpace.denseSeq ℂ n
  have hcz : dist (γ t).1 c < s := by rw [dist_comm]; exact hcn
  have hsub : Metric.closedBall c (3 * (s : ℝ)) ⊆ Metric.ball (γ t).1 ε := fun y hy => by
    have h1 := Metric.mem_closedBall.1 hy
    have h2 := dist_triangle_right y (γ t).1 c
    rw [Metric.mem_ball]; linarith [dist_triangle y c (γ t).1, dist_comm c (γ t).1]
  have off : ∀ u, (γ' u).1 ∉ Metric.closedBall c (3 * (s : ℝ)) := fun u hu =>
    (hball (hsub hu)).2 ⟨_, ⟨u, rfl⟩, rfl⟩
  have hpc : p.1 ∉ Metric.closedBall c (3 * (s : ℝ)) := by rw [← h'.2.1]; exact off 0
  refine hno n s hs0 (fun y hy => (hball (hsub hy)).1) hpc ?_
  let P : V := ⟨p.1, hp⟩
  let Q : V := ⟨q.1, hq⟩
  let Z : V := ⟨(γ t).1, hzV⟩
  have hLL : internalDistance d W p q = ENNReal.ofReal L := h.2.2.2.2.2.2.2
  have e1 : internalDistance d' (away V c s) P Q = ENNReal.ofReal L := by
    have hs : away V c s = {z : V | z.1 ∈ (V : Set ℂ) \ Metric.closedBall c (3 * (s : ℝ))} := by
      ext z; exact ⟨fun hz => ⟨z.2, hz⟩, fun hz => hz.2⟩
    rw [hs, ← internal_restrict hVO hd hd' hr sdiff_subset P Q]
    apply le_antisymm
    · have := P570.arc_internal (U := {z : O | z.1 ∈ (V : Set ℂ) \ Metric.closedBall c (3 * (s : ℝ))}) hd h'
        (by rintro _ ⟨u, rfl⟩; exact ⟨hγ' ⟨u, rfl⟩, off u⟩) le_rfl h'.1 le_rfl
      rwa [h'.2.1, h'.2.2.1, sub_zero] at this
    · rw [← hLL]
      exact internalDistance_anti d (fun z hz => hVW hz.1) _ _
  have e2 : through e c s P Q d' = ENNReal.ofReal L := by
    apply le_antisymm
    · have b1 : d' (P, Z) ≤ ENNReal.ofReal t := by
        rw [← hr]
        have := P570.arc_internal (U := {z : O | z.1 ∈ (V : Set ℂ)}) hd h hγ le_rfl ht.1 ht.2
        rwa [h.2.1, sub_zero] at this
      have b2 : d' (Z, Q) ≤ ENNReal.ofReal (L - t) := by
        rw [← hr]
        have := P570.arc_internal (U := {z : O | z.1 ∈ (V : Set ℂ)}) hd h hγ ht.1 ht.2 le_rfl
        rwa [h.2.2.1] at this
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
      have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos (by exact_mod_cast hη.ne')
      have ho : IsOpen {y : V | dist (y : ℂ) c < s ∧ d' (Z, y) < η / 2} :=
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
          (isOpen_lt (d'.continuous.comp (by fun_prop)) continuous_const)
      obtain ⟨i, hi1, hi2⟩ := he.exists_mem_open ho ⟨Z, hcz, by
        rw [hd'.metric.1]; exact hη2⟩
      refine (iInf_le _ ⟨i, hi1⟩).trans ?_
      change d' (P, e i) + d' (e i, Q) ≤ _
      calc d' (P, e i) + d' (e i, Q) ≤ (d' (P, Z) + d' (Z, e i)) + (d' (e i, Z) + d' (Z, Q)) :=
            add_le_add (hd'.metric.2.2.2 _ _ _) (hd'.metric.2.2.2 _ _ _)
        _ ≤ (ENNReal.ofReal t + η / 2) + (η / 2 + ENNReal.ofReal (L - t)) := by
            rw [hd'.metric.2.2.1 (e i) Z]
            exact add_le_add (add_le_add b1 hi2.le) (add_le_add hi2.le b2)
        _ = (ENNReal.ofReal t + ENNReal.ofReal (L - t)) + (η / 2 + η / 2) := by ring
        _ = ENNReal.ofReal L + η := by
            rw [ENNReal.add_halves, ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2), add_sub_cancel]
    · refine le_iInf fun i => le_trans ?_ (hd'.metric.2.2.2 P (e i) Q)
      rw [← hr, ← hLL]
      exact internalDistance_anti d hVW _ _
  exact ⟨e1.trans e2.symm, by rw [e2]; exact ENNReal.ofReal_lt_top⟩

end
end CriticalFK.P1413
