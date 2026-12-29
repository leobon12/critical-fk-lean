import CriticalFK.P369Compactness
import CriticalFK.P369Cuts

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

lemma exists_small_cut_budget (B c δ : ℝ≥0) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ENNReal.ofReal (2 / (m : ℝ)) * B < (c : ℝ≥0∞) * δ := by
  have hpos : (0 : ℝ≥0∞) < (c : ℝ≥0∞) * δ := by positivity
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (2 * (B : ℝ) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 * (B : ℝ)))
  obtain ⟨m, hm, hsmall⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hpos))).exists
  refine ⟨m, hm, ?_⟩
  convert hsmall using 1
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma intrinsic_of_tendsto {Ω O W} {E : PassageData Ω O W}
    (hpos : E.PositiveUnits) (hE : E.WalkLaws) {ω : Ω} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (hmesh : VanishingEdgeMesh E ω)
    {c : ℝ≥0} (hc : 0 < c) (hl : LowerAt E d c ω)
    {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K V : Set O} {x y : O}
    (hp : Protected E ω r w K x y) (hV : IsOpen V) (hKV : K ⊆ V)
    {B : ℝ≥0} (hB : ∀ᶠ n in atTop, E.cost ω (r n) (w n) ≤ B)
    {L : ℝ≥0∞} (ht : Tendsto (fun n => E.cost ω (r n) (w n)) atTop (𝓝 L)) :
    (c : ℝ≥0∞) * P02.internalDistance d V x y ≤ L := by
  by_cases hxy : x = y
  · subst y
    simp [internalDistance_refl d hd (hKV hp.2.2.1)]
  have hedge := edges_tendsto_of_ne hE hmesh hp hxy
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  obtain ⟨A, hA, hKA, hAV, hAc⟩ := exists_open_between_and_isCompact_closure hp.2.1 hV hKV
  have hpA := protected_mono hp hAc (hKA.trans subset_closure)
  obtain ⟨δ, hδ, hlocal⟩ := compact_internal_radius d hd hAc hV hAV
  obtain ⟨m, hm, hsmall⟩ := exists_small_cut_budget B c δ hc hδ
  let a : ℕ → ℕ → ℕ := fun n i => cut m (E.edges ω (r n) (w n)) i
  obtain ⟨v, hv, s, hs, hsv⟩ := vertex_array_subsequence hE hp hA hKA subset_closure hAc
    (fun n (i : Fin (m + 1)) => a n i) (fun _ _ => cut_le _ _ _)
  let u : ℕ → O := fun i => v ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hu (i : ℕ) (hi : i ≤ m) :
      Tendsto (fun n => E.vertex ω (r (s n)) (w (s n)) (a (s n) i)) atTop (𝓝 (u i)) := by
    simpa only [u, min_eq_left hi] using hsv ⟨i, Nat.lt_succ_of_le hi⟩
  have hu0 : u 0 = x := by
    apply tendsto_nhds_unique (hu 0 (Nat.zero_le m))
    have hh := hp.2.2.2.2.2.1.comp hs.tendsto_atTop
    simpa only [Function.comp_def, a, cut_zero, (hE ω _ _ (hp.2.2.2.2.1 _)).1] using hh
  have hum : u m = y := by
    apply tendsto_nhds_unique (hu m le_rfl)
    have hh := hp.2.2.2.2.2.2.1.comp hs.tendsto_atTop
    simpa only [Function.comp_def, a, cut_last hm, (hE ω _ _ (hp.2.2.2.2.1 _)).2.1] using hh
  let f : ℕ → ℕ → ℝ≥0∞ := fun i n => E.cost ω (r (s n))
    (E.part (r (s n)) (w (s n)) (a (s n) i) (a (s n) (i + 1)))
  have hlow (i : ℕ) (hi : i < m) :
      (c : ℝ≥0∞) * d (u i, u (i + 1)) ≤ liminf (f i) atTop := by
    apply lowerAt_unbounded hl
    exact subwalk_protected hE (protected_subsequence hpA hs) (hv _) (hv _)
      (fun n => a (s n) i) (fun n => a (s n) (i + 1))
      (fun n => cut_mono _ _ (Nat.le_succ _)) (fun n => cut_le _ _ _)
      (hu i hi.le) (hu (i + 1) hi)
  have hbound (i : ℕ) : liminf (f i) atTop ≤ ENNReal.ofReal (2 / (m : ℝ)) * B := by
    refine (liminf_le_limsup (f := atTop) (u := f i)).trans ?_
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [hs.tendsto_atTop.eventually hB,
      hs.tendsto_atTop.eventually (hedge.eventually (eventually_ge_atTop m))] with n hn hmL
    exact (cost_cut_bound hE hpos (hp.2.2.2.2.1 (s n)) hm hmL i).trans
      (mul_le_mul_right hn _)
  have hdist (i : ℕ) (hi : i < m) :
      P02.internalDistance d V (u i) (u (i + 1)) = d (u i, u (i + 1)) := by
    apply hlocal (u i) (hv _) (u (i + 1))
    by_contra hn
    have hrev := mul_le_mul_right (not_lt.mp hn) (c : ℝ≥0∞)
    exact (not_lt_of_ge (hrev.trans (hlow i hi))) ((hbound i).trans_lt hsmall)
  calc
    (c : ℝ≥0∞) * P02.internalDistance d V x y
        ≤ (c : ℝ≥0∞) * ∑ i ∈ Finset.range m,
          P02.internalDistance d V (u i) (u (i + 1)) := by
      rw [← hu0, ← hum]
      exact mul_le_mul_right (internalDistance_chain d hd V m u (hAV (hv _))) _
    _ = ∑ i ∈ Finset.range m, (c : ℝ≥0∞) * d (u i, u (i + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => congrArg _ (hdist i (Finset.mem_range.mp hi)))
    _ ≤ ∑ i ∈ Finset.range m, liminf (f i) atTop :=
      Finset.sum_le_sum (fun i hi => hlow i (Finset.mem_range.mp hi))
    _ ≤ liminf (fun n => ∑ i ∈ Finset.range m, f i n) atTop := sum_liminf_le f m
    _ = L := by
      have he : (fun n => ∑ i ∈ Finset.range m, f i n) =
          (fun n => E.cost ω (r (s n)) (w (s n))) := by
        funext n
        exact cost_cuts_sum hE hpos (hp.2.2.2.2.1 (s n)) hm
      rw [he]
      exact (ht.comp hs.tendsto_atTop).liminf_eq

/-- Positive lower comparisons internalize on every open enlargement. -/
theorem U9_intrinsic_of : S17.U9_intrinsic := by
  intro Ω O W E hpos hE ω d hd hmesh c hc hl r w K V x y hp hV hKV B hB
  obtain ⟨s, hs, ht⟩ := liminf_subsequence (fun n => E.cost ω (r n) (w n))
  exact intrinsic_of_tendsto hpos hE.1 hd hmesh hc hl (protected_subsequence hp hs)
    hV hKV (hs.tendsto_atTop.eventually hB) ht

#print axioms U9_intrinsic_of
end CriticalFK.P369
