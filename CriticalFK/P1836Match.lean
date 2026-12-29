import CriticalFK.P1830Near

/-! P1836: one sample. In the chart of the marks the loops of the finite maps are matched with the loops of the label: every loop i of the
label has one partner e_j(i), the partners have the length of i in the unit B(n), and finite loops off the partners are small (`Matched`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830 ST3 S09

/-- The matching at the tolerance ε, in the chart of the marks; len is the length of the loops of the label. -/
def MatchAt (b : Bare) (Γ : LoopCollection) (len : Occurrence Γ → ℝ) (ε : ℝ) : Prop :=
  ∃ (A : Set (Loops b)) (B : Set (Occurrence Γ)) (f : A ≃ B),
    (∀ i : A, dist (ringAt b i) (occurrenceLoop (f i).val) ≤ ε ∧
      |(S03.bluePerimeter (ST1.representative b.2.1) i.val : ℝ) / S03.B (ST4.size b.1) - len (f i).val| ≤ ε ∧
      |(S03.redPerimeter (ST1.representative b.2.1) i.val : ℝ) / S03.B (ST4.size b.1) - len (f i).val| ≤ ε) ∧
    (∀ i, i ∉ A → (ringAt b i).diameter ≤ ε) ∧ ∀ j, j ∉ B → (occurrenceLoop j).diameter ≤ ε

/-- Convergence of the loops with their lengths to the loops of Γ. -/
def LoopsTo (b : ℕ → Bare) (Γ : LoopCollection) (len : Occurrence Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, MatchAt (b j) Γ len ε

/-- From the chart of the limit sphere to the chart of the marks. -/
theorem loopsTo_of {z : ℕ → PalmSample} {S : SphereMarked} (h : P539.Normalizes z S)
    (e' : Occurrence S.1.1.2 ≃ Occurrence (P513.normalized S.1).2)
    (he' : ∀ i, occurrenceLoop (e' i) = (occurrenceLoop i).map (S16.prescribedNormalization S.1.2)) :
    LoopsTo (fun j => bareOf (z j)) (P513.normalized S.1).2 fun i => intrinsicLength S.1.1.1 (occurrenceLoop (e'.symm i)) := by
  obtain ⟨H, -, -, -, ⟨η, hη, h4⟩, -, h6⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := P352.modulus (P539.frame_uniform h6) hε
  filter_upwards [hmod, h4 (min (δ / 2) ε) (lt_min (half_pos hδ) hε)] with n hn hn'
  obtain ⟨A, B, f, h5, h7, h8⟩ := hn'
  have hhalf : min (δ / 2) ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr (i : Loops (bareOf (z n))) : ringAt (bareOf (z n)) i = (loopOf (η n i)).map ((H n).symm.trans (P539.unif (z n))) :=
    P539.tour_moved (hη n i)
  refine ⟨A, e'.symm ⁻¹' B, f.trans (e'.symm.subtypeEquiv fun _ => Iff.rfl).symm, fun i => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h5 i
    change dist (ringAt (bareOf (z n)) i.val) (occurrenceLoop (e' (f i).val)) ≤ ε ∧
      |_ - intrinsicLength S.1.1.1 (occurrenceLoop (e'.symm (e' (f i).val)))| ≤ ε ∧
      |_ - intrinsicLength S.1.1.1 (occurrenceLoop (e'.symm (e' (f i).val)))| ≤ ε
    rw [Equiv.symm_apply_apply]
    refine ⟨?_, (a2.trans_le (min_le_right _ _)).le, (a3.trans_le (min_le_right _ _)).le⟩
    change dLoop _ _ ≤ ε
    rw [hr, he']
    exact P352.dLoop_map_le hε.le (fun x y hxy => (hn x y hxy).1) (a1.trans hhalf)
  · rw [hr]
    exact P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.1) ((h7 _ hi).trans_lt hhalf)
  · obtain ⟨j, rfl⟩ := e'.surjective j
    refine (congrArg Loop.diameter (he' j)).le.trans ?_
    refine P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.2) ((h8 j fun h => hj ?_).trans_lt hhalf)
    exact (congrArg (· ∈ B) (e'.symm_apply_apply j)).mpr h

variable {b : ℕ → Bare} {Γ : LoopCollection} {len : Occurrence Γ → ℝ}

theorem MatchAt.mono {b : Bare} {ε δ : ℝ} (h : MatchAt b Γ len ε) (hε : ε ≤ δ) : MatchAt b Γ len δ := by
  obtain ⟨A, B, f, h1, h2, h3⟩ := h
  exact ⟨A, B, f, fun i => ⟨(h1 i).1.trans hε, (h1 i).2.1.trans hε, (h1 i).2.2.trans hε⟩, fun i hi => (h2 i hi).trans hε,
    fun j hj => (h3 j hj).trans hε⟩

/-- One sequence of tolerances. -/
theorem LoopsTo.tolerances (h : LoopsTo b Γ len) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ j in atTop, MatchAt (b j) Γ len (ε j) := by
  let q (j n : ℕ) : Prop := MatchAt (b j) Γ len (1 / ((n : ℝ) + 1))
  let N (j : ℕ) : ℕ := Nat.findGreatest (q j) j
  have hN : Tendsto N atTop atTop := tendsto_atTop.2 fun n => by
    filter_upwards [h (1 / ((n : ℝ) + 1)) (by positivity), eventually_ge_atTop n] with j hj hn
    exact Nat.le_findGreatest hn hj
  refine ⟨fun j => 1 / ((N j : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hN, ?_⟩
  filter_upwards [h (1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)] with j hj
  exact Nat.findGreatest_spec (P := q j) (Nat.zero_le j) hj

/-- The partners of the loops of Γ in the finite maps. -/
structure Matched (b : ℕ → Bare) (Γ : LoopCollection) (len : Occurrence Γ → ℝ) (e : ∀ j, Occurrence Γ → Loops (b j)) : Prop where
  near : ∀ i, Tendsto (fun j => ringAt (b j) (e j i)) atTop (𝓝 (occurrenceLoop i))
  blue : ∀ i, Tendsto (fun j => (S03.bluePerimeter (ST1.representative (b j).2.1) (e j i) : ℝ) / S03.B (ST4.size (b j).1)) atTop (𝓝 (len i))
  red : ∀ i, Tendsto (fun j => (S03.redPerimeter (ST1.representative (b j).2.1) (e j i) : ℝ) / S03.B (ST4.size (b j).1)) atTop (𝓝 (len i))
  once : ∀ i k, i ≠ k → ∀ᶠ j in atTop, e j i ≠ e j k
  all : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ c : Loops (b j), δ < (ringAt (b j) c).diameter →
    ∃ i, δ / 2 < (occurrenceLoop i).diameter ∧ c = e j i

instance loops_nonempty (b : Bare) : Nonempty (Loops b) :=
  ⟨loopThrough b ((⟨0, by have := (ST4.size b.1).pos; omega⟩, false), false)⟩

/-- The partners at one tolerance. -/
theorem MatchAt.pick {b : Bare} {ε : ℝ} (h : MatchAt b Γ len ε) : ∃ g : Occurrence Γ → Loops b,
    (∀ i, ε < (occurrenceLoop i).diameter → dist (ringAt b (g i)) (occurrenceLoop i) ≤ ε ∧
      |(S03.bluePerimeter (ST1.representative b.2.1) (g i) : ℝ) / S03.B (ST4.size b.1) - len i| ≤ ε ∧
      |(S03.redPerimeter (ST1.representative b.2.1) (g i) : ℝ) / S03.B (ST4.size b.1) - len i| ≤ ε) ∧
    (∀ i k, ε < (occurrenceLoop i).diameter → ε < (occurrenceLoop k).diameter → g i = g k → i = k) ∧
    ∀ c, ε < (ringAt b c).diameter → ∃ i, dist (ringAt b c) (occurrenceLoop i) ≤ ε ∧ c = g i := by
  obtain ⟨A, B, f, h1, h2, h3⟩ := h
  let g (i : Occurrence Γ) : Loops b := if hi : i ∈ B then (f.symm ⟨i,hi⟩).val else Classical.arbitrary _
  have he (i) (hi : i ∈ B) : g i = (f.symm ⟨i,hi⟩).val := dite_eq_left hi
  have hB (i) (hi : ε < (occurrenceLoop i).diameter) : i ∈ B := by
    by_contra hn
    exact absurd (h3 i hn) (not_le.2 hi)
  refine ⟨g, fun i hi => ?_, fun i k hi hk h => ?_, fun c hc => ?_⟩
  · have := h1 (f.symm ⟨i,hB i hi⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [he i (hB i hi)]
    exact this
  · rw [he i (hB i hi), he k (hB k hk)] at h
    exact congrArg Subtype.val (f.symm.injective (Subtype.ext h))
  · have hA : c ∈ A := by
      by_contra hi
      exact absurd (h2 c hi) (not_le.2 hc)
    refine ⟨(f ⟨c,hA⟩).val, (h1 ⟨c,hA⟩).1, ?_⟩
    rw [he _ (f ⟨c,hA⟩).property]
    simp

theorem LoopsTo.matched (h : LoopsTo b Γ len) : ∃ e, Matched b Γ len e := by
  obtain ⟨ε, hε, hm⟩ := h.tolerances
  choose! e h1 h2 h3 using fun j (hj : MatchAt (b j) Γ len (ε j)) => hj.pick
  have hB (i : Occurrence Γ) : ∀ᶠ j in atTop, ε j < (occurrenceLoop i).diameter := hε.eventually (gt_mem_nhds i.val.1.property)
  have key (i) := (hm.and (hB i)).mono fun j a => h1 j a.1 i a.2
  refine ⟨e, fun i => ?_, fun i => ?_, fun i => ?_, fun i k hik => ?_, fun δ hδ => ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ((key i).mono fun _ h => h.1) hε)
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ((key i).mono fun _ h => h.2.1) hε)
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ((key i).mono fun _ h => h.2.2) hε)
  · filter_upwards [hm, hB i, hB k] with j a0 a1 a2 h
    exact hik (h2 j a0 i k a1 a2 h)
  · filter_upwards [hm, hε.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))] with j a1 a2 c hc
    obtain ⟨i, a3, a5⟩ := h3 j a1 c (by linarith)
    refine ⟨i, ?_, a5⟩
    have a4 := abs_le.1 (diameter_lipschitz (ringAt (b j) c) (occurrenceLoop i))
    change dLoop _ _ ≤ _ at a3
    linarith [a4.2]

/-- A finite loop near the loop i is the partner of i. -/
theorem Matched.unique {e : ∀ j, Occurrence Γ → Loops (b j)} (h : Matched b Γ len e) (hs : Function.Injective (occurrenceLoop (Γ := Γ))) (i : Occurrence Γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ c : Loops (b j), dist (ringAt (b j) c) (occurrenceLoop i) < η → c = e j i := by
  set d := (occurrenceLoop i).diameter with hd
  have hd0 : 0 < d := i.val.1.property
  have hF := finite_large_occurrences Γ (d / 4) (by positivity)
  set F := {k : Occurrence Γ | d / 4 < (occurrenceLoop k).diameter} with hFd
  -- the other large loops have a distance from the loop i
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ∈ F, k ≠ i → 2 * ρ ≤ dist (occurrenceLoop k) (occurrenceLoop i) := by
    have : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ k ∈ F, k ≠ i → 2 * ρ ≤ dist (occurrenceLoop k) (occurrenceLoop i) := by
      refine (hF.eventually_all).2 fun k _ => ?_
      by_cases hk : k = i
      · exact Eventually.of_forall fun _ h => absurd hk h
      · have h1 : 0 < dist (occurrenceLoop k) (occurrenceLoop i) := dist_pos.2 fun h => hk (hs h)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos h1))] with ρ hρ _
        have : ρ < _ := hρ
        linarith
    obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  refine ⟨min ρ (d / 4), lt_min hρ (by positivity), ?_⟩
  have hn : ∀ᶠ j in atTop, ∀ k ∈ F, dist (ringAt (b j) (e j k)) (occurrenceLoop k) < ρ :=
    (hF.eventually_all).2 fun k _ => (tendsto_iff_dist_tendsto_zero.1 (h.near k)).eventually (gt_mem_nhds hρ)
  filter_upwards [hn, h.all (d / 2) (by positivity)] with j a1 a2 c hc
  have a3 := abs_le.1 (diameter_lipschitz (ringAt (b j) c) (occurrenceLoop i))
  have a4 : dLoop (ringAt (b j) c) (occurrenceLoop i) < d / 4 := hc.trans_le (min_le_right _ _)
  rcases (lt_or_ge (d / 2) (ringAt (b j) c).diameter) with h5 | h5
  · obtain ⟨k, hk, rfl⟩ := a2 c h5
    have hkF : k ∈ F := by rw [hFd]; change d / 4 < _; linarith
    by_contra hki
    have hki' : k ≠ i := fun h => hki (h ▸ rfl)
    have b1 := hsep k hkF hki'
    have b2 := a1 k hkF
    have b3 := dist_triangle_left (occurrenceLoop k) (occurrenceLoop i) (ringAt (b j) (e j k))
    have b4 := hc.trans_le (min_le_left ρ (d / 4))
    linarith
  · linarith [a3.1]

/-- Sums over the large finite loops converge. -/
theorem Matched.sums {e : ∀ j, Occurrence Γ → Loops (b j)} (h : Matched b Γ len e) {Φ : ∀ j, Loops (b j) → ℝ} {φ : Occurrence Γ → ℝ}
    (hΦ : ∀ i, Tendsto (fun j => Φ j (e j i)) atTop (𝓝 (φ i))) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ j c, (ringAt (b j) c).diameter ≤ δ → Φ j c = 0) (h0' : ∀ i, (occurrenceLoop i).diameter ≤ δ / 2 → φ i = 0) :
    Tendsto (fun j => ∑ c, Φ j c) atTop (𝓝 (∑' i, φ i)) := by
  have hF := finite_large_occurrences Γ (δ / 2) (by positivity)
  have e1 : ∑' i, φ i = ∑ i ∈ hF.toFinset, φ i := tsum_eq_sum fun i hi => h0' i (by
    rw [Set.Finite.mem_toFinset] at hi; exact not_lt.1 hi)
  rw [e1]
  refine (tendsto_finsetSum hF.toFinset fun i _ => hΦ i).congr' ?_
  have hinj : ∀ᶠ j in atTop, ∀ i ∈ hF.toFinset, ∀ k ∈ hF.toFinset, i ≠ k → e j i ≠ e j k :=
    (hF.toFinset.eventually_all).2 fun i _ => (hF.toFinset.eventually_all).2 fun k _ => by
      by_cases hik : i = k
      · exact Eventually.of_forall fun _ h => absurd hik h
      · exact (h.once i k hik).mono fun _ h _ => h
  filter_upwards [hinj, h.all δ hδ] with j a1 a2
  have a3 : InjOn (e j) hF.toFinset := fun i hi k hk hik => by
    by_contra hne; exact a1 i hi k hk hne hik
  rw [← Finset.sum_image (f := Φ j) (g := e j) a3]
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => h0 j c ?_
  by_contra hd
  obtain ⟨i, hi, rfl⟩ := a2 c (not_le.1 hd)
  exact hc (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hi))

end CriticalFK.P1836
