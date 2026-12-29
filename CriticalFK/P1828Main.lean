import CriticalFK.P1828Colour
import CriticalFK.P704Bare

/-! P1828: the blue area of the most even loop converges (`main_converges`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 ST3 S09 P539

/-- The smaller side. -/
def even (t : ℝ) : ℝ := min t (1 - t)

theorem even_near (s t : ℝ) : |even s - even t| ≤ |s - t| := by
  unfold even
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
  rw [show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]

theorem even_flip (t : ℝ) : even (1 - t) = even t := by
  unfold even; rw [sub_sub_cancel, min_comm]

theorem main_eq (b : P704.Bare) (L : ST1.Interface (ST1.representative b.2.1).1.val (ST1.representative b.2.1).2)
    (h : ∀ L', L' ≠ L → even (S03.blueArea _ L') < even (S03.blueArea _ L)) : P704.mainBlue b = S03.blueArea _ L := by
  refine (congrArg sInf ?_).trans (csInf_singleton _)
  ext a
  constructor
  · rintro ⟨K, rfl, hK⟩
    by_contra hn
    have hKL : K ≠ L := fun e => hn (by rw [e]; rfl)
    exact absurd (h K hKL) (not_lt.2 (hK L))
  · rintro rfl
    refine ⟨L, rfl, fun K => ?_⟩
    by_cases hK : K = L
    · rw [hK]
    · exact (h K hK).le

variable {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

theorem occurrence_pos (k : Occurrence S.1.1.2) : 0 < (occurrenceLoop k).diameter := k.val.1.property

/-- The approximations of the limit loops, from the comparison. -/
theorem chosen_of (hF : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H) (hG : P705.GoodSample S.1) (hD : S.1.1.2.IsSimpleDisjoint) :
    ∃ η c, Chosen z S H η c := by
  obtain ⟨η, hη, hm⟩ := hF
  have hinj : Function.Injective (occurrenceLoop : Occurrence S.1.1.2 → Loop) := fun k l e => by
    by_contra hn
    have := hD.2 k l hn
    rw [e, disjoint_self] at this
    exact (P170.trace_nonempty _).ne_empty this
  have : ∀ n, Nonempty (Loops (z n)) := fun n => ⟨(markedLoop (z n)).loop⟩
  have hM : Matched (I := fun j => Loops (z j)) (fun j L => loopOf (η j L)) (occurrenceLoop : Occurrence S.1.1.2 → Loop) :=
    fun ε hε => (hm ε hε).mono fun j ⟨A, B, e, h1, h2, h3⟩ => ⟨A, B, e, fun i => (h1 i).1, h2, h3⟩
  obtain ⟨c, hc, hl⟩ := picks hM (fun k => occurrence_pos k) hinj (finite_large_occurrences S.1.1.2)
  exact ⟨η, c, ⟨fun j L => hη j L, hc, hl, hD.1, fun k => (hG.2 k).2.1, hD.2⟩⟩

/-- **The most even loop**: one loop of the limit is the most even one, and its blue side converges. -/
theorem main_converges (hw : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST3.Sphere))
    (hF : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H)
    (hm : Tendsto (fun j => H j ((z j).2.1.1.2.val 0)) atTop (𝓝 (S.1.2 0)))
    (hc : ∃ ζ : ℕ → ParametrizedLoop, (∀ j, P705.Runs (z j) (H j) (ζ j)) ∧
      Tendsto (fun j => dLoop (loopOf (ζ j)) S.2.1) atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, (P705.FirstBlue (z j) ↔ markBlue S)) (hG : P705.GoodMarked S) (hD : S.1.1.2.IsSimpleDisjoint)
    (hA : P705.AreasDistinct S.1) (ha : ∀ x, (S.1.1.1.2 : Measure ST3.Sphere) {x} = 0) :
    ∃ V, Tendsto (fun j => P704.mainBlue (P704.bareOf (z j))) atTop (𝓝 V) := by
  obtain ⟨hs, ⟨i, hi⟩, hf⟩ := hG
  obtain ⟨η, c, h⟩ := chosen_of hF hs hD
  obtain ⟨ζ, hζ, hl⟩ := hc
  set ν : Measure ST3.Sphere := (S.1.1.1.2 : Measure ST3.Sphere)
  have hfin := finite_large_occurrences S.1.1.2
  have hp (n) : IsProbabilityMeasure (placedArea (markOf (z n)).1 (H n)) := P191.placed_probability _ _
  let a : Occurrence S.1.1.2 → Bool → ℝ := fun k b => (ν (S08.sideDomain (occurrenceLoop k) b)).toReal
  have hsum (k b) : ν (S08.sideDomain (occurrenceLoop k) b) = 1 - ν (S08.sideDomain (occurrenceLoop k) (!b)) :=
    P705.sides_sum (h.simple k) (h.plane k) (hf k).1 b
  have hsum' (k b) : a k b = 1 - a k (!b) := by
    have := congrArg ENNReal.toReal (hsum k b)
    rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
  let E : Occurrence S.1.1.2 → ℝ := fun k => even (a k false)
  have hE (k b) : even (a k b) = E k := by
    cases b
    · rfl
    · rw [hsum' k true, even_flip]; rfl
  have hE0 (k) : 0 < E k := by
    have h1 (b) : 0 < a k b := ENNReal.toReal_pos ((hf k).2.1 b).ne' (measure_ne_top _ _)
    exact lt_min (h1 false) (by have := hsum' k true; rw [Bool.not_true] at this; rw [← this]; exact h1 true)
  -- the areas tell the loops
  have same (k l b b') (e : a k b = a l b') : k = l := by
    have h3 : ν (S08.sideDomain (occurrenceLoop k) b) = ν (S08.sideDomain (occurrenceLoop l) b') :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
    by_contra hn
    refine h.inj hn ?_
    cases b
    · exact hA k l b' h3
    · refine hA k l (!b') ?_
      change ν _ = ν _
      rw [hsum k false, hsum l (!b'), Bool.not_not]
      exact congrArg (1 - ·) h3
  have hEinj (k l) (e : E k = E l) : k = l := by
    have pick (k) : ∃ b, E k = a k b := by
      rcases min_choice (a k false) (1 - a k false) with h1 | h1
      · exact ⟨false, h1⟩
      · exact ⟨true, h1.trans (hsum' k true).symm⟩
    obtain ⟨b, h1⟩ := pick k
    obtain ⟨b', h2⟩ := pick l
    exact same k l b b' (h1.symm.trans (e.trans h2))
  let A : ∀ j, Loops (z j) → ℝ := fun j L => S03.blueArea (Map (z j)) L
  have near (k) : Tendsto (fun j => even (A j (c j k))) atTop (𝓝 (E k)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [P705.blue_near (z := fun j => retarget (z j) (c j k)) (H := H) hw (h.simple k) (h.plane k) (hf k).1
      (fun j => (h.tour j _).runs) (h.conv k) hδ] with j ⟨b, hb⟩
    rw [retarget_mass] at hb
    rw [Real.dist_eq, ← hE k b]
    exact (even_near _ _).trans_lt hb
  -- even loops are large
  set δ := E i / 2 with hδ
  have hδ0 : 0 < δ := half_pos (hE0 i)
  obtain ⟨ε, hε, large⟩ : ∃ ε > 0, ∀ᶠ j in atTop, ∀ L, δ < even (A j L) → ε < (loopOf (η j L)).diameter := by
    have ex (j) : ∃ K : Loops (z j), (δ < even (A j (c j i)) → δ < even (A j K)) ∧
        ∀ L, δ < even (A j L) → (loopOf (η j K)).diameter ≤ (loopOf (η j L)).diameter := by
      by_cases hne : ∃ L, δ < even (A j L)
      · obtain ⟨K, hK, hmin⟩ := (toFinite {L | δ < even (A j L)}).exists_minimalFor (fun L => (loopOf (η j L)).diameter) _ hne
        exact ⟨K, fun _ => hK, fun L hL => (le_total _ _).elim id fun h1 => hmin hL h1⟩
      · exact ⟨c j i, id, fun L hL => (hne ⟨L, hL⟩).elim⟩
    choose K hK hmin using ex
    obtain ⟨ε, hε, h1⟩ := P705.central_large (z := fun j => retarget (z j) (K j)) (H := H) hw ha hδ0 (by
      filter_upwards [(near i).eventually (lt_mem_nhds (half_lt_self (hE0 i)))] with j hj
      rw [retarget_mass]
      have h2 := hK j hj
      exact ⟨h2.trans_le (min_le_left _ _), by linarith [h2.trans_le (min_le_right _ _)]⟩)
    exact ⟨ε, hε, h1.mono fun j hj L hL => (hj _ (h.tour j _).runs).trans_le (hmin j L hL)⟩
  let F := insert i (hfin (ε / 2) (half_pos hε)).toFinset
  obtain ⟨m, hmF, hmax⟩ := F.exists_max_image E ⟨i, by simp [F]⟩
  have strict : ∀ᶠ j in atTop, ∀ k ∈ F, k ≠ m → even (A j (c j k)) < even (A j (c j m)) :=
    (Finset.eventually_all _).2 fun k hk => by
      by_cases hkm : k = m
      · exact Eventually.of_forall fun _ h1 => (h1 hkm).elim
      · have : E k < E m := (hmax k hk).lt_of_ne fun e => hkm (hEinj _ _ e)
        exact ((near k).eventually_lt (near m) this).mono fun _ h1 _ => h1
  have hEm : δ < E m := (half_lt_self (hE0 i)).trans_le (hmax i (by simp [F]))
  have main : ∀ᶠ j in atTop, P704.mainBlue (P704.bareOf (z j)) = A j (c j m) := by
    filter_upwards [strict, large, h.large ε hε, (near m).eventually (lt_mem_nhds hEm)] with j h1 h2 h3 h4
    refine main_eq (P704.bareOf (z j)) (c j m) fun L hL => ?_
    change even (A j L) < even (A j (c j m))
    by_cases h5 : δ < even (A j L)
    · obtain ⟨k, hk, rfl⟩ := h3 L (h2 L h5)
      exact h1 k (Finset.mem_insert_of_mem ((hfin _ (half_pos hε)).mem_toFinset.2 hk)) fun e => hL (by rw [e])
    · exact (not_lt.1 h5).trans_lt h4
  -- the central loop and its colour
  have central : ∀ᶠ j in atTop, (markedLoop (z j)).loop = c j i := by
    have e (j) : loopOf (η j (markedLoop (z j)).loop) = loopOf (ζ j) :=
      P192.loopOf_eq_of_range (h.tour j _).1 (hζ j).1 ((h.tour j _).2.trans (hζ j).2.symm)
    have hl' : Tendsto (fun j => loopOf (ζ j)) atTop (𝓝 (occurrenceLoop i)) := tendsto_iff_dist_tendsto_zero.2 (by rw [hi]; exact hl)
    have d0 := occurrence_pos i
    have hG' := hfin ((occurrenceLoop i).diameter / 2 / 2) (by positivity)
    have h1 : ∀ᶠ j in atTop, ∀ k ∈ hG'.toFinset, k ≠ i → loopOf (ζ j) ≠ loopOf (η j (c j k)) :=
      (Finset.eventually_all _).2 fun k _ => by
        by_cases hki : k = i
        · exact Eventually.of_forall fun _ h1 => (h1 hki).elim
        · exact (hl'.prodMk_nhds (h.conv k)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
            (show (occurrenceLoop i, occurrenceLoop k) ∈ (diagonal Loop)ᶜ from h.inj (Ne.symm hki))) |>.mono fun j h1 _ => h1
    filter_upwards [h1, h.large _ (half_pos d0), hl'.eventually (Metric.ball_mem_nhds _ (show 0 < (occurrenceLoop i).diameter / 4 by positivity))]
      with j h1 h2 h3
    have h4 := (abs_lt.1 (diam_near _ _ h3)).1
    obtain ⟨k, hk, h5⟩ := h2 (markedLoop (z j)).loop (by rw [e]; linarith)
    by_cases hki : k = i
    · rw [h5, hki]
    · exact (h1 k (hG'.mem_toFinset.2 hk) hki (by rw [← e, h5])).elim
  obtain ⟨s, hs'⟩ := side_exists (h.simple i) (h.plane i) (hs.2 i).2.2.1
  obtain ⟨b, hb'⟩ : ∃ b, ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i) = S08.sideDomain (loopOf (η j (c j i))) b := by
    refine settle (fun j => ⟨_, rfl, (h.tour j _).1⟩) (h.finite_plane i) (h.sides i) (h.point i hm hs') (R := markBlue S) ?_
    filter_upwards [hb, central] with j h1 h2
    refine (moved (H j) (c j i) _).trans (Iff.trans ?_ h1)
    exact iff_of_eq (congrArg (fun K => (z j).2.1.1.2.val 0 ∈ S03.blueSide (Map (z j)) K) h2.symm)
  obtain ⟨b₁, h₁⟩ := h.colour_settled hfin occurrence_pos hb' m
  refine ⟨a m b₁, (P191.side_areas hw (fun j => ⟨_, rfl, (h.tour j (c j m)).1⟩) (h.simple m) (h.plane m) (hf m).1 (h.conv m) b₁).congr' ?_⟩
  filter_upwards [main, h₁] with j h1 h2
  rw [h1, ← h2]
  exact congrArg ENNReal.toReal (P191.placed_apply _ (H j) _)

end CriticalFK.P1828
#print axioms CriticalFK.P1828.main_converges
