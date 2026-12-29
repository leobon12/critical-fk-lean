import CriticalFK.P1839Main

/-! P1839: the most even loop of the label is unique, the most even loops of the maps converge to it, and the number in the label
tells its blue side (`main_settled`). The proof follows `P1828.main_converges`; the colour comes from the limit of `mainBlue`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1839
open I01 P704 P1830 ST3 S09 P539
open P1828 (Chosen Loops Map even even_near even_flip retarget retarget_mass)

variable {b : ℕ → Bare} {v : Label}
  {c : ∀ j, Occurrence (asSphere v).1.1.2 → Loops (pal (b j))}

theorem sum_sides (hv : Fine v) (k : Occurrence v.1.1.2) (s : Bool) :
    sideOf v (occurrenceLoop k) s = 1 - sideOf v (occurrenceLoop k) (!s) := by
  have := congrArg ENNReal.toReal (P705.sides_sum (ν := (v.1.1.1.2 : Measure ST3.Sphere)) (hv.good.disjoint.1 k) (hv.good.planar k)
    (hv.good.null k) s)
  rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this

theorem even_side (hv : Fine v) (k : Occurrence v.1.1.2) (s : Bool) :
    even (sideOf v (occurrenceLoop k) s) = even (sideOf v (occurrenceLoop k) false) := by
  cases s
  · rfl
  · rw [sum_sides hv k true, even_flip]; rfl

theorem side_ne (hv : Fine v) (k : Occurrence v.1.1.2) : sideOf v (occurrenceLoop k) false ≠ sideOf v (occurrenceLoop k) true := fun h =>
  hv.half k ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)

theorem loop_inj (hv : Fine v) {k l : Occurrence v.1.1.2} (e : occurrenceLoop k = occurrenceLoop l) : k = l := by
  by_contra hn
  have := hv.good.disjoint.2 k l hn
  rw [e, disjoint_self] at this
  exact (P170.trace_nonempty _).ne_empty this

theorem even_inj (hv : Fine v) {k l : Occurrence v.1.1.2}
    (e : even (sideOf v (occurrenceLoop k) false) = even (sideOf v (occurrenceLoop l) false)) : k = l := by
  have same (s s') (h : sideOf v (occurrenceLoop k) s = sideOf v (occurrenceLoop l) s') : k = l := by
    have key (t) (h : sideOf v (occurrenceLoop k) false = sideOf v (occurrenceLoop l) t) : k = l :=
      loop_inj hv (hv.apart k l t ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h))
    cases s
    · exact key s' h
    · refine key (!s') ?_
      rw [sum_sides hv k false, sum_sides hv l (!s'), Bool.not_not, Bool.not_false, h]
  have pick (k : Occurrence v.1.1.2) : ∃ s, even (sideOf v (occurrenceLoop k) false) = sideOf v (occurrenceLoop k) s := by
    rcases min_choice (sideOf v (occurrenceLoop k) false) (1 - sideOf v (occurrenceLoop k) false) with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, h1.trans (sum_sides hv k true).symm⟩
  obtain ⟨s, h1⟩ := pick k
  obtain ⟨s', h2⟩ := pick l
  exact same s s' (h1.symm.trans (e.trans h2))

theorem even_pos (hv : Fine v) (k : Occurrence v.1.1.2) : 0 < even (sideOf v (occurrenceLoop k) false) := by
  have h1 (s) : 0 < sideOf v (occurrenceLoop k) s := ENNReal.toReal_pos (hv.pos k s).ne' (measure_ne_top _ _)
  exact lt_min (h1 false) (by have := sum_sides hv k true; rw [Bool.not_true] at this; rw [← this]; exact h1 true)

/-- **The most even loop**, and its blue side. -/
theorem main_settled (h : Nears b v) (hv : Fine v)
    (hc : Chosen (fun j => pal (b j)) (asSphere v) (fun j => chart (b j)) (fun j => tour (b j)) c) (i : Occurrence v.1.1.2) :
    ∃ (m : Occurrence v.1.1.2) (s : Bool),
      (∀ k : Occurrence v.1.1.2, k ≠ m → even (sideOf v (occurrenceLoop k) false) < even (sideOf v (occurrenceLoop m) false)) ∧
      sideOf v (occurrenceLoop m) s = v.2 ∧
      ∀ᶠ j in atTop, chart (b j) '' S03.blueSide (Map (pal (b j))) (c j m) = S08.sideDomain (loopOf (tour (b j) (c j m))) s := by
  have hw := weakly h
  have hfin := finite_large_occurrences v.1.1.2
  have hp (n) : IsProbabilityMeasure (placedArea (markOf (pal (b n))).1 (chart (b n))) := P191.placed_probability _ _
  let E : Occurrence v.1.1.2 → ℝ := fun k => even (sideOf v (occurrenceLoop k) false)
  let A : ∀ j, Loops (pal (b j)) → ℝ := fun j L => S03.blueArea (Map (pal (b j))) L
  have near (k) : Tendsto (fun j => even (A j (c j k))) atTop (𝓝 (E k)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [P705.blue_near (z := fun j => retarget (pal (b j)) (c j k)) (H := fun j => chart (b j)) hw (hc.simple k)
      (hc.plane k) (hv.good.null k) (fun j => (hc.tour j _).runs) (hc.conv k) hδ] with j ⟨s, hs⟩
    rw [retarget_mass] at hs
    rw [Real.dist_eq]
    change |_ - even _| < δ
    rw [← even_side hv k s]
    exact (even_near _ _).trans_lt hs
  set δ := E i / 2 with hδ
  have hδ0 : 0 < δ := half_pos (even_pos hv i)
  obtain ⟨ε, hε, large⟩ : ∃ ε > 0, ∀ᶠ j in atTop, ∀ L, δ < even (A j L) → ε < (loopOf (tour (b j) L)).diameter := by
    have ex (j) : ∃ K : Loops (pal (b j)), (δ < even (A j (c j i)) → δ < even (A j K)) ∧
        ∀ L, δ < even (A j L) → (loopOf (tour (b j) K)).diameter ≤ (loopOf (tour (b j) L)).diameter := by
      by_cases hne : ∃ L, δ < even (A j L)
      · obtain ⟨K, hK, hmin⟩ := (toFinite {L | δ < even (A j L)}).exists_minimalFor (fun L => (loopOf (tour (b j) L)).diameter) _ hne
        exact ⟨K, fun _ => hK, fun L hL => (le_total _ _).elim id fun h1 => hmin hL h1⟩
      · exact ⟨c j i, id, fun L hL => (hne ⟨L, hL⟩).elim⟩
    choose K hK hmin using ex
    obtain ⟨ε, hε, h1⟩ := P705.central_large (z := fun j => retarget (pal (b j)) (K j)) (H := fun j => chart (b j)) hw hv.atoms hδ0 (by
      filter_upwards [(near i).eventually (lt_mem_nhds (half_lt_self (even_pos hv i)))] with j hj
      rw [retarget_mass]
      have h2 := hK j hj
      exact ⟨h2.trans_le (min_le_left _ _), by linarith [h2.trans_le (min_le_right _ _)]⟩)
    exact ⟨ε, hε, h1.mono fun j hj L hL => (hj _ (hc.tour j _).runs).trans_le (hmin j L hL)⟩
  let F := insert i (hfin (ε / 2) (half_pos hε)).toFinset
  -- loops of the label off F are not even
  have off (k) (hk : k ∉ F) : E k ≤ δ := by
    by_contra hn
    have h1 : ∀ᶠ j in atTop, ε < (loopOf (tour (b j) (c j k))).diameter := by
      filter_upwards [large, (near k).eventually (lt_mem_nhds (not_le.1 hn))] with j h1 h2 using h1 _ h2
    have h2 : ε ≤ (occurrenceLoop k).diameter := by
      refine le_of_forall_pos_lt_add fun r hr => ?_
      obtain ⟨j, h3, h4⟩ := (h1.and ((hc.conv k).eventually (Metric.ball_mem_nhds _ (half_pos hr)))).exists
      have := (abs_lt.1 (P1828.diam_near _ _ h4)).2
      change _ - (occurrenceLoop k).diameter < _ at this
      linarith
    exact hk (Finset.mem_insert_of_mem ((hfin _ (half_pos hε)).mem_toFinset.2 (show ε / 2 < _ by linarith)))
  obtain ⟨m, hmF, hmax⟩ := F.exists_max_image E ⟨i, by simp [F]⟩
  have hEm : δ < E m := (half_lt_self (even_pos hv i)).trans_le (hmax i (by simp [F]))
  have top (k) (hk : k ≠ m) : E k < E m := by
    by_cases hkF : k ∈ F
    · exact (hmax k hkF).lt_of_ne fun e => hk (even_inj hv e)
    · exact (off k hkF).trans_lt hEm
  have strict : ∀ᶠ j in atTop, ∀ k ∈ F, k ≠ m → even (A j (c j k)) < even (A j (c j m)) :=
    (Finset.eventually_all _).2 fun k hk => by
      by_cases hkm : k = m
      · exact Eventually.of_forall fun _ h1 => (h1 hkm).elim
      · exact ((near k).eventually_lt (near m) (top k hkm)).mono fun _ h1 _ => h1
  have main : ∀ᶠ j in atTop, mainBlue (b j) = A j (c j m) := by
    filter_upwards [strict, large, hc.large ε hε, (near m).eventually (lt_mem_nhds hEm)] with j h1 h2 h3 h4
    refine P1828.main_eq (b j) (c j m) fun L hL => ?_
    change even (A j L) < even (A j (c j m))
    by_cases h5 : δ < even (A j L)
    · obtain ⟨k, hk, rfl⟩ := h3 L (h2 L h5)
      exact h1 k (Finset.mem_insert_of_mem ((hfin _ (half_pos hε)).mem_toFinset.2 hk)) fun e => hL (by rw [e])
    · exact (not_lt.1 h5).trans_lt h4
  -- the number tells the side
  let f : Bool → ℕ → ℝ := fun s j => (placedArea (markOf (pal (b j))).1 (chart (b j)) (S08.sideDomain (loopOf (tour (b j) (c j m))) s)).toReal
  have hf (s) : Tendsto (f s) atTop (𝓝 (sideOf v (occurrenceLoop m) s)) :=
    P191.side_areas hw (fun j => ⟨_, rfl, (hc.tour j (c j m)).1⟩) (hc.simple m) (hc.plane m) (hv.good.null m) (hc.conv m) s
  have hA : Tendsto (fun j => A j (c j m)) atTop (𝓝 v.2) := h.main.congr' main
  have hs : ∀ᶠ j in atTop, ∃ s, chart (b j) '' S03.blueSide (Map (pal (b j))) (c j m) = S08.sideDomain (loopOf (tour (b j) (c j m))) s ∧
      A j (c j m) = f s j := by
    filter_upwards [hc.sides m] with j ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    change _ = (placedArea _ _ _).toReal
    rw [← hs]
    exact (congrArg ENNReal.toReal (P191.placed_apply _ (chart (b j)) _)).symm
  have far (s) (hs : sideOf v (occurrenceLoop m) s ≠ v.2) : ∀ᶠ j in atTop, A j (c j m) ≠ f s j :=
    (hA.sub (hf s)).eventually_ne (sub_ne_zero.2 hs.symm) |>.mono fun j h => sub_ne_zero.1 h
  obtain ⟨s, hs1⟩ : ∃ s, sideOf v (occurrenceLoop m) s = v.2 := by
    by_contra hn
    push Not at hn
    obtain ⟨j, ⟨s, -, h1⟩, h2, h3⟩ := (hs.and ((far false (hn _)).and (far true (hn _)))).exists
    cases s
    · exact h2 h1
    · exact h3 h1
  refine ⟨m, s, top, hs1, ?_⟩
  have hs2 : sideOf v (occurrenceLoop m) (!s) ≠ v.2 := by
    rw [← hs1]
    cases s
    · exact (side_ne hv m).symm
    · exact side_ne hv m
  filter_upwards [hs, far _ hs2] with j ⟨t, h1, h2⟩ h3
  have : t = s := by
    by_contra hn
    have : t = !s := by cases t <;> cases s <;> simp_all
    exact h3 (this ▸ h2)
  exact this ▸ h1

end CriticalFK.P1839
