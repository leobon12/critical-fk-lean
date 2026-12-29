import CriticalFK.P704Main
import CriticalFK.P705Match
import CriticalFK.P1434Flags

/-! P1826, second part: the colour number `mainLimit` is 0, 1 or the area of one side of one loop of the limit sphere. So, given state
and loops, it has only countably many values. Nothing about the most even loop is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1826
open I01 ST3 P704 S09

/-- Zero, one, and the areas of all sides of all loops. -/
def sideValues (a : ST2.State × LoopCollection) : Set ℝ :=
  {0,1} ∪ {r | ∃ i : Occurrence a.2, ∃ b, r = S08.sideArea (a.1,occurrenceLoop i,b)}

theorem sideValues_countable (a : ST2.State × LoopCollection) : (sideValues a).Countable := by
  have := occurrence_countable a.2
  refine (toFinite _).countable.union ?_
  have e : {r | ∃ i : Occurrence a.2, ∃ b, r = S08.sideArea (a.1,occurrenceLoop i,b)} =
      range fun p : Occurrence a.2 × Bool => S08.sideArea (a.1,occurrenceLoop p.1,p.2) := by
    ext r
    simp only [mem_ofPred_eq, mem_range, Prod.exists]
    exact exists_congr fun i => exists_congr fun b => eq_comm
  rw [e]
  exact countable_range _

theorem blueArea_mem {n : ℕ+} (M : ST1.Decorated n) (L : ST1.Interface M.1.val M.2) : S03.blueArea M L ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (ST1.area M.1.val) := (P266.FiniteMeasureFacts_holds.1 _ M.1).1
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

/-- `mainBlue` is 0 or the blue area of some loop. -/
theorem mainBlue_cases (b : Bare) : mainBlue b = 0 ∨
    ∃ L : ST1.Interface (ST1.representative b.2.1).1.val (ST1.representative b.2.1).2,
      mainBlue b = S03.blueArea (ST1.representative b.2.1) L := by
  let M := ST1.representative b.2.1
  let A : Set ℝ := {a | ∃ L : ST1.Interface M.1.val M.2, a = S03.blueArea M L ∧
    ∀ L' : ST1.Interface M.1.val M.2, min (S03.blueArea M L') (1 - S03.blueArea M L') ≤ min a (1 - a)}
  have e : mainBlue b = sInf A := rfl
  rcases A.eq_empty_or_nonempty with h | h
  · left; rw [e, h, Real.sInf_empty]
  · right
    have hf : A.Finite := (finite_range fun L => S03.blueArea M L).subset fun a ⟨L, h, _⟩ => ⟨L, h.symm⟩
    obtain ⟨L, h1, -⟩ := h.csInf_mem hf
    exact ⟨L, e.trans h1⟩

theorem mainBlue_mem (b : Bare) : mainBlue b ∈ Icc (0 : ℝ) 1 := by
  rcases mainBlue_cases b with h | ⟨L, h⟩
  · rw [h]; simp
  · rw [h]; exact blueArea_mem _ _

/-- The blue side of a loop, seen in a placement, is one of the two sides. -/
theorem blue_as_side (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) (L : SourceLoop x) {η : ParametrizedLoop}
    (hj : Function.Injective η) (hr : range η = H '' ST1.interfaceTrace (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2 L)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf η).trace) :
    ∃ c, S03.blueArea (ST1.representative x.2.1) L = (placedArea x H (S08.sideDomain (loopOf η) c)).toReal := by
  have T := P495.sideDomains_twoSides ⟨η, rfl, hj⟩ hi
  set M := ST1.representative x.2.1
  have hx : ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0) ∈ (ST1.interfaceTrace M.1.val M.2 L)ᶜ := P539.corner_off M L _
  have hT : (loopOf η).trace = H '' ST1.interfaceTrace M.1.val M.2 L := (trace_loopOf η).trans hr
  have h3 : H '' S03.blueSide M L = connectedComponentIn (loopOf η).traceᶜ
      (H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0))) :=
    (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T
      (H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0))))
        ((image_compl_eq H.bijective).trans (congrArg compl hT.symm)))
  have h4 : H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0)) ∉ (loopOf η).trace := by
    rw [hT]; exact fun h5 => hx ((H.injective.mem_set_image).1 h5)
  have h6 : S03.blueArea M L = (placedArea x H (H '' S03.blueSide M L)).toReal :=
    congrArg ENNReal.toReal (P191.placed_apply x H _).symm
  rcases T.union.ge h4 with h | h
  · exact ⟨false, by rw [h6, h3, T.compA h]⟩
  · exact ⟨true, by rw [h6, h3, T.symm.compA h]⟩

/-- A bounded sequence comes near its upper limit again and again. -/
theorem near_limsup {u : ℕ → ℝ} (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ j in atTop, |u j - limsup u atTop| < δ := by
  have ha : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, fun j => (hu j).2⟩
  have hb : IsCoboundedUnder (· ≤ ·) atTop u := (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun j => (hu j).1⟩).isCoboundedUnder_le
  have h1 : ∀ᶠ j in atTop, u j < limsup u atTop + δ := eventually_lt_of_limsup_lt (by linarith) ha
  have h2 : ∃ᶠ j in atTop, limsup u atTop - δ < u j := frequently_lt_of_lt_limsup hb (by linarith)
  exact (h2.and_eventually h1).mono fun j h => abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- If a number comes near blue areas again and again, it is one of the side values of the limit. -/
theorem value_of_near {x : ℕ → FiniteSample} {y : SphereSample} {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere}
    (hw : FiniteWeakly (fun n => placedArea (x n) (H n)) (y.1.1.2 : Measure ST3.Sphere)) (hl : FullLoopComparison x y H)
    (ha : ∀ z, (y.1.1.2 : Measure ST3.Sphere) {z} = 0)
    (hg : ∀ i : Occurrence y.1.2, (occurrenceLoop i).IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
      (y.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0)
    {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
    (h : ∀ δ > 0, ∃ᶠ n in atTop, ∃ L, |S03.blueArea (ST1.representative (x n).2.1) L - l| < δ) : l ∈ sideValues y.1 := by
  obtain ⟨η, hη, hm⟩ := hl
  let ε := min l (1 - l) / 2
  have hε : 0 < ε := half_pos (lt_min h0 (by linarith))
  have e1 : ε ≤ l / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have e2 : ε ≤ (1 - l) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨d, hd, hs⟩ := P1436.small_sets hw ha hε
  let F : Set (Occurrence y.1.2) := {i | d / 2 < (occurrenceLoop i).diameter}
  have hF : F.Finite := finite_large_occurrences _ _ (half_pos hd)
  have step : ∀ m : ℕ, ∃ᶠ n in atTop, ∃ L, ∃ i ∈ F, |S03.blueArea (ST1.representative (x n).2.1) L - l| < 1 / ((m : ℝ) + 1) ∧
      dist (loopOf (η n L)) (occurrenceLoop i) < 1 / ((m : ℝ) + 1) := by
    intro m
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    let t := min (1 / ((m : ℝ) + 1)) (d / 4)
    have ht : 0 < t := lt_min hp (by linarith)
    refine ((h (min (1 / ((m : ℝ) + 1)) ε) (lt_min hp hε)).and_eventually (hs.and (hm t ht))).mono ?_
    rintro n ⟨⟨L, hL⟩, hsm, A, B, e, hAB, hA, -⟩
    have hL1 := hL.trans_le (min_le_left _ _)
    have hL2 := abs_lt.1 (hL.trans_le (min_le_right _ _))
    have big : d ≤ (loopOf (η n L)).diameter := by
      by_contra hc
      rw [not_le, Loop.diameter, trace_loopOf, (hη n L).2] at hc
      obtain ⟨W, hW, hWp, hWm⟩ := hsm _ (P1434.trace_nonempty (x n) (H n) L) hc
      exact P1434.side_small _ _ L hW hWp hWm (by linarith [hL2.1]) (by linarith [hL2.2])
    have hLA : L ∈ A := by
      by_contra hc
      have := (hA L hc).trans (min_le_right _ _)
      linarith
    have hd1 : dLoop (loopOf (η n L)) (occurrenceLoop (e ⟨L,hLA⟩).val) < t := (hAB ⟨L,hLA⟩).1
    refine ⟨L, (e ⟨L,hLA⟩).val, ?_, hL1, hd1.trans_le (min_le_left _ _)⟩
    have h5 := (abs_le.1 (diameter_lipschitz (loopOf (η n L)) (occurrenceLoop (e ⟨L,hLA⟩).val))).2
    have h6 : t ≤ d / 4 := min_le_right _ _
    change d / 2 < _
    linarith
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently step
  choose L i hiF h2 h3 using hP
  have hex : ∃ k ∈ F, ∃ᶠ m in atTop, i m = k := by
    by_contra! hc
    have h4 : ∀ᶠ m in atTop, ∀ k ∈ F, i m ≠ k := (eventually_all_finite hF).2 fun k hk => hc k hk
    obtain ⟨m, hm⟩ := h4.exists
    exact hm _ (hiF m) rfl
  obtain ⟨k, -, hk⟩ := hex
  obtain ⟨ψ, hψ, hψk⟩ := extraction_of_frequently_atTop hk
  have hθ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hz : Tendsto (fun m => 1 / ((ψ m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hl' : Tendsto (fun m => loopOf (η (φ (ψ m)) (L (ψ m)))) atTop (𝓝 (occurrenceLoop k)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => by
      have := (h3 (ψ m)).le; rwa [hψk m] at this) hz)
  have hu : Tendsto (fun m => S03.blueArea (ST1.representative (x (φ (ψ m))).2.1) (L (ψ m))) atTop (𝓝 l) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (h2 (ψ m)).le) hz)
  have hw' : FiniteWeakly (fun m => placedArea (x (φ (ψ m))) (H (φ (ψ m)))) (y.1.1.2 : Measure ST3.Sphere) :=
    ⟨fun m => hw.1 _, hw.2.1, fun f hf hb => (hw.2.2 f hf hb).comp hθ⟩
  have hp (m) : IsProbabilityMeasure (placedArea (x (φ (ψ m))) (H (φ (ψ m)))) := P191.placed_probability _ _
  have hside := fun b => P191.side_areas hw' (fun m => ⟨η (φ (ψ m)) (L (ψ m)), rfl, (hη _ _).1⟩) (hg k).1 (hg k).2.1 (hg k).2.2 hl' b
  have hc : ∀ᶠ m in atTop, ∃ c, S03.blueArea (ST1.representative (x (φ (ψ m))).2.1) (L (ψ m)) =
      (placedArea (x (φ (ψ m))) (H (φ (ψ m))) (S08.sideDomain (loopOf (η (φ (ψ m)) (L (ψ m)))) c)).toReal :=
    (hl'.eventually (P191.trace_open_plane.mem_nhds (hg k).2.1)).mono fun m hm =>
      blue_as_side _ _ _ (hη _ _).1 (hη _ _).2 hm
  have hf : ∃ c, ∃ᶠ m in atTop, S03.blueArea (ST1.representative (x (φ (ψ m))).2.1) (L (ψ m)) =
      (placedArea (x (φ (ψ m))) (H (φ (ψ m))) (S08.sideDomain (loopOf (η (φ (ψ m)) (L (ψ m)))) c)).toReal := by
    by_contra! hn
    obtain ⟨m, ⟨c, a⟩, b⟩ := (hc.and (eventually_all.2 hn)).exists
    exact b c a
  obtain ⟨c, hf⟩ := hf
  obtain ⟨χ, hχ, he⟩ := extraction_of_frequently_atTop hf
  refine Or.inr ⟨k, c, ?_⟩
  have a1 := hu.comp hχ.tendsto_atTop
  have a2 := (hside c).comp hχ.tendsto_atTop
  exact tendsto_nhds_unique a1 (a2.congr fun m => (he m).symm)

/-- **The colour number is one of the side values.** -/
theorem mainLimit_mem {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (hx : x.SpatialComparison ω)
    (ha : ∀ z, ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) {z} = 0)
    (hg : ∀ i : Occurrence (x.sphere ω).1.1.2, (occurrenceLoop i).IsSimple ∧
      (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
      ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0) :
    mainLimit x ω ∈ sideValues (x.sphere ω).1.1 := by
  have hu : ∀ j, mainBlue (bare x j ω) ∈ Icc (0 : ℝ) 1 := fun j => mainBlue_mem _
  have hn {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ j in atTop, |mainBlue (bare x j ω) - mainLimit x ω| < δ := near_limsup hu hδ
  have hr : mainLimit x ω ∈ Icc (0 : ℝ) 1 := by
    constructor
    · refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨j, hj⟩ := (hn hδ).exists
      linarith [(hu j).1, (abs_lt.1 hj).2]
    · refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨j, hj⟩ := (hn hδ).exists
      linarith [(hu j).2, (abs_lt.1 hj).1]
  rcases hr.1.eq_or_lt with h0 | h0
  · exact Or.inl (Or.inl h0.symm)
  rcases hr.2.eq_or_lt with h1 | h1
  · exact Or.inl (Or.inr h1)
  refine value_of_near (x := fun j => (x.finiteMarked j ω).1) (H := x.primary.placement ω) hx.2.2.1 hx.2.2.2.1 ha hg h0 h1
    fun δ hδ => (hn (lt_min hδ h0)).mono fun j hj => ?_
  rcases mainBlue_cases (bare x j ω) with h | ⟨L, h⟩
  · rw [h, zero_sub, abs_neg, abs_of_pos h0] at hj
    exact absurd (hj.trans_le (min_le_right _ _)) (lt_irrefl _)
  · rw [h] at hj
    exact ⟨L, hj.trans_le (min_le_left _ _)⟩

end CriticalFK.P1826
#print axioms CriticalFK.P1826.mainLimit_mem
