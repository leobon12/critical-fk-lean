import CriticalFK.P705Blue
import CriticalFK.P703Orient
import CriticalFK.P180SmallBalls
import CriticalFK.P192SmallLoops

/-! P705: for the ordinary maps the central loop converges in the placement of `NormalizedComparison` as well: the areas of its
two sides do not depend on the placement, and different loops of the limit have different side areas. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3 S09 P539

/-- Area of the blue side of the central loop. -/
def blueMass (z : PalmSample) : ℝ :=
  (ST1.area (ST1.representative (markOf z).1.2.1).1.val
    (S03.blueSide (ST1.representative (markedLoop z).map) (markedLoop z).loop)).toReal

theorem blue_image (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) :
    (placedArea (markOf z).1 H (H '' S03.blueSide (ST1.representative (markedLoop z).map) (markedLoop z).loop)).toReal =
      blueMass z := congrArg ENNReal.toReal (P191.placed_apply _ H _)

/-- `η` runs along the image of the central loop. -/
def Runs (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (η : ParametrizedLoop) : Prop :=
  Function.Injective η ∧ range η = H '' ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val
    (ST1.representative (markOf z).1.2.1).2 (markOf z).2.1

theorem blue_mass_side {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop} (h : Runs z H η)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf η).trace) :
    ∃ c, blueMass z = (placedArea (markOf z).1 H (S08.sideDomain (loopOf η) c)).toReal := by
  obtain ⟨c, hc⟩ := blue_side h hi
  exact ⟨c, by rw [← hc, blue_image]⟩

/-- When the central loop converges, the area of its blue side is close to the area of a side of the limit. -/
theorem blue_near {z : ℕ → PalmSample} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere} {ν : Measure ST3.Sphere}
    [IsProbabilityMeasure ν] (hw : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) ν) {L : Loop} (hL : L.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (h0 : ν L.trace = 0) {η : ℕ → ParametrizedLoop}
    (h : ∀ j, Runs (z j) (H j) (η j)) (hl : Tendsto (fun j => loopOf (η j)) atTop (𝓝 L)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ b, |blueMass (z j) - (ν (S08.sideDomain L b)).toReal| < δ := by
  have hp (n) : IsProbabilityMeasure (placedArea (markOf (z n)).1 (H n)) := P191.placed_probability _ _
  have hs := fun b => P191.side_areas hw (fun n => ⟨η n, rfl, (h n).1⟩) hL hi h0 hl b
  filter_upwards [hl.eventually (P191.trace_open_plane.mem_nhds hi), (hs false).eventually (Metric.ball_mem_nhds _ hδ),
    (hs true).eventually (Metric.ball_mem_nhds _ hδ)] with j h1 h2 h3
  obtain ⟨c, hc⟩ := blue_mass_side (h j) h1
  refine ⟨c, ?_⟩
  rw [hc]
  cases c
  exacts [h2, h3]

theorem near_common {x y : Bool → ℝ} (h : ∀ δ > 0, ∃ t : ℝ, (∃ b, |t - x b| < δ) ∧ ∃ b, |t - y b| < δ) :
    ∃ b c, x b = y c := by
  by_contra! hc
  have hp : ∀ b c, 0 < |x b - y c| := fun b c => abs_pos.2 (sub_ne_zero.2 (hc b c))
  let m := min (min (|x false - y false|) (|x false - y true|)) (min (|x true - y false|) (|x true - y true|))
  have hm : 0 < m := lt_min (lt_min (hp _ _) (hp _ _)) (lt_min (hp _ _) (hp _ _))
  have hle : ∀ b c, m ≤ |x b - y c| := by
    intro b c
    cases b <;> cases c
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t, ⟨b, hb⟩, c, hc'⟩ := h (m / 2) (half_pos hm)
  have h1 := hle b c
  have h2 : |x b - y c| ≤ |t - x b| + |t - y c| := by
    rw [show x b - y c = (t - y c) - (t - x b) by ring, add_comm]
    exact abs_sub _ _
  linarith

/-- The two sides of a simple loop without area have total area one. -/
theorem sides_sum {ν : Measure ST3.Sphere} [IsProbabilityMeasure ν] {L : Loop} (hL : L.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (h0 : ν L.trace = 0) (b : Bool) :
    ν (S08.sideDomain L b) = 1 - ν (S08.sideDomain L (!b)) := by
  have T := P495.sideDomains_twoSides hL hi
  have h1 : ν (S08.sideDomain L false) + ν (S08.sideDomain L true) = 1 := by
    rw [← measure_union T.disj T.openB.measurableSet, T.union, prob_compl_eq_one_iff₀ (NullMeasurableSet.of_null h0)]
    exact h0
  cases b
  · exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
  · exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) ((add_comm _ _).trans h1)

/-- A small loop has all components of its complement small or with a small complement. -/
theorem small_component {r : ℝ} (hr : 0 < r) : ∃ ε > 0, ∀ η : Loop, η.diameter ≤ ε → ∀ p : ST3.Sphere,
    ∃ z, connectedComponentIn η.traceᶜ p ⊆ Metric.closedBall z r ∨ (connectedComponentIn η.traceᶜ p)ᶜ ⊆ Metric.closedBall z r := by
  choose U hUo hzU hUr hUc using fun z => P192.small_neighborhood z hr
  have hcov : ⋃ z, U z = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨z, hzU z⟩
  obtain ⟨ε, hε, he⟩ := CompactSpace.lebesgue_number_lemma U hUo hcov
  refine ⟨ε, hε, fun η hη p => ?_⟩
  obtain ⟨z, hz⟩ := he η.trace (P170.trace_nonempty η) hη
  have hU : U z ⊆ Metric.closedBall z r := (hUr z).trans Metric.ball_subset_closedBall
  refine ⟨z, ?_⟩
  by_cases ho : ∃ w, w ∈ (U z)ᶜ ∧ w ∈ connectedComponentIn η.traceᶜ p
  · obtain ⟨w, hw, hwo⟩ := ho
    refine Or.inr fun x hx => hU ?_
    by_contra hxu
    refine hx ?_
    rw [connectedComponentIn_eq hwo]
    exact (hUc z).isPreconnected.subset_connectedComponentIn hw (compl_subset_compl.2 hz) hxu
  · refine Or.inl fun x hx => hU ?_
    by_contra hxu
    exact ho ⟨x, hxu, hx⟩

theorem no_atoms : ∀ᵐ S ∂sphereMarkedLaw, ∀ x, (S.1.1.1.2 : Measure ST3.Sphere) {x} = 0 :=
  P192.marked_of_sample (P := fun y => ∀ x, (y.1.1.2 : Measure ST3.Sphere) {x} = 0)
    (sample_of_base (p := fun a => ∀ x, (a.1.2 : Measure ST3.Sphere) {x} = 0)
      (Measure.quasiMeasurePreserving_fst.ae (P54.no_atoms_of_resampling P513.resampling)))

/-- The blue side is a component of the complement of the central loop. -/
theorem blue_component {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop} (h : Runs z H η) :
    ∃ p, blueMass z = (placedArea (markOf z).1 H (connectedComponentIn (loopOf η).traceᶜ p)).toReal := by
  set M := ST1.representative (markedLoop z).map
  set L := (markedLoop z).loop
  have hx : ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0) ∈ (ST1.interfaceTrace M.1.val M.2 L)ᶜ :=
    corner_off M L _
  have hT : (loopOf η).trace = H '' ST1.interfaceTrace M.1.val M.2 L := (trace_loopOf η).trans h.2
  refine ⟨H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0)), ?_⟩
  rw [← blue_image z H]
  refine congrArg (fun S => (placedArea (markOf z).1 H S).toReal) ?_
  exact (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T
      (H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0))))
        ((image_compl_eq H.bijective).trans (congrArg compl hT.symm)))

/-- If the blue mass stays away from 0 and 1, the central loop is not small, in any good placement. -/
theorem central_large {z : ℕ → PalmSample} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere} {ν : Measure ST3.Sphere}
    [IsProbabilityMeasure ν] (hw : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) ν) (ha : ∀ x, ν {x} = 0)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ᶠ j in atTop, δ < blueMass (z j) ∧ blueMass (z j) < 1 - δ) :
    ∃ ε > 0, ∀ᶠ j in atTop, ∀ η, Runs (z j) (H j) η → ε < (loopOf η).diameter := by
  obtain ⟨r, hr, -, h1⟩ := P180.UniformSmallBalls_of ST3.Sphere _ ν hw ha δ hδ
  obtain ⟨ε, hε, h2⟩ := small_component hr
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hb, h1] with j h3 h4 η hη
  have hp : IsProbabilityMeasure (placedArea (markOf (z j)).1 (H j)) := P191.placed_probability _ _
  by_contra hc
  obtain ⟨p, h5⟩ := blue_component hη
  obtain ⟨x, h6⟩ := h2 (loopOf η) (not_lt.1 hc) p
  have small : ∀ S ⊆ Metric.closedBall x r, (placedArea (markOf (z j)).1 (H j) S).toReal < δ := fun S hS =>
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 ((measure_mono hS).trans_lt (h4 x))
  rcases h6 with h6 | h6
  · have := small _ h6
    rw [← h5] at this
    linarith [h3.1]
  · have h7 := small _ h6
    have hW : MeasurableSet (connectedComponentIn (loopOf η).traceᶜ p) :=
      ((P170.trace_isClosed (loopOf η)).isOpen_compl.connectedComponentIn).measurableSet
    have h8 := probReal_compl_eq_one_sub (μ := placedArea (markOf (z j)).1 (H j)) hW
    rw [Measure.real, Measure.real, ← h5] at h8
    rw [h8] at h7
    linarith [h3.2]

/-- **The central loop in the second placement.** -/
theorem central_near {z : ℕ → PalmSample} {S : SphereMarked} (hN : Normalizes z S)
    (hM : MarkedComparison (fun j => markOf (z j)) S) (hG : GoodMarked S) (hA : AreasDistinct S.1)
    (ha : ∀ x, (S.1.1.1.2 : Measure ST3.Sphere) {x} = 0) : CentralNear z S := by
  obtain ⟨H', η', -, -, w', -, r', l', -⟩ := hM
  obtain ⟨H, -, -, w, ⟨η, hη, hm⟩, -, hu⟩ := hN
  obtain ⟨hs, ⟨i₀, hi₀⟩, hf⟩ := hG
  set ν : Measure ST3.Sphere := (S.1.1.1.2 : Measure ST3.Sphere)
  let ζ : ℕ → ParametrizedLoop := fun j => η j (markOf (z j)).2.1
  have rζ : ∀ j, Runs (z j) (H j) (ζ j) := fun j => hη j _
  let a : Occurrence S.1.1.2 → Bool → ℝ := fun i b => (ν (S08.sideDomain (occurrenceLoop i) b)).toReal
  have near₀ : ∀ δ > 0, ∀ᶠ j in atTop, ∃ b, |blueMass (z j) - a i₀ b| < δ := fun δ hδ =>
    blue_near w' (hs.2 i₀).1 (hs.2 i₀).2.1 (hf i₀).1 r' (tendsto_iff_dist_tendsto_zero.2 (by rw [hi₀]; exact l')) hδ
  have hsum : ∀ i b, ν (S08.sideDomain (occurrenceLoop i) b) = 1 - ν (S08.sideDomain (occurrenceLoop i) (!b)) := fun i b =>
    sides_sum (hs.2 i).1 (hs.2 i).2.1 (hf i).1 b
  -- the central loop is not small
  obtain ⟨ε₀, hε₀, large⟩ : ∃ ε > 0, ∀ᶠ j in atTop, ∀ η, Runs (z j) (H j) η → ε < (loopOf η).diameter := by
    have hp : ∀ b, 0 < a i₀ b := fun b => ENNReal.toReal_pos ((hf i₀).2.1 b).ne' (measure_ne_top _ _)
    have h1 : a i₀ false + a i₀ true = 1 := by
      have := congrArg ENNReal.toReal (hsum i₀ false)
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
      change a i₀ false = 1 - a i₀ true at this
      linarith
    let δ := min (a i₀ false) (a i₀ true) / 2
    have hδ : 0 < δ := half_pos (lt_min (hp _) (hp _))
    refine central_large w ha hδ ?_
    filter_upwards [near₀ δ hδ] with j ⟨b, hb⟩
    have h2 : 2 * δ ≤ a i₀ false := by simp only [δ]; linarith [min_le_left (a i₀ false) (a i₀ true)]
    have h3 : 2 * δ ≤ a i₀ true := by simp only [δ]; linarith [min_le_right (a i₀ false) (a i₀ true)]
    obtain ⟨h4, h5⟩ := abs_lt.1 hb
    cases b <;> constructor <;> linarith
  -- a loop of the limit which is approached infinitely often is the central one
  have only : ∀ k : Occurrence S.1.1.2, (∀ ε > 0, ∃ᶠ j in atTop, dLoop (loopOf (ζ j)) (occurrenceLoop k) < ε) → occurrenceLoop k = S.2.1 := by
    intro k hk
    have hc : MapClusterPt (occurrenceLoop k) atTop fun j => loopOf (ζ j) :=
      Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 fun ε hε => hk ε hε
    obtain ⟨φ, hφ, hl⟩ := hc.tendsto_subseq
    have wφ : FiniteWeakly (fun j => placedArea (markOf (z (φ j))).1 (H (φ j))) ν :=
      ⟨fun j => w.1 _, w.2.1, fun f hf hb => (w.2.2 f hf hb).comp hφ.tendsto_atTop⟩
    have h1 : ∃ b c, a i₀ b = a k c := near_common fun δ hδ => by
      have h2 := blue_near (z := fun j => z (φ j)) wφ (hs.2 k).1 (hs.2 k).2.1 (hf k).1 (fun j => rζ (φ j)) hl hδ
      obtain ⟨j, h3, h4⟩ := (h2.and (hφ.tendsto_atTop.eventually (near₀ δ hδ))).exists
      exact ⟨_, h4, h3⟩
    obtain ⟨b, c, h2⟩ := h1
    have h3 : ν (S08.sideDomain (occurrenceLoop i₀) b) = ν (S08.sideDomain (occurrenceLoop k) c) :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h2
    rw [← hi₀]
    cases b
    · exact (hA i₀ k c h3).symm
    · refine (hA i₀ k (!c) ?_).symm
      change ν _ = ν _
      rw [hsum i₀ false, hsum k (!c), Bool.not_not]
      exact congrArg (1 - ·) h3
  refine ⟨H, ζ, rζ, ?_, hu⟩
  -- the finitely many large loops of the limit
  have hF := finite_large_occurrences S.1.1.2 (ε₀ / 2) (half_pos hε₀)
  set F := {i : Occurrence S.1.1.2 | ε₀ / 2 < (occurrenceLoop i).diameter}
  have away : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k ∈ F, occurrenceLoop k ≠ S.2.1 → ∀ᶠ j in atTop, e ≤ dLoop (loopOf (ζ j)) (occurrenceLoop k) := by
    refine (eventually_all_finite hF).2 fun k _ => ?_
    by_cases hk : occurrenceLoop k = S.2.1
    · exact Eventually.of_forall fun _ h => (h hk).elim
    · have h1 := mt (only k) hk
      push Not at h1
      obtain ⟨ε, hε, h2⟩ := h1
      filter_upwards [Ioo_mem_nhdsGT hε] with e he _
      exact h2.mono fun j hj => he.2.le.trans hj
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨e, he, he0, he1⟩ := (away.and (Ioo_mem_nhdsGT (lt_min hε (half_pos hε₀)))).exists
  have he' : ∀ᶠ j in atTop, ∀ k ∈ F, occurrenceLoop k ≠ S.2.1 → e ≤ dLoop (loopOf (ζ j)) (occurrenceLoop k) :=
    (eventually_all_finite hF).2 fun k hk => by
      by_cases h : occurrenceLoop k = S.2.1
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · exact (he k hk h).mono fun j hj _ => hj
  filter_upwards [large, he', hm (e / 2) (half_pos he0)] with j h1 h2 ⟨A, B, f, h3, h4, h5⟩
  have h6 := h1 (ζ j) (rζ j)
  have hin : (markOf (z j)).2.1 ∈ A := by
    by_contra hc
    have : (loopOf (ζ j)).diameter ≤ e / 2 := h4 _ hc
    linarith [he1.trans_le (min_le_right _ _)]
  have h7 : dLoop (loopOf (ζ j)) (occurrenceLoop (f ⟨_, hin⟩).val) < e / 2 := (h3 ⟨_, hin⟩).1
  set k := (f ⟨_, hin⟩).val
  have hk : k ∈ F := by
    have h8 := diameter_lipschitz (loopOf (ζ j)) (occurrenceLoop k)
    have h9 := (abs_le.1 (h8.trans (mul_le_mul_of_nonneg_left h7.le zero_le_two))).2
    change ε₀ / 2 < _
    linarith [he1.trans_le (min_le_right _ _)]
  have hL : occurrenceLoop k = S.2.1 := by
    by_contra hc
    linarith [h2 k hk hc]
  rw [hL] at h7
  have h10 : (0 : ℝ) ≤ dLoop (loopOf (ζ j)) S.2.1 :=
    (dist_nonneg : (0 : ℝ) ≤ dist (loopOf (ζ j)) S.2.1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h10]
  linarith [he1.trans_le (min_le_left _ _)]

/-- Forgetting the randomness, the reading of a finite map converges to the reading of the limit. -/
def finRead (P : ℝ) (z : PalmSample) : Reading := (((read P z).1.1), (read P z).1.2, (read P z).2.2.1)

theorem finRead_measurable (P : ℝ) : Measurable (finRead P) :=
  (read_measurable P).fst.fst.prodMk ((read_measurable P).fst.snd.prodMk (read_measurable P).snd.snd.fst)

theorem finRead_limit {z : ℕ → PalmSample} {P : ℕ → ℝ} {S : SphereMarked} {h : ℝ} (h1 : Normalizes z S) (h2 : CentralNear z S)
    (h4 : Tendsto (fun j => pairAreaUnit (P j) * (2 * ((z j).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * h)))) :
    Tendsto (fun n => finRead (P n) (z n)) atTop (𝓝 (limitReading S h)) := by
  have e (n) : ((ST4.size (z n).1 : ℕ) : ℝ) = (z n).1 + 1 := by simp [ST4.size]
  have h4' : Tendsto (fun j => pairAreaUnit (P j) * (2 * ((ST4.size (z j).1 : ℕ) : ℝ))) atTop
    (𝓝 (Real.exp (2 * h))) := by simpa only [e] using h4
  have h7 := (((Real.continuousAt_log (Real.exp_pos (2 * h)).ne').tendsto).comp h4').const_mul (1 / 2)
  rw [Real.log_exp, show (1 / 2 : ℝ) * (2 * h) = h by ring] at h7
  exact ((area_limit h1).prodMk_nhds (loops_limit h1)).prodMk_nhds ((central_limit h2).prodMk_nhds h7)

theorem ordinary_ae {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {p : SphereMarked → Prop} (hp : ∀ᵐ S ∂sphereMarkedLaw, p S) : ∀ᵐ ω ∂x.law, p (x.limit ω) := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := hx
  have h4 : ∀ᵐ v ∂ordinaryContinuumClass, p v.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hp)
  exact ae_of_ae_map (h1.prodMk h2).aemeasurable (h3.ae_le h4)

/-- (R) One Borel reading for the ordinary and for the free maps. -/
theorem ReadingLimits_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ReadingLimits := by
  refine ⟨finRead, finRead_measurable, fun Ω _ x hx i => ?_, fun Ω _ y hy => ?_⟩
  · filter_upwards [hx.2.2.2.2.2.2.2.2.1, ordinary_ae hx (good_marked hC h9), ordinary_ae hx no_atoms] with ω h1 h2 h3 hA
    obtain ⟨h4, h5, h6⟩ := h1 i
    have hN : Normalizes (fun j => x.finite i j ω) (x.limit ω) := h6
    exact finRead_limit hN (central_near hN h4 h2 hA h3) h5
  · filter_upwards [hy.1.2.2.2.2.2] with ω h1 hu
    obtain ⟨h2, h3, h4, h5, h6, ⟨η, h7, h8⟩, -, h9⟩ := h1
    have hu' : TendstoUniformly (fun j w => ST4.uniformization (ST1.representative (y.primary.finite j ω).2.1.1.1).1
        (y.primary.finite j ω).2.1.1.2 ((y.primary.placement ω j).symm w))
        (S16.prescribedNormalization (y.sphere ω).1.2) atTop := by
      simpa only [P703.primary_spec] using hu
    exact finRead_limit (z := fun j => y.primary.finite j ω) ⟨y.primary.placement ω, h2, h3, h4, h5, h6, hu'⟩
      ⟨y.primary.placement ω, η, h7, h8, hu'⟩ h9

end CriticalFK.P705
#print axioms CriticalFK.P705.ReadingLimits_of
