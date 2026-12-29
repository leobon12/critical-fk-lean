import CriticalFK.P1911Picture
import CriticalFK.P1911Half
import CriticalFK.P1919Frame
import CriticalFK.P1704Free

/-! P1911: **from one sampled point to the mean over the red side** (`lower_at`): if at almost every frame of the sphere the weight is at most the lower limit of
constant / load at every sequence of points which converges to the third point of the frame, then the mean of the weight over a fresh frame is at
most the lower limit of the answers of the finite maps. Points of all measures from one uniform variable (`P1704.transport`), then Fatou. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539 P1704

variable {ℓ : ST2.State × Loop → ℝ} {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- Area of one side of the marked loop. -/
def sideOf' (S : SphereMarked) (b : Bool) : ℝ≥0∞ := (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain S.2.1 b)

/-- Fresh marks do not matter. -/
theorem reframed_g (S : SphereMarked) : H23.reframed (g ℓ) S = ∫⁻ p, g ℓ (moved S p) ∂P1699.redMarks (H23.palmOf S) := by
  unfold H23.reframed
  refine lintegral_congr fun p => ?_
  have e : ∀ m, g ℓ (H23.markedOf (P623.movedPalm (H23.palmOf S) p) m) = g ℓ (moved S p) := fun m => rfl
  simp only [e]
  rw [lintegral_const, measure_univ, mul_one]

theorem moved_measurable (S : SphereMarked) : Measurable (moved S) := by
  have h : Measurable fun p => P623.movedPalm (H23.palmOf S) p := P783.measurable_movedPalm.comp measurable_prodMk_left
  exact P1919.markedOf_measurable.comp (h.prodMk measurable_id)

/-- The marked loop of the map z j on the sphere. -/
theorem red_image (hP : Picture ℓ z S H) : ∃ η : ℕ → ParametrizedLoop, (∀ j, Function.Injective (η j)) ∧ Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) ∧
    ∀ᶠ j in atTop, H j '' S03.blueSide (P1828.Map (z j)) (markedLoop (z j)).loop = sideDomain (loopOf (η j)) false ∧
      H j '' redSide (P1828.Map (z j)) (markedLoop (z j)).loop = sideDomain (loopOf (η j)) true := by
  obtain ⟨η, h1, h2, h3⟩ := hP.central
  obtain ⟨i, hi⟩ := hP.marked
  have hp : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace := hi ▸ hP.plane i
  refine ⟨η, fun j => (h1 j).1, h2, ?_⟩
  filter_upwards [h3, h2.eventually (P191.trace_open_plane.mem_nhds hp)] with j h4 h5
  refine ⟨h4, ?_⟩
  have hs : (loopOf (η j)).IsSimple := ⟨η j, rfl, (h1 j).1⟩
  unfold redSide
  refine (image_compl_eq (H j).bijective).trans ?_
  refine (congrArg compl ((image_union _ _ _).trans (congrArg₂ _ h4 (h1 j).trace.symm))).trans ?_
  have hz := P495.sideDomains_twoSides hs h5
  ext q
  constructor
  · intro a
    have h6 : q ∈ sideDomain (loopOf (η j)) false ∪ sideDomain (loopOf (η j)) true := by
      rw [hz.union]; exact fun hc => a (Or.inr hc)
    exact h6.resolve_left fun hc => a (Or.inl hc)
  · intro a hc
    rcases hc with hc | hc
    · exact disjoint_left.1 hz.disj hc a
    · have : q ∈ (loopOf (η j)).traceᶜ := by rw [← hz.union]; exact Or.inr a
      exact this hc

/-- The areas of both sides converge. -/
theorem side_limit (hP : Picture ℓ z S H) : Tendsto (fun j => redArea (P1828.Map (z j)) (markedLoop (z j)).loop) atTop (𝓝 (sideOf' S true)) ∧
    Tendsto (fun j => ST1.area (P1828.Map (z j)).1.val (S03.blueSide (P1828.Map (z j)) (markedLoop (z j)).loop)) atTop (𝓝 (sideOf' S false)) := by
  obtain ⟨η, h1, h2, h3⟩ := red_image hP
  obtain ⟨i, hi⟩ := hP.marked
  have hs : S.2.1.IsSimple := hi ▸ hP.disjoint.1 i
  have hp : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace := hi ▸ hP.plane i
  have h0 : (S.1.1.1.2 : Measure ST3.Sphere) S.2.1.trace = 0 := hi ▸ hP.null i
  have pj : ∀ j, IsProbabilityMeasure (placedArea (markOf (z j)).1 (H j)) := fun j => P191.placed_probability _ _
  have key : ∀ b, Tendsto (fun j => placedArea (markOf (z j)).1 (H j) (sideDomain (loopOf (η j)) b)) atTop (𝓝 (sideOf' S b)) := fun b => by
    have := P191.side_areas hP.area (fun j => (⟨η j, rfl, h1 j⟩ : (loopOf (η j)).IsSimple)) hs hp h0 h2 b
    exact (ENNReal.tendsto_toReal_iff (fun j => measure_ne_top _ _) (measure_ne_top _ _)).1 this
  constructor
  · refine (key true).congr' (h3.mono fun j hj => ?_)
    rw [← hj.2]; exact P191.placed_apply _ (H j) _
  · refine (key false).congr' (h3.mono fun j hj => ?_)
    rw [← hj.1]; exact P191.placed_apply _ (H j) _

/-- **The lower bound for the mean.** -/
theorem lower_at (hℓ : Measurable ℓ) (hP : Picture ℓ z S H) (hS : S.2.2 = false) {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
    (mT : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → Measurable (T ρ))
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → P1704.unif.map (T ρ) = ρ)
    (hT : ∀ᵐ u ∂P1704.unif, Tendsto (fun j => T (placedArea (markOf (z j)).1 (H j)) u) atTop (𝓝 (T (S.1.1.1.2 : Measure ST3.Sphere) u)))
    {P : ℕ → ℝ} {c : ℕ → ℝ≥0∞} {δ : ℝ≥0∞} (hδ : ∀ b, δ < sideOf' S b)
    (hp : ∀ᵐ p ∂P1699.redMarks (H23.palmOf S), ∀ v : ∀ j, Source (markOf (z j)).1, Tendsto (fun j => H j (v j)) atTop (𝓝 (p 2)) →
      g ℓ (moved S p) ≤ liminf (fun j => c j * (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ (v j))⁻¹) atTop) :
    H23.reframed (g ℓ) S ≤ liminf (fun j => c j * reply (P j) δ (z j)) atTop := by
  set ρ : Measure ST3.Sphere := (S.1.1.1.2 : Measure ST3.Sphere) with hρ
  let ρj : ℕ → Measure ST3.Sphere := fun j => placedArea (markOf (z j)).1 (H j)
  have pj : ∀ j, IsProbabilityMeasure (ρj j) := fun j => P191.placed_probability _ _
  have pρ : IsProbabilityMeasure ρ := S.1.1.1.2.2
  obtain ⟨η, h1, h2, h3⟩ := red_image hP
  obtain ⟨r1, r2⟩ := side_limit hP
  obtain ⟨i, hi⟩ := hP.marked
  have hs : S.2.1.IsSimple := hi ▸ hP.disjoint.1 i
  have hpl : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace := hi ▸ hP.plane i
  have hred : P1699.redSide (H23.palmOf S) = sideDomain S.2.1 true := by
    change sideDomain S.2.1 (!S.2.2) = _; rw [hS]; rfl
  have hr : P1699.redProb (H23.palmOf S) = sideOf' S true := by rw [P1699.redProb_eq, hred]; rfl
  have hr0 : sideOf' S true ≠ 0 := (pos_of_gt (hδ true)).ne'
  have mg : Measurable fun p => g ℓ (moved S p) := (g_measurable hℓ).comp (moved_measurable S)
  -- the integrand of the finite maps
  let K : ∀ j, Source (markOf (z j)).1 → ℝ≥0∞ := fun j => (redSide (P1828.Map (z j)) (markedLoop (z j)).loop).indicator
    fun v => c j * (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ v)⁻¹
  have mK : ∀ j, Measurable (K j) := fun j => ((inv_measurable _ _).const_mul _).indicator (redSide_measurable _ _)
  have mL : ∀ j, Measurable fun u : Fin 3 → ℝ => K j ((H j).symm (T (ρj j) (u 2))) := fun j =>
    (mK j).comp ((H j).symm.measurable.comp ((mT _ (pj j)).comp (measurable_pi_apply 2)))
  have hcube : cube.map (fun u i => T ρ (u i)) = P782.palmMarks (H23.palmOf S) := by
    refine (cube_map (mT ρ pρ) (hl ρ pρ)).trans ?_
    rfl
  have mcube : Measurable fun (u : Fin 3 → ℝ) (i : Fin 3) => T ρ (u i) := measurable_pi_iff.2 fun i => (mT ρ pρ).comp (measurable_pi_apply i)
  have mind : MeasurableSet (Prod.mk (H23.palmOf S) ⁻¹' P1699.redSet) := measurable_prodMk_left P1699.redSet_measurable
  -- almost every point
  have a1 : ∀ᵐ p ∂P782.palmMarks (H23.palmOf S), p 2 ∈ sideDomain S.2.1 true → ∀ v : ∀ j, Source (markOf (z j)).1,
      Tendsto (fun j => H j (v j)) atTop (𝓝 (p 2)) →
        g ℓ (moved S p) ≤ liminf (fun j => c j * (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ (v j))⁻¹) atTop := by
    have hp' : ∀ᵐ p ∂(P782.palmMarks (H23.palmOf S)).withDensity (P1699.redDensity (H23.palmOf S)), ∀ v : ∀ j, Source (markOf (z j)).1,
        Tendsto (fun j => H j (v j)) atTop (𝓝 (p 2)) →
          g ℓ (moved S p) ≤ liminf (fun j => c j * (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ (v j))⁻¹) atTop := by
      rw [← P1699.redMarks_apply]; exact hp
    have hp := (ae_withDensity_iff (show Measurable (P1699.redDensity (H23.palmOf S)) from P1699.redDensity_measurable.comp measurable_prodMk_left)).1 hp'
    filter_upwards [hp] with p h4 h5
    refine h4 ?_
    have h6 : (H23.palmOf S, p) ∈ P1699.redSet := by change p 2 ∈ P1699.redSide _; rw [hred]; exact h5
    simp only [P1699.redDensity, hr, hr0, h6, ite_true, ite_false]
    exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  rw [← hcube] at a1
  have a2 := ae_of_ae_map mcube.aemeasurable a1
  have a3 : ∀ᵐ u ∂cube, Tendsto (fun j => T (ρj j) (u 2)) atTop (𝓝 (T ρ (u 2))) :=
    (measurePreserving_eval (fun _ : Fin 3 => P1704.unif) 2).quasiMeasurePreserving.ae hT
  have key : ∀ᵐ u ∂cube, (Prod.mk (H23.palmOf S) ⁻¹' P1699.redSet).indicator (fun p => g ℓ (moved S p)) (fun i => T ρ (u i)) ≤
      liminf (fun j => K j ((H j).symm (T (ρj j) (u 2)))) atTop := by
    filter_upwards [a2, a3] with u h4 h5
    by_cases h6 : (fun i => T ρ (u i)) ∈ Prod.mk (H23.palmOf S) ⁻¹' P1699.redSet
    · rw [indicator_of_mem h6]
      have h7 : T ρ (u 2) ∈ sideDomain S.2.1 true := hred ▸ h6
      have h8 := h4 h7 (fun j => (H j).symm (T (ρj j) (u 2))) (by simpa using h5)
      refine h8.trans (liminf_le_liminf ?_)
      filter_upwards [h3, P705.mark_side hs hpl h1 h2 h5 h7] with j h9 h10
      have h11 : (H j).symm (T (ρj j) (u 2)) ∈ redSide (P1828.Map (z j)) (markedLoop (z j)).loop := by
        rw [← h9.2] at h10
        obtain ⟨v, hv, e⟩ := h10
        rw [← e, Homeomorph.symm_apply_apply]; exact hv
      have h12 : K j ((H j).symm (T (ρj j) (u 2))) = _ := Set.indicator_of_mem h11 (fun v => c j * (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ v)⁻¹)
      exact h12.ge
    · rw [indicator_of_notMem h6]; exact bot_le
  -- the integrals of the finite maps
  have hint : ∀ j, ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube =
      c j * ∫⁻ v in redSide (P1828.Map (z j)) (markedLoop (z j)).loop,
        (load (P1828.Map (z j)) (flagWeight (P j) (z j).1 (z j).2.1.1.1) δ v)⁻¹ ∂ST1.area (P1828.Map (z j)).1.val := fun j => by
    have m1 : Measurable fun y => K j ((H j).symm y) := (mK j).comp (H j).symm.measurable
    have e1 : ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube = ∫⁻ v, K j ((H j).symm (T (ρj j) v)) ∂P1704.unif :=
      (measurePreserving_eval (fun _ : Fin 3 => P1704.unif) 2).lintegral_comp (m1.comp (mT _ (pj j)))
    have e2 : ∫⁻ v, K j ((H j).symm (T (ρj j) v)) ∂P1704.unif = ∫⁻ y, K j ((H j).symm y) ∂ρj j := by
      conv_rhs => rw [← hl (ρj j) (pj j)]
      exact (lintegral_map m1 (mT _ (pj j))).symm
    have e3 : ∫⁻ y, K j ((H j).symm y) ∂ρj j = ∫⁻ v, K j v ∂ST1.area (P1828.Map (z j)).1.val := by
      refine (lintegral_map m1 (H j).measurable).trans (lintegral_congr fun v => ?_)
      exact congrArg (K j) ((H j).symm_apply_apply v)
    rw [e1, e2, e3]
    exact (lintegral_indicator (redSide_measurable _ _) _).trans (lintegral_const_mul _ (inv_measurable _ _))
  rw [reframed_g, P1699.red_lintegral (by rw [hr]; exact hr0) mg, hr, ← hcube, lintegral_map (mg.indicator mind) mcube]
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ≥0∞, R = fun j => redArea (P1828.Map (z j)) (markedLoop (z j)).loop := ⟨_, rfl⟩
  have r3 : Tendsto R atTop (𝓝 (sideOf' S true)) := hR ▸ r1
  calc (sideOf' S true)⁻¹ * ∫⁻ u, (Prod.mk (H23.palmOf S) ⁻¹' P1699.redSet).indicator (fun p => g ℓ (moved S p)) (fun i => T ρ (u i)) ∂cube
      ≤ (sideOf' S true)⁻¹ * liminf (fun j => ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube) atTop := by
        gcongr
        exact (lintegral_mono_ae key).trans (lintegral_liminf_le mL)
    _ = liminf (fun j => (R j)⁻¹) atTop *
          liminf (fun j => ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube) atTop := by
        have r4 : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 (sideOf' S true)⁻¹) := (continuous_inv.tendsto _).comp r3
        exact congrArg (· * _) r4.liminf_eq.symm
    _ ≤ liminf (fun j => (R j)⁻¹ * ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube) atTop :=
        ENNReal.le_liminf_mul
    _ ≤ _ := by
        refine liminf_le_liminf ?_
        filter_upwards [r1.eventually (lt_mem_nhds (hδ true)), r2.eventually (lt_mem_nhds (hδ false))] with j h4 h5
        have hB : Big (P1828.Map (z j)) δ (loopAt (P1828.Map (z j)) (z j).2.2) := ⟨h5.le, h4.le⟩
        rw [show ∫⁻ u, K j ((H j).symm (T (ρj j) (u 2))) ∂cube = _ from hint j, show R j = _ from congrFun hR j]
        unfold reply answer
        rw [ite_eq_left hB]
        exact (mul_left_comm _ _ _).le

end CriticalFK.P1911
