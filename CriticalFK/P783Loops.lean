import CriticalFK.P618Pole
import CriticalFK.P170Count
import CriticalFK.P38CollectionAction
import CriticalFK.P46ChartReads

/-! P783: almost sure properties of the whole-plane collection. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P783
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)
open S08

/-- The whole-plane law used by S08 is invariant under Möbius maps. -/
theorem cle_invariant (hN : S49.LoopNames) (hM : S43.WholePlaneMobius)
    {f : ST3.Sphere ≃ₜ ST3.Sphere} (hf : ST2.IsMobius f) :
    (ST3.cle4Law : Measure LoopCollection).map (mapCollection f) = ST3.cle4Law := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have h := hM S49.wholeP hN.2.1 a b c d hd f fun w hw => by
    rw [he]
    change (if c * w + d = 0 then _ else _) = _
    rw [ite_eq_right hw]
    rfl
  rw [hN.2.2.2] at h
  exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h

/-- Almost every collection has simple loops, none of which passes through the given point. -/
theorem cle_avoids (hW : S43.WholePlane) (hN : S49.LoopNames) (hM : S43.WholePlaneMobius)
    (x : ST3.Sphere) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection),
      ∀ i : Occurrence Γ, x ∉ (occurrenceLoop i).trace := by
  have hw : S49.whole = (ST3.cle4Law : Measure LoopCollection) :=
    congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) hN.2.2.2
  have hp := P618.no_pole hW hM hN
  rw [hw] at hp
  obtain ⟨f, hf, hx⟩ : ∃ f : ST3.Sphere ≃ₜ ST3.Sphere, ST2.IsMobius f ∧ f x = OnePoint.infty := by
    induction x using OnePoint.rec with
    | infty => exact ⟨_, P46.isMobius_id, rfl⟩
    | coe z =>
      have hd : (0 : ℂ) * (-z) - 1 * 1 ≠ 0 := by norm_num
      obtain ⟨f, hf⟩ := P10.exists_frac 0 1 1 (-z) hd
      exact ⟨f, ⟨0, 1, 1, -z, hd, hf⟩, (hf _).trans ((P10.frac_pt 0 1 1 (-z) z).trans
        (ite_eq_left (by ring)))⟩
  rw [← cle_invariant hN hM hf] at hp
  filter_upwards [ae_of_ae_map (ST3.mapCollection_continuous f).measurable.aemeasurable hp]
    with Γ hΓ i hi
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  apply hΓ (e i)
  rw [he, P38.loop_map_trace]
  exact ⟨x, hi, hx⟩

theorem cle_simple (hW : S43.WholePlane) (hN : S49.LoopNames) :
    ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), Γ.IsSimpleDisjoint := by
  rw [← hN.2.2.2]
  exact (hW.2 S49.wholeP hN.2.1).2.1

/-- A property of all occurrences holds almost everywhere for the counting measure. -/
theorem ae_counting {Γ : LoopCollection} {Q : Loop → Prop}
    (h : ∀ i : Occurrence Γ, Q (occurrenceLoop i)) : ∀ᵐ L ∂loopCounting Γ, Q L := by
  have := ST3.occurrence_countable Γ
  refine Measure.ae_sum_iff.2 fun i => ?_
  rw [ae_dirac_eq]
  exact h i

/-- Change of variables in the counted loops. -/
theorem count_map {ν : Measure LoopCollection} {g : ST3.Sphere ≃ₜ ST3.Sphere}
    (hg : ν.map (mapCollection g) = ν) {H : LoopCollection × Loop → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ Γ, ∫⁻ L, H (mapCollection g Γ, L.map g) ∂loopCounting Γ ∂ν =
      ∫⁻ Γ, ∫⁻ L, H (Γ, L) ∂loopCounting Γ ∂ν := by
  have hK : Measurable (fun Γ : LoopCollection => ∫⁻ L, H (Γ, L) ∂loopCounting Γ) :=
    hH.lintegral_kernel_prod_right' (κ := P170.countingKernel)
  have hL' : Continuous (fun L : Loop => L.map g) :=
    (P12.Curve.map_uniformContinuous (X := ST3.LoopCircle) g).continuous
  have hL : Measurable (fun L : Loop => L.map g) := hL'.measurable
  conv_rhs => rw [← hg]
  rw [lintegral_map hK (ST3.mapCollection_continuous g).measurable]
  refine lintegral_congr fun Γ => ?_
  have hG : Measurable (fun L : Loop => H (mapCollection g Γ, L)) :=
    hH.comp measurable_prodMk_left
  rw [P170.count_sum hG, P170.count_sum (g := fun L : Loop => H (mapCollection g Γ, L.map g))
    (hG.comp hL)]
  obtain ⟨e, he⟩ := ST3.mapCollection_spec g Γ
  rw [← e.tsum_eq]
  exact tsum_congr fun i => by rw [he]

/-- Exchange of a fresh parameter with the counted loops. -/
theorem count_swap {A : Type*} [MeasurableSpace A] (τ : Measure A) [SFinite τ]
    (ν : Measure LoopCollection) [SFinite ν] {F : (A × LoopCollection) × Loop → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ Γ, ∫⁻ L, ∫⁻ p, F ((p, Γ), L) ∂τ ∂loopCounting Γ ∂ν =
      ∫⁻ p, ∫⁻ Γ, ∫⁻ L, F ((p, Γ), L) ∂loopCounting Γ ∂ν ∂τ := by
  have h1 : Measurable (fun x : A × LoopCollection => ∫⁻ L, F (x, L) ∂loopCounting x.2) :=
    hF.lintegral_kernel_prod_right' (κ := P170.countingKernel.comap Prod.snd measurable_snd)
  rw [lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_congr fun Γ => ?_
  have h2 : Measurable (Function.uncurry fun (L : Loop) (p : A) => F ((p, Γ), L)) :=
    hF.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  exact lintegral_lintegral_swap h2.aemeasurable

/-- The counted loops have no area, for every fixed area. -/
theorem cle_no_area (hW : S43.WholePlane) (hN : S49.LoopNames) (hM : S43.WholePlaneMobius)
    (μ : Measure ST3.Sphere) [SFinite μ] :
    ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ᵐ L ∂loopCounting Γ, μ L.trace = 0 := by
  let F : (ST3.Sphere × LoopCollection) × Loop → ℝ≥0∞ := fun q => if q.1.1 ∈ q.2.trace then 1 else 0
  have hF : Measurable F := Measurable.ite
    ((measurable_snd.prodMk measurable_fst.fst) P170.measurableSet_trace)
    measurable_const measurable_const
  have h := count_swap μ (ST3.cle4Law : Measure LoopCollection) hF
  have hz : ∫⁻ p, ∫⁻ Γ, ∫⁻ L, F ((p, Γ), L) ∂loopCounting Γ
        ∂(ST3.cle4Law : Measure LoopCollection) ∂μ = 0 := by
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [cle_avoids hW hN hM p] with Γ hΓ
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_counting (Q := fun L => p ∉ L.trace) hΓ] with L hL
    exact ite_eq_right hL
  have hin (Γ : LoopCollection) (L : Loop) : ∫⁻ p, F ((p, Γ), L) ∂μ = μ L.trace := by
    rw [← lintegral_indicator_one (P170.trace_isClosed L).measurableSet]
    rfl
  have hmt : Measurable (fun L : Loop => μ L.trace) :=
    measurable_measure_prodMk_left P170.measurableSet_trace
  rw [hz] at h
  simp only [hin] at h
  have hk : Measurable (fun Γ : LoopCollection => ∫⁻ L, μ L.trace ∂loopCounting Γ) :=
    hmt.lintegral_kernel (κ := P170.countingKernel)
  rw [lintegral_eq_zero_iff hk] at h
  filter_upwards [h] with Γ hΓ
  exact (lintegral_eq_zero_iff hmt).1 hΓ

#print axioms cle_no_area
#print axioms count_map
end CriticalFK.P783
