import CriticalFK.P03JordanDegree

/-! Extracting a winding-one loop without increasing metric length. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem exists_simple_essential_loop {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (f : C(X, ℂ))
    (hzero : ∀ x ∈ K, f x ≠ 0) (c : C(I, X)) (hc : EssentialLoop K f c)
    (hcfin : eVariationOn c univ < ∞) :
    ∃ x : X, ∃ d : Path x x, EssentialLoop K f d.toContinuousMap ∧
      pathLength d ≤ eVariationOn c univ ∧ InjOn d (Iio (1 : I)) := by
  obtain ⟨q, hq, hqc, hqmin⟩ := exists_shortest_essential_loop hK f hzero c hc hcfin
  let p : Path (q 0) (q 0) := ⟨q, rfl, hq.2.1.symm⟩
  have hplen : pathLength p = eVariationOn q univ :=
    PositiveQMetric.pathLength_eq_variation_univ p
  obtain ⟨d, hdlen, hdr, hdlip, θ, hθ0, hθ1, hθ⟩ :=
    exists_lipschitz_reparam p (hplen ▸ essentialLoop_length_pos hq)
      (hplen ▸ hqc.trans_lt hcfin)
  have hd : EssentialLoop K f d.toContinuousMap := essentialLoop_reparam θ hθ0 hθ1 hθ hq
  have hmin : ∀ r, EssentialLoop K f r → pathLength d ≤ eVariationOn r univ := by
    intro r hr
    rw [hdlen, hplen]
    exact hqmin r hr
  have hdc : pathLength d ≤ eVariationOn c univ := by rwa [hdlen, hplen]
  refine ⟨q 0, d, hd, hdc, injective_Iio_of_shortest_essential f d hd
    (hdc.trans_lt hcfin) hmin ?_⟩
  rwa [hdlen]

theorem loopDeg_path_symm (c : C(I, ℂ)) (hc : c 0 = c 1)
    (hc0 : ∀ t, c t ≠ 0) :
    loopDeg ⟨fun t => c (unitInterval.symm t), by fun_prop⟩
      (fun t => hc0 _) = -loopDeg c hc0 := by
  obtain ⟨L, hL⟩ := exists_lift_exp c hc0
  apply loopDeg_unique _ _ (by simpa using hc.symm)
    (L := fun t => L (unitInterval.symm t)) (by fun_prop) (fun t => hL _)
  have he := loopDeg_eq_of_lift c hc0 hc L.continuous hL
  simp only [unitInterval.symm_zero, unitInterval.symm_one, Int.cast_neg]
  linear_combination -he

theorem argument_of_loopDeg_one (c : C(I, ℂ)) (hc : c 0 = c 1)
    (hc0 : ∀ t, c t ≠ 0) (hdeg : loopDeg c hc0 = 1) :
    ∃ θ : C(I, ℝ), θ 1 - θ 0 = 2 * Real.pi ∧
      ∀ t, c t = (‖c t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  obtain ⟨L, hL⟩ := exists_lift_exp c hc0
  refine ⟨⟨fun t => (L t).im, Complex.continuous_im.comp L.continuous⟩, ?_, ?_⟩
  · have he := congrArg Complex.im (loopDeg_eq_of_lift c hc0 hc L.continuous hL)
    simpa [hdeg] using he
  · intro t
    change c t = (‖c t‖ : ℂ) * Complex.exp ((L t).im * Complex.I)
    rw [← hL, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]

theorem positive_winding_loop_in_trace {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (f : C(X, ℂ)) (hf : Function.Injective f)
    (hzero : ∀ x ∈ K, f x ≠ 0) (c : C(I, X)) (hc : EssentialLoop K f c)
    (hcfin : eVariationOn c univ < ∞) :
    ∃ x : X, ∃ d : Path x x, range d ⊆ K ∧ pathLength d ≤ eVariationOn c univ ∧
      ∃ θ : C(I, ℝ), θ 1 - θ 0 = 2 * Real.pi ∧
        ∀ t, f (d t) = (‖f (d t)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  obtain ⟨x, d, hd, hdc, hi⟩ := exists_simple_essential_loop hK f hzero c hc hcfin
  let q := f.comp d.toContinuousMap
  have hq : q 0 = q 1 := congrArg f hd.2.1
  have hqi : InjOn q (Iio (1 : I)) := fun s hs t ht he => hi hs ht (hf he)
  have hqd := simple_essential_loop_degree q 0 hq hqi q
    (fun t => (sub_zero _).symm) hd.2.2.choose hd.2.2.choose_spec
  rcases hqd with hp | hn
  · exact ⟨x, d, hd.1, hdc, argument_of_loopDeg_one q hq hd.2.2.choose hp⟩
  · refine ⟨x, d.symm, ?_, ?_, ?_⟩
    · rw [Path.symm_range]
      exact hd.1
    · simpa only [pathLength_symm] using hdc
    · let q' := f.comp d.symm.toContinuousMap
      have hq' : q' 0 = q' 1 := congrArg f (d.symm.source.trans d.symm.target.symm)
      have hq0' : ∀ t, q' t ≠ 0 := fun t => hd.2.2.choose (unitInterval.symm t)
      apply argument_of_loopDeg_one q' hq' hq0'
      have he := loopDeg_path_symm q hq hd.2.2.choose
      rw [hn] at he
      exact he

end CriticalFK.P03
