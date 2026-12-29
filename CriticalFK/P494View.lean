import CriticalFK.P494Limit

/-! P494: `view_law`, the law of the two side disks of the window law with a uniform label. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08 S48

attribute [local instance] standard_state

/-- A uniform phase and a uniform label are two uniform labels. -/
theorem labels_free {h : (ℝ × ST3.LoopCollection) × (ℝ × ST3.LoopCollection) → ℝ≥0∞} (hh : Measurable h)
    (hp : ∀ r x Γ, h (r, (Int.fract x, Γ)) = h (r, (x, Γ))) :
    ∫⁻ φ, ∫⁻ Γ, ∫⁻ u, h ((u, Γ false), (φ - u, Γ true)) ∂unif ∂(Measure.pi fun _ : Bool => loops) ∂phaseLaw =
      ∫⁻ r₁, ∫⁻ r₂, h (r₁, r₂) ∂unif.prod loops ∂unif.prod loops := by
  have mB : Measurable fun Γ : Bool → ST3.LoopCollection => (Γ false, Γ true) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  -- the right side with the loops outside
  have r1 : ∫⁻ r₁, ∫⁻ r₂, h (r₁, r₂) ∂unif.prod loops ∂unif.prod loops =
      ∫⁻ Γ₁, ∫⁻ Γ₂, ∫⁻ u, ∫⁻ x, h ((u, Γ₁), (x, Γ₂)) ∂unif ∂unif ∂loops ∂loops := by
    have m1 : Measurable fun r₁ => ∫⁻ r₂, h (r₁, r₂) ∂unif.prod loops := Measurable.lintegral_prod_right' hh
    rw [lintegral_prod_symm _ m1.aemeasurable]
    refine lintegral_congr fun Γ₁ => ?_
    have e : ∀ u, ∫⁻ r₂, h ((u, Γ₁), r₂) ∂unif.prod loops = ∫⁻ Γ₂, ∫⁻ x, h ((u, Γ₁), (x, Γ₂)) ∂unif ∂loops := fun u =>
      lintegral_prod_symm _ (hh.comp measurable_prodMk_left).aemeasurable
    simp_rw [e]
    have m2 : Measurable fun q : (ℝ × ST3.LoopCollection) × ℝ => h ((q.1.1, Γ₁), (q.2, q.1.2)) :=
      hh.comp ((measurable_fst.fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact lintegral_lintegral_swap (Measurable.lintegral_prod_right' (ν := unif) m2).aemeasurable
  have m3 : Measurable fun q : (ℝ × (Bool → ST3.LoopCollection)) × ℝ => h ((q.2, q.1.2 false), (q.1.1 - q.2, q.1.2 true)) :=
    hh.comp ((measurable_snd.prodMk ((measurable_pi_apply false).comp measurable_fst.snd)).prodMk
      ((measurable_fst.fst.sub measurable_snd).prodMk ((measurable_pi_apply true).comp measurable_fst.snd)))
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' (ν := unif) m3).aemeasurable, r1]
  have e1 : ∀ Γ : Bool → ST3.LoopCollection, ∫⁻ φ, ∫⁻ u, h ((u, Γ false), (φ - u, Γ true)) ∂unif ∂phaseLaw =
      ∫⁻ u, ∫⁻ x, h ((u, Γ false), (x, Γ true)) ∂unif ∂unif := fun Γ => by
    have m4 : Measurable fun q : ℝ × ℝ => h ((q.2, Γ false), (q.1 - q.2, Γ true)) :=
      hh.comp ((measurable_snd.prodMk measurable_const).prodMk ((measurable_fst.sub measurable_snd).prodMk measurable_const))
    rw [lintegral_lintegral_swap m4.aemeasurable]
    exact lintegral_congr fun u => phase_shift (g := fun x => h ((u, Γ false), (x, Γ true))) (fun x => hp _ _ _) u
  simp_rw [e1]
  have m5 : Measurable fun q : ((ST3.LoopCollection × ST3.LoopCollection) × ℝ) × ℝ => h ((q.1.2, q.1.1.1), (q.2, q.1.1.2)) :=
    hh.comp ((measurable_fst.snd.prodMk measurable_fst.fst.fst).prodMk (measurable_snd.prodMk measurable_fst.fst.snd))
  have m6 : Measurable fun q : ST3.LoopCollection × ST3.LoopCollection => ∫⁻ u, ∫⁻ x, h ((u, q.1), (x, q.2)) ∂unif ∂unif :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' (ν := unif) m5)
  rw [← lintegral_prod _ m6.aemeasurable, ← pi_bool, lintegral_map m6 mB]

theorem rooted_fract (e : DiskState) (x : ℝ) (Γ : ST3.LoopCollection) : rooted e (Int.fract x, Γ) = rooted e (x, Γ) := by
  unfold rooted; rw [P91.label_fract]

/-- The sample of a scaled unit pair. -/
theorem view_scaled {t : ℝ} (ht : 0 < t) (v φ u : ℝ) (e₁ e₂ : DiskState) (Γ : Bool → ST3.LoopCollection) :
    view ((((t, v), scaleBoth (t ^ 2) ((e₁, e₂), φ)), Γ), u) = ((t, v), (rooted e₁ (u, Γ false), rooted e₂ (φ - u, Γ true))) := by
  have h2 : 0 < t ^ 2 := by positivity
  have e1 : ∀ e : DiskState, scaleDisk (t ^ 2)⁻¹ (scaleDisk (t ^ 2) e) = e := fun e => scale_back h2 e
  have e2 : ∀ (e : DiskState) (x : ℝ), boundaryLabel (scaleDisk (t ^ 2) e).2.2 (-1) x = boundaryLabel e.2.2 (-1) x := fun e x => label_scale h2 e _ x
  simp only [view, sideDisk, pairDisk, scaleBoth, rooted, Bool.false_eq_true, ite_false, ite_true, e1, e2]

instance unit_prob : IsProbabilityMeasure unitLaw := by
  have h : IsProbabilityMeasure (S05.K 2 1) := P101.K_prob P158.l44 (Or.inr rfl) one_pos
  unfold unitLaw; infer_instance

theorem measurable_weightOf {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun y : LoopDisk × LoopDisk => weight J (y.1.totalArea + y.2.totalArea) :=
  (measurable_weight hJ).comp ((measurable_totalArea.comp measurable_fst).add (measurable_totalArea.comp measurable_snd))

/-- Integration against the limit law. -/
theorem limit_integral {J : Set ℝ} (hJ : MeasurableSet J) {H : Seen → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂limitLaw J = ∫⁻ y, weight J (y.1.totalArea + y.2.totalArea) * H (place y) ∂unitLaw.prod unitLaw := by
  have m : Measurable fun y => H (place y) := hH.comp measurable_place
  rw [limitLaw, lintegral_map hH measurable_place, lintegral_withDensity_eq_lintegral_mul _ (measurable_weightOf hJ) m]
  rfl

/-- Two independent samples of a law which is the image of a product. -/
theorem two_samples {α ρ β : Type} [MeasurableSpace α] [MeasurableSpace ρ] [MeasurableSpace β] {μ : Measure α} {m : Measure ρ} {ν : Measure β}
    [SFinite μ] [SFinite m] [SFinite ν] {f : α → ρ → β} (hf : Measurable fun p : α × ρ => f p.1 p.2)
    (h : ∀ H : β → ℝ≥0∞, Measurable H → ∫⁻ y, H y ∂ν = ∫⁻ e, ∫⁻ r, H (f e r) ∂m ∂μ) {X : β × β → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ y, X y ∂ν.prod ν = ∫⁻ e₁, ∫⁻ e₂, ∫⁻ r₁, ∫⁻ r₂, X (f e₁ r₁, f e₂ r₂) ∂m ∂m ∂μ ∂μ := by
  rw [lintegral_prod _ hX.aemeasurable, h _ (Measurable.lintegral_prod_right' hX)]
  refine lintegral_congr fun e₁ => ?_
  have e : ∀ r₁, ∫⁻ y₂, X (f e₁ r₁, y₂) ∂ν = ∫⁻ e₂, ∫⁻ r₂, X (f e₁ r₁, f e₂ r₂) ∂m ∂μ := fun r₁ => h _ (hX.comp measurable_prodMk_left)
  simp_rw [e]
  have m1 : Measurable fun q : (ρ × α) × ρ => X (f e₁ q.1.1, f q.1.2 q.2) :=
    hX.comp ((hf.comp (measurable_const.prodMk measurable_fst.fst)).prodMk (hf.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact lintegral_lintegral_swap (Measurable.lintegral_prod_right' m1).aemeasurable

theorem limit_side {J : Set ℝ} (hJ : MeasurableSet J) {H : Seen → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂limitLaw J = ∫⁻ e₁, ∫⁻ e₂, ∫⁻ r₁, ∫⁻ r₂, weight J (diskArea e₁ + diskArea e₂) *
      H (place (rooted e₁ r₁, rooted e₂ r₂)) ∂unif.prod loops ∂unif.prod loops ∂diskLaw 2 1 ∂diskLaw 2 1 := by
  have mP : Measurable fun y : LoopDisk × LoopDisk => weight J (y.1.totalArea + y.2.totalArea) * H (place y) :=
    (measurable_weightOf hJ).mul (hH.comp measurable_place)
  rw [limit_integral hJ hH]
  exact two_samples (μ := diskLaw 2 1) (m := unif.prod loops) (f := rooted) measurable_rooted (fun H hH => unit_integral hH) mP

theorem window_side {a b : ℝ} {A : PairSample → ℝ≥0∞} (mA : Measurable A) : ∫⁻ z, A z ∂(S48.pairWindow a b) =
    ∫⁻ q, (Icc a b).indicator 1 q.1.1 * ∫⁻ Γ, A (q, Γ) ∂(Measure.pi fun _ : Bool => loops) ∂quantumPairLaw 2 criticalPalmConstant := by
  have hS : MeasurableSet {z : PairSample | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b} := measurable_fst.fst.fst measurableSet_Icc
  rw [S48.pairWindow, ← lintegral_indicator hS, decoratedPairLaw, lintegral_prod _ (mA.indicator hS).aemeasurable]
  refine lintegral_congr fun q => ?_
  by_cases hq : q.1.1 ∈ Icc a b
  · rw [indicator_of_mem hq, Pi.one_apply, one_mul]
    exact lintegral_congr fun Γ => indicator_of_mem (show (q, Γ) ∈ {z : PairSample | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b} from hq) _
  · rw [indicator_of_notMem hq, zero_mul, ← lintegral_zero (μ := Measure.pi fun _ : Bool => loops)]
    exact lintegral_congr fun Γ => indicator_of_notMem (show (q, Γ) ∉ {z : PairSample | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b} from hq) _

theorem place_rooted (e₁ e₂ : DiskState) (r₁ r₂ : ℝ × ST3.LoopCollection) : place (rooted e₁ r₁, rooted e₂ r₂) =
    ((1 / Real.sqrt (diskArea e₁ + diskArea e₂), (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁), (rooted e₁ r₁, rooted e₂ r₂)) := rfl

theorem inner_free {t : ℝ} (ht : 0 < t) (v : ℝ) {H : Seen → ℝ≥0∞} (hH : Measurable H) (e₁ e₂ : DiskState) :
    ∫⁻ φ, ∫⁻ Γ, ∫⁻ u, H (view ((((t, v), scaleBoth (t ^ 2) ((e₁, e₂), φ)), Γ), u)) ∂unif ∂(Measure.pi fun _ : Bool => loops) ∂phaseLaw =
      ∫⁻ r₁, ∫⁻ r₂, H ((t, v), (rooted e₁ r₁, rooted e₂ r₂)) ∂unif.prod loops ∂unif.prod loops := by
  obtain ⟨K, hK⟩ : ∃ K : (ℝ × ST3.LoopCollection) × (ℝ × ST3.LoopCollection) → ℝ≥0∞, ∀ r₁ r₂, K (r₁, r₂) = H ((t, v), (rooted e₁ r₁, rooted e₂ r₂)) :=
    ⟨fun q => H ((t, v), (rooted e₁ q.1, rooted e₂ q.2)), fun _ _ => rfl⟩
  have mK : Measurable K := by
    have : K = fun q => H ((t, v), (rooted e₁ q.1, rooted e₂ q.2)) := funext fun q => hK q.1 q.2
    rw [this]
    exact hH.comp (measurable_const.prodMk ((measurable_rooted.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_rooted.comp (measurable_const.prodMk measurable_snd))))
  have h := labels_free mK (fun r x Γ => by rw [hK, hK, rooted_fract])
  simp_rw [← hK]
  rw [← h]
  refine lintegral_congr fun φ => lintegral_congr fun Γ => lintegral_congr fun u => ?_
  rw [view_scaled ht, hK]

/-- The inner integrals agree for each pair of unit disks. -/
theorem inner_agree {a b : ℝ} (ha : 0 < a) {H : Seen → ℝ≥0∞} (hH : Measurable H) (e₁ e₂ : DiskState) :
    weight (Icc a b) (diskArea e₁ + diskArea e₂) * ∫⁻ φ, ∫⁻ Γ, ∫⁻ u, H (view ((((1 / Real.sqrt (diskArea e₁ + diskArea e₂),
          (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁),
        scaleBoth ((1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2) ((e₁, e₂), φ)), Γ), u)) ∂unif ∂(Measure.pi fun _ : Bool => loops) ∂phaseLaw =
      ∫⁻ r₁, ∫⁻ r₂, weight (Icc a b) (diskArea e₁ + diskArea e₂) * H (place (rooted e₁ r₁, rooted e₂ r₂)) ∂unif.prod loops ∂unif.prod loops := by
  simp_rw [place_rooted]
  generalize hS : diskArea e₁ + diskArea e₂ = S
  by_cases hw : 1 / Real.sqrt S ∈ Icc a b
  · have ht : 0 < 1 / Real.sqrt S := ha.trans_le hw.1
    rw [inner_free ht _ hH]
    have hwt : weight (Icc a b) S ≠ ⊤ := by
      unfold weight; rw [indicator_of_mem hw, Pi.one_apply, mul_one]; exact ENNReal.ofReal_ne_top
    simp_rw [lintegral_const_mul' _ _ hwt]
  · have : weight (Icc a b) S = 0 := by unfold weight; rw [indicator_of_notMem hw, mul_zero]
    simp only [this, zero_mul, lintegral_zero]

theorem window_view {a b : ℝ} (ha : 0 < a) {H : Seen → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H (view q) ∂(S48.pairWindow a b).prod unif = ∫⁻ e₁, ∫⁻ e₂, weight (Icc a b) (diskArea e₁ + diskArea e₂) *
      ∫⁻ φ, ∫⁻ Γ, ∫⁻ u, H (view ((((1 / Real.sqrt (diskArea e₁ + diskArea e₂),
          (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁),
        scaleBoth ((1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2) ((e₁, e₂), φ)), Γ), u)) ∂unif ∂(Measure.pi fun _ : Bool => loops) ∂phaseLaw
      ∂diskLaw 2 1 ∂diskLaw 2 1 := by
  have hJ0 : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  have hf : IsFiniteMeasure (scaleLaw (Icc a b)) := scaleLaw_finite measurableSet_Icc ha subset_rfl
  have mHv : Measurable fun q : PairSample × ℝ => H (view q) := hH.comp measurable_view
  have mA : Measurable fun z : PairSample => ∫⁻ u, H (view (z, u)) ∂unif := Measurable.lintegral_prod_right' mHv
  have mF : Measurable fun q : QuantumPair => ∫⁻ Γ, ∫⁻ u, H (view ((q, Γ), u)) ∂unif ∂(Measure.pi fun _ : Bool => loops) :=
    Measurable.lintegral_prod_right' mA
  rw [lintegral_prod _ mHv.aemeasurable, window_side mA]
  exact pair_disks measurableSet_Icc hJ0 hf mF

/-- **The window law seen through its two side disks.** -/
theorem view_law {a b : ℝ} (ha : 0 < a) : ((S48.pairWindow a b).prod unif).map view = limitLaw (Icc a b) := by
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  rw [lintegral_map hH measurable_view, window_view ha hH, limit_side measurableSet_Icc hH]
  exact lintegral_congr fun e₁ => lintegral_congr fun e₂ => inner_agree ha hH e₁ e₂

end CriticalFK.P494
