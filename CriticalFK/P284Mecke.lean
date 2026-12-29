import CriticalFK.P284Small

/-! P284: one bead taken out of the Poisson list (Mecke's formula): the law of the two lengths has the null sets of the area in the quadrant. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ b : ℝ} {ν : Measure HField}

theorem lam_add (γ : ℝ) (s : Side) {u : ℝ} (N : Measure (ℝ × HField)) {x : ℝ × HField} (hx : x.1 ≤ u) :
    lam γ s u (N + Measure.dirac x) = lam γ s u N + len γ s x.2 := by
  unfold lam
  rw [lintegral_add_measure, lintegral_dirac' _ (measurable_term γ s u), ite_eq_left hx]

theorem two_add {u : ℝ} {r : RawChain HField} (H : Full γ r) {x : ℝ × HField} (hx : x.1 ≤ u) (hk : Ok γ x.2) :
    two γ u (pointMeasure r + Measure.dirac x) = chainLens γ (upTo u r) + sideLens γ x.2 := by
  have h1 : ∀ s, lam γ s u (pointMeasure r) ≠ ⊤ := fun s => by rw [← chainLen_lam]; exact (H.len_lt s u).ne
  unfold two chainLens sideLens
  rw [lam_add γ _ _ hx, lam_add γ _ _ hx, ENNReal.toReal_add (h1 _) (hk.1 _).2.ne, ENNReal.toReal_add (h1 _) (hk.1 _).2.ne, chainLen_lam, chainLen_lam]
  rfl

theorem Full.count {r : RawChain HField} (H : Full γ r) {u : ℝ} (hu : 0 < u) : pointMeasure r {q | q.1 ≤ u} = ⊤ := by
  by_contra hne
  rw [S04J0.pointMeasure_apply _ (measurableSet_le measurable_fst measurable_const)] at hne
  refine H.infinite hu ((ENNReal.finite_const_le_of_tsum_ne_top hne one_ne_zero).subset fun n hn => ?_)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (show (upTo u r n).isSome from hn)
  obtain ⟨h1, h2⟩ := upTo_some.1 hq
  show (1 : ℝ≥0∞) ≤ _
  simp [h1, indicator, h2]

/-- Labels at most `u`. -/
def low (u : ℝ) (x : ℝ) : ℝ≥0∞ := (Iic u).indicator 1 x

theorem measurable_low (u : ℝ) : Measurable (low u) := measurable_one.indicator measurableSet_Iic

theorem low_mass {r : RawChain HField} (H : Full γ r) {u : ℝ} (hu : 0 < u) : ∫⁻ x, low u x.1 ∂pointMeasure r = ⊤ := by
  rw [← H.count hu]
  exact lintegral_indicator_one (μ := pointMeasure r) (s := {q : ℝ × HField | q.1 ≤ u}) (measurableSet_le measurable_fst measurable_const)

theorem low_vol (u : ℝ) : ∫⁻ l in Ioi 0, low u l = ENNReal.ofReal u := (lintegral_indicator_one measurableSet_Iic).trans vol_Iic

theorem measurable_sum (γ u : ℝ) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) :
    Measurable fun q : HField × RawChain HField => J (chainLens γ (upTo u q.2) + sideLens γ q.1) :=
  mJ.comp ((((measurable_chainLens γ).comp (measurable_upTo' u)).comp measurable_snd).add ((measurable_sideLens' γ).comp measurable_fst))

theorem measurable_sum' (γ u : ℝ) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) (v : ℝ × ℝ) :
    Measurable fun r : RawChain HField => J (chainLens γ (upTo u r) + v) :=
  mJ.comp (((measurable_chainLens γ).comp (measurable_upTo' u)).add_const v)

/-- All points counted. -/
theorem take_left [SigmaFinite ν] (B : BD γ b ν) {u : ℝ} (hu : 0 < u) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) :
    ∫⁻ r, ∫⁻ x, low u x.1 * J (two γ u (pointMeasure r)) ∂pointMeasure r ∂PP ν = ⊤ * ∫⁻ r, J (chainLens γ (upTo u r)) ∂PP ν := by
  rw [← lintegral_const_mul (f := fun r => J (chainLens γ (upTo u r))) _ (mJ.comp ((measurable_chainLens γ).comp (measurable_upTo' u)))]
  refine lintegral_congr_ae ((ae_full B).mono fun r hr => ?_)
  refine (lintegral_mul_const (f := fun x : ℝ × HField => low u x.1) _ ((measurable_low u).comp measurable_fst)).trans ?_
  rw [low_mass hr hu]
  exact congrArg (fun p => ⊤ * J p) (lens_two γ u r).symm

/-- One point added. -/
theorem take_right [SigmaFinite ν] (B : BD γ b ν) (u : ℝ) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) :
    ∫⁻ x, ∫⁻ r, low u x.1 * J (two γ u (pointMeasure r + Measure.dirac x)) ∂PP ν ∂S04J0.labelled ν =
      ∫⁻ x, low u x.1 * ∫⁻ r, J (chainLens γ (upTo u r) + sideLens γ x.2) ∂PP ν ∂S04J0.labelled ν := by
  have hok : ∀ᵐ x ∂S04J0.labelled ν, Ok γ x.2 := Measure.quasiMeasurePreserving_snd.ae B.ok
  refine lintegral_congr_ae (hok.mono fun x hx => ?_)
  by_cases hx1 : x.1 ≤ u
  · have h1 : ∀ᵐ r ∂PP ν, low u x.1 * J (two γ u (pointMeasure r + Measure.dirac x)) = low u x.1 * J (chainLens γ (upTo u r) + sideLens γ x.2) :=
      (ae_full B).mono fun r hr => by rw [two_add hr hx1 hx]
    exact (lintegral_congr_ae h1).trans (lintegral_const_mul _ (measurable_sum' γ u mJ (sideLens γ x.2)))
  · have h0 : low u x.1 = 0 := indicator_of_notMem (by exact hx1) _
    simp only [h0, zero_mul, lintegral_zero]

theorem take_prod [SigmaFinite ν] (u : ℝ) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) :
    ∫⁻ x, low u x.1 * ∫⁻ r, J (chainLens γ (upTo u r) + sideLens γ x.2) ∂PP ν ∂S04J0.labelled ν =
      ENNReal.ofReal u * ∫⁻ r, ∫⁻ h, J (chainLens γ (upTo u r) + sideLens γ h) ∂ν ∂PP ν := by
  have m1 : Measurable fun h : HField => ∫⁻ r, J (chainLens γ (upTo u r) + sideLens γ h) ∂PP ν := (measurable_sum γ u mJ).lintegral_prod_right'
  refine (lintegral_prod_mul (f := low u) (g := fun h => ∫⁻ r, J (chainLens γ (upTo u r) + sideLens γ h) ∂PP ν) (measurable_low u).aemeasurable m1.aemeasurable).trans ?_
  rw [low_vol]
  exact congrArg _ (lintegral_lintegral_swap (μ := ν) (ν := PP ν) (f := fun h r => J (chainLens γ (upTo u r) + sideLens γ h)) (measurable_sum γ u mJ).aemeasurable)

theorem take_all [SigmaFinite ν] (B : BD γ b ν) {u : ℝ} (hu : 0 < u) {J : ℝ × ℝ → ℝ≥0∞} (mJ : Measurable J) :
    ⊤ * ∫⁻ r, J (chainLens γ (upTo u r)) ∂PP ν = ENNReal.ofReal u * ∫⁻ r, ∫⁻ h, J (chainLens γ (upTo u r) + sideLens γ h) ∂ν ∂PP ν := by
  have mF : Measurable (Function.uncurry fun (x : ℝ × HField) (N : Measure (ℝ × HField)) => low u x.1 * J (two γ u N)) :=
    ((measurable_low u).comp (measurable_fst.comp measurable_fst)).mul (mJ.comp ((measurable_two γ u).comp measurable_snd))
  have h := POIA.mecke (S04J0.isPoisson_poissonSeq (S04J0.labelled ν)) S04J0.measurable_pointMeasure.aemeasurable mF
  exact (take_left B hu mJ).symm.trans (h.trans ((take_right B u mJ).trans (take_prod u mJ)))

/-- **One bead taken out.** -/
theorem take_out [SigmaFinite ν] (B : BD γ b ν) {u : ℝ} (hu : 0 < u) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ⊤ * PP ν {r | chainLens γ (upTo u r) ∈ A} = ENNReal.ofReal u * ∫⁻ r, ν {h | chainLens γ (upTo u r) + sideLens γ h ∈ A} ∂PP ν := by
  have h := take_all B hu (J := A.indicator 1) (measurable_one.indicator hA)
  have e1 : ∫⁻ r, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (chainLens γ (upTo u r)) ∂PP ν = PP ν {r | chainLens γ (upTo u r) ∈ A} :=
    lintegral_indicator_one (μ := PP ν) (s := {r | chainLens γ (upTo u r) ∈ A}) (((measurable_chainLens γ).comp (measurable_upTo' u)) hA)
  have e2 : ∀ r, ∫⁻ h, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (chainLens γ (upTo u r) + sideLens γ h) ∂ν = ν {h | chainLens γ (upTo u r) + sideLens γ h ∈ A} := fun r =>
    lintegral_indicator_one (μ := ν) (s := {h | chainLens γ (upTo u r) + sideLens γ h ∈ A}) (((measurable_sideLens' γ).const_add _) hA)
  simp only [e1, e2] at h
  exact h

/-- No mass on null sets. -/
theorem lawL_ac [SigmaFinite ν] (B : BD γ b ν) (hac : ν.map (sideLens γ) ≪ volume) : lawL γ ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [lawL_apply hA, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun u hu => ?_, lintegral_zero]
  have h := take_out B hu hA
  have h1 : ∀ r, ν {h | chainLens γ (upTo u r) + sideLens γ h ∈ A} = 0 := fun r => by
    have m1 : Measurable fun p : ℝ × ℝ => chainLens γ (upTo u r) + p := measurable_const_add _
    have h2 : volume ((fun p : ℝ × ℝ => chainLens γ (upTo u r) + p) ⁻¹' A) = 0 := by rw [measure_preimage_add]; exact h0
    have h3 := hac h2
    rwa [Measure.map_apply (measurable_sideLens' γ) (m1 hA)] at h3
  simp only [h1, lintegral_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left ENNReal.top_ne_zero

/-- The lengths vanish as `u → 0`. -/
theorem Full.tendsto {r : RawChain HField} (H : Full γ r) (s : Side) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (h1 : ∀ k, u k ≤ 1) :
    Tendsto (fun k => chainLen γ s (upTo (u k) r)) atTop (𝓝 0) := by
  let tm : ℝ → ℕ → ℝ≥0∞ := fun v n => (r n).elim 0 fun q => if q.1 ≤ v then len γ s q.2 else 0
  have e : ∀ v, chainLen γ s (upTo v r) = ∫⁻ n, tm v n ∂Measure.count := fun v => by
    rw [chainLen_upTo, lintegral_count]
  have none' : ∀ v n, r n = none → tm v n = 0 := fun v n h => by simp [tm, h]
  have some' : ∀ v n q, r n = some q → tm v n = if q.1 ≤ v then len γ s q.2 else 0 := fun v n q h => by simp [tm, h]
  have bd : ∀ k n, tm (u k) n ≤ tm 1 n := fun k n => by
    cases h : r n with
    | none => rw [none' _ _ h, none' _ _ h]
    | some q =>
      rw [some' _ _ _ h, some' _ _ _ h]
      by_cases h2 : q.1 ≤ u k
      · rw [ite_eq_left h2, ite_eq_left (h2.trans (h1 k))]
      · rw [ite_eq_right h2]; exact zero_le
  have lim : ∀ n, Tendsto (fun k => tm (u k) n) atTop (𝓝 0) := fun n => by
    cases h : r n with
    | none => exact tendsto_const_nhds.congr fun k => (none' _ _ h).symm
    | some q =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually_lt_const (H.mark n q.1 q.2 h).1] with k hk
      rw [some' _ _ _ h, ite_eq_right (not_le.2 hk)]
  have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (F := fun k n => tm (u k) n) (f := fun _ => 0) (tm 1)
    (fun k => measurable_of_countable _) (fun k => .of_forall (bd k)) (by rw [← e]; exact (H.len_lt s 1).ne) (.of_forall lim)
  rw [lintegral_zero] at h
  exact h.congr fun k => (e _).symm

/-- **Every set of positive area in the quadrant has positive mass.** -/
theorem lawL_pos [SigmaFinite ν] (B : BD γ b ν) (hpos : volume.restrict quadrant ≪ ν.map (sideLens γ)) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hQ : A ⊆ quadrant) (h0 : lawL γ ν A = 0) : volume A = 0 := by
  have mA : ∀ v : ℝ × ℝ, MeasurableSet ((fun p : ℝ × ℝ => v + p) ⁻¹' A) := fun v => measurable_const_add v hA
  have m0 : Measurable fun u : ℝ => PP ν {r | chainLens γ (upTo u r) ∈ A} :=
    measurable_measure_prodMk_left (((measurable_chainLens γ).comp measurable_upTo) hA)
  rw [lawL_apply hA, lintegral_eq_zero_iff m0] at h0
  have h1 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 < u ∧ ∀ᵐ r ∂PP ν, volume ((fun p => chainLens γ (upTo u r) + p) ⁻¹' A ∩ quadrant) = 0 := by
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with u h2 hu
    refine ⟨hu, ?_⟩
    have h3 := take_out B hu hA
    rw [show PP ν {r | chainLens γ (upTo u r) ∈ A} = 0 from h2, mul_zero] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_left (ENNReal.ofReal_pos.2 hu).ne'
    have mE : MeasurableSet {q : RawChain HField × HField | chainLens γ (upTo u q.1) + sideLens γ q.2 ∈ A} :=
      ((((measurable_chainLens γ).comp (measurable_upTo' u)).comp measurable_fst).add ((measurable_sideLens' γ).comp measurable_snd)) hA
    have h4' := (lintegral_eq_zero_iff (f := fun r : RawChain HField => ν {h | chainLens γ (upTo u r) + sideLens γ h ∈ A}) (measurable_measure_prodMk_left mE)).1 h4
    filter_upwards [h4'] with r hr
    have h5 : ν.map (sideLens γ) ((fun p => chainLens γ (upTo u r) + p) ⁻¹' A) = 0 := by
      rw [Measure.map_apply (measurable_sideLens' γ) (mA _)]; exact hr
    have h6 := hpos h5
    rwa [Measure.restrict_apply (mA _)] at h6
  have h2 : ∀ k : ℕ, ∃ u : ℝ, u ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧
      ∀ᵐ r ∂PP ν, volume ((fun p => chainLens γ (upTo u r) + p) ⁻¹' A ∩ quadrant) = 0 := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h3 : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))), u ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧
        ∀ᵐ r ∂PP ν, volume ((fun p => chainLens γ (upTo u r) + p) ⁻¹' A ∩ quadrant) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) h1)] with u a c using ⟨a, c.2⟩
    have : NeZero (volume.restrict (Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)))) := ⟨by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.2 hk).ne'⟩
    exact h3.exists
  choose u hu hr using h2
  obtain ⟨r, hr1, hF⟩ := ((ae_all_iff.2 hr).and (ae_full B)).exists
  have hu0 : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun k => (hu k).1.le) (fun k => (hu k).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu1 : ∀ k, u k ≤ 1 := fun k => (hu k).2.le.trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hv : ∀ s, Tendsto (fun k => (chainLen γ s (upTo (u k) r)).toReal) atTop (𝓝 0) := fun s => by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hF.tendsto s hu0 hu1)
    rw [ENNReal.toReal_zero] at this
    exact this
  have hsub : A ⊆ ⋃ k, (fun p => -chainLens γ (upTo (u k) r) + p) ⁻¹' ((fun p => chainLens γ (upTo (u k) r) + p) ⁻¹' A ∩ quadrant) := fun p hp => by
    obtain ⟨p1, p2⟩ := hQ hp
    obtain ⟨k, k1, k2⟩ := (((hv .left).eventually_lt_const p1).and ((hv .right).eventually_lt_const p2)).exists
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · show chainLens γ (upTo (u k) r) + (-chainLens γ (upTo (u k) r) + p) ∈ A
      rw [add_neg_cancel_left]; exact hp
    · refine ⟨?_, ?_⟩
      · show 0 < -(chainLen γ .left (upTo (u k) r)).toReal + p.1
        linarith
      · show 0 < -(chainLen γ .right (upTo (u k) r)).toReal + p.2
        linarith
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add]; exact hr1 k

end CriticalFK.P284
