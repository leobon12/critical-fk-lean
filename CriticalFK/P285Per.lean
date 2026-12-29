import CriticalFK.P285Inten

/-! P285, 12: the perimeter of the state is the sum of the lengths (from `Seen` in `Q3_chain`); the coordinates of a bead
with length 1; the law of a bead as an image of `lam P`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

variable {γ : ℝ}

/-- The boundary measure of the state carries the perimeter. -/
def Per (γ : ℝ) (h : HField) : Prop := ((st γ h).2.2 : Measure ℂ) univ = len γ .left h + len γ .right h

theorem measurableSet_per (γ : ℝ) : MeasurableSet {h | Per γ h} :=
  measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp (measurable_st γ).snd.snd)) ((measurable_len γ .left).add (measurable_len γ .right))

theorem scl_mass (s l : ℝ) (d : S04.DiskState) :
    ((scl s l d).2.2 : Measure ℂ) univ = ENNReal.ofReal l * (d.2.2 : Measure ℂ) univ := by
  show ((l.toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) univ = _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply]; rfl

theorem per_shift (γ : ℝ) (h : HField) (c : ℝ) : Per γ (shift h c) ↔ Per γ h := by
  unfold Per
  rw [st_shift, scl_mass, len_shift, len_shift, ← mul_add]
  exact ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

theorem ae_per (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) : ∀ᵐ h ∂beadLaw γ (beadWeight γ), Per γ h := by
  have := sigmaFinite_beadLaw hL hγ
  have hix := (ix_mem hγ).1
  have h1 : ∀ᵐ r ∂chainBy γ (chainWeight γ) .left 1, ∀ n q, r n = some q → Per γ q.2 := by
    filter_upwards [((hC γ hγ).2.2.1 .left 1 one_pos).2.2, ae_nic_by hL hγ .left 1] with r hr H n q hq
    have h2 := ((hr.1.1 n q hq).2.2).2
    rwa [state_eq_st (H n q hq)] at h2
  rw [chainBy_eq hγ, Real.one_rpow, mul_one, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hix).ne'] at h1
  replace h1 := (ae_map_iff (measurable_fit γ .left 1).aemeasurable (measurableSet_beads (measurableSet_per γ))).1 h1
  rw [ae_withDensity_iff (measurable_den γ .left)] at h1
  have mF : Measurable ({h | Per γ h}ᶜ.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator (measurableSet_per γ).compl
  have h3 := campbell_gen (beadLaw γ (beadWeight γ)) mF
  rw [← chainLaw_eq, lintegral_indicator_one (measurableSet_per γ).compl] at h3
  have h4 : ∫⁻ r, ∑' m, (r m).elim 0 (fun p : ℝ × HField => if p.1 ≤ 1 then {h | Per γ h}ᶜ.indicator (1 : HField → ℝ≥0∞) p.2 else 0)
      ∂chainLaw γ (chainWeight γ) = ∫⁻ _, 0 ∂chainLaw γ (chainWeight γ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [h1, ae_den hL hγ .left] with r a1 a2
    refine ENNReal.tsum_eq_zero.2 fun m => ?_
    cases h : r m with
    | none => rfl
    | some p =>
      by_cases hp : p.1 ≤ 1
      · have h5 := a1 a2.1 m (p.1, shift p.2 (2 / γ * Real.log (1 / (chainLen γ .left (upTo 1 r)).toReal))) (by
          rw [fit_apply, h]; simp only [Option.elim_some, hp, ite_true])
        have h6 : Per γ p.2 := (per_shift γ _ _).1 h5
        simp [h6]
      · simp [hp]
  rw [h4, lintegral_zero] at h3
  exact ae_iff.2 h3.symm

/-- A property which does not see constants passes to the beads with length 1. -/
theorem ae_one (hL : Q3_lengths) (hγ : Near γ) (s : Side) {S : Set HField} (hS : MeasurableSet S)
    (hinv : ∀ h c, shift h c ∈ S ↔ h ∈ S) (h : ∀ᵐ x ∂beadLaw γ (beadWeight γ), x ∈ S) :
    ∀ᵐ x ∂beadBy γ (beadWeight γ) s 1, x ∈ S := by
  have mp : Measurable fun l : ℝ => ENNReal.ofReal (l ^ (-1 - ix γ)) := by fun_prop
  have h1 := lintegral_beadLaw hL hγ s (F := fun _ => 1) measurable_const
  have h2 := lintegral_beadLaw hL hγ s (F := Sᶜ.indicator 1) (measurable_one.indicator hS.compl)
  have e : ∀ c : ℝ, (fun h : HField => Sᶜ.indicator (1 : HField → ℝ≥0∞) (shift h c)) = Sᶜ.indicator 1 := by
    intro c; funext h
    have := hinv h c
    by_cases hh : h ∈ S <;> simp [this, hh]
  simp only [e] at h2
  rw [lintegral_indicator_one hS.compl, lintegral_indicator_one hS.compl, lintegral_mul_const _ mp] at h2
  rw [lintegral_mul_const _ mp, lintegral_const, one_mul, beadLaw_univ hL hγ] at h1
  have h3 : beadLaw γ (beadWeight γ) Sᶜ = 0 := h
  rw [h3] at h2
  rcases mul_eq_zero.1 h2.symm with h4 | h4
  · rw [h4, zero_mul] at h1; exact absurd h1 (by simp)
  · exact h4

theorem ae_fine (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) (s : Side) (g : BeadTest) :
    ∀ᵐ h ∂beadBy γ (beadWeight γ) s 1, Fine g.cut s (co γ g h) := by
  filter_upwards [ae_good_one hL hγ s, ae_one hL hγ s (measurableSet_per γ) (per_shift γ) (ae_per hL hC hγ)] with h h1 h2
  refine ⟨?_, ?_, fun p σ R hR hlt => ?_⟩
  · show pr s (sideLens γ h) = 1
    rw [pr_sideLens, h1.2, ENNReal.toReal_one]
  · show 0 < pr s.opp (sideLens γ h)
    rw [pr_sideLens]; exact ENNReal.toReal_pos (h1.1 _).1.ne' (h1.1 _).2.ne
  · show tst g (st γ h) (p, (σ, R)) = 0
    rw [tst_apply]
    refine g.small _ _ (le_trans (le_of_eq ?_) hlt.le)
    have h3 : ((st γ h).2.2 : Measure ℂ) univ = _ := h2
    show (((scl σ R (st γ h)).2.2 : Measure ℂ) univ).toReal = ((len γ .left h).toReal + (len γ .right h).toReal) * R
    rw [scl_mass, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_add (h1.1 _).2.ne (h1.1 _).2.ne, mul_comm]

theorem measurableSet_fine (cut : ℝ) (s : Side) : MeasurableSet {y : Pt | Fine cut s y} :=
  (measurableSet_eq_fun ((continuous_pr s).measurable.comp measurable_snd) measurable_const).inter
    ((measurableSet_lt measurable_const ((continuous_pr s.opp).measurable.comp measurable_snd)).inter (measurableSet_van cut))

/-! ## One probability space -/

variable {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The law of the coordinates of a bead with length 1. -/
def unit (γ : ℝ) (g : BeadTest) (s : Side) : Measure Pt := (mass γ s)⁻¹ • (beadBy γ (beadWeight γ) s 1).map (co γ g)

theorem unit_prob (hL : Q3_lengths) (hγ : Near γ) (g : BeadTest) (s : Side) : IsProbabilityMeasure (unit γ g s) := by
  constructor
  unfold unit
  rw [Measure.smul_apply, Measure.map_apply (measurable_co γ g) MeasurableSet.univ, preimage_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (fun h => (mass_pos hL hγ s).ne' (by rw [h]; rfl)) (mass_top hL hγ s)

theorem unit_mass (hL : Q3_lengths) (hγ : Near γ) (g : BeadTest) (s : Side) :
    (beadBy γ (beadWeight γ) s 1).map (co γ g) = mass γ s • unit γ g s := by
  unfold unit
  rw [smul_smul, ENNReal.mul_inv_cancel (fun h => (mass_pos hL hγ s).ne' (by rw [h]; rfl)) (mass_top hL hγ s), one_smul]

theorem measurable_act (k l : ℝ) : Measurable (act k l) :=
  (continuous_act'.comp ((continuous_const (y := (k * Real.log l, l))).prodMk continuous_id)).measurable

theorem map_co (hL : Q3_lengths) (hγ : Near γ) (g : BeadTest) (s : Side) {ξ : Ω → Pt} (hξ : Measurable ξ)
    (h : P.map ξ = unit γ g s) :
    (beadLaw γ (beadWeight γ)).map (co γ g) = (lam P).map (bd (2 / γ) (mass γ s).toReal (ix γ) ξ) := by
  have mb := measurable_bd (2 / γ) (mass γ s).toReal (ix γ) hξ
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_co γ g), lintegral_map hF mb, lam,
    lintegral_prod (fun z => F (bd (2 / γ) (mass γ s).toReal (ix γ) ξ z)) (hF.comp mb).aemeasurable]
  refine (lintegral_beadLaw hL hγ s (hF.comp (measurable_co γ g))).trans ?_
  have mA : ∀ l : ℝ, Measurable fun y => F (act (2 / γ) l y) := fun l => hF.comp (measurable_act _ _)
  have h1 : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-1 - ix γ)) *
      ∫⁻ h, (F ∘ co γ g) (shift h (2 / γ * Real.log l)) ∂beadBy γ (beadWeight γ) s 1 =
      mass γ s * (ENNReal.ofReal (l ^ (-1 - ix γ)) * ∫⁻ ω, F (act (2 / γ) l (ξ ω)) ∂P) := by
    intro l hl
    have hl : 0 < l := hl
    have h2 : ∫⁻ h, (F ∘ co γ g) (shift h (2 / γ * Real.log l)) ∂beadBy γ (beadWeight γ) s 1 =
        ∫⁻ y, F (act (2 / γ) l y) ∂(beadBy γ (beadWeight γ) s 1).map (co γ g) := by
      rw [lintegral_map (mA l) (measurable_co γ g)]
      exact lintegral_congr fun h => by rw [Function.comp_apply, co_shift (near_pos hγ) g hl]
    rw [h2, unit_mass hL hγ g s, lintegral_smul_measure, ← h, lintegral_map (mA l) hξ, smul_eq_mul]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_const_mul' _ _ (mass_top hL hγ s)]
  have h3 := lintegral_size (mass_pos hL hγ s) (ix_mem hγ).1 fun l => ∫⁻ ω, F (act (2 / γ) l (ξ ω)) ∂P
  rw [mass_coe hL hγ s] at h3
  exact h3.symm

/-- **The chain and the driving process give the same integrals.** -/
theorem integral_chainLaw (hL : Q3_lengths) (hγ : Near γ) (g : BeadTest) (s t : Side) {ξ : Ω → Pt} (hξ : Measurable ξ)
    (h : P.map ξ = unit γ g s) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    ∫ r, Ph f T (2 / γ) (ix γ) s t (cos γ g r) ∂chainLaw γ (chainWeight γ) =
      ∫ r, Ph f T (2 / γ) (ix γ) s t (cut1 (bd (2 / γ) (mass γ s).toReal (ix γ) ξ) r) ∂poissonSeq (drv P) := by
  have i1 := sigmaFinite_beadLaw hL hγ
  have mb := measurable_bd (2 / γ) (mass γ s).toReal (ix γ) hξ
  have i2 : SigmaFinite ((lam P).map (bd (2 / γ) (mass γ s).toReal (ix γ) ξ)) := by
    rw [← map_co hL hγ g s hξ h]
    refine SigmaFinite.of_map _ (f := fun y : Pt => y.2.1) measurable_snd.fst.aemeasurable ?_
    rw [Measure.map_map measurable_snd.fst (measurable_co γ g)]
    have e : (beadLaw γ (beadWeight γ)).map ((fun y : Pt => y.2.1) ∘ co γ g) =
        (volume.restrict (Ioi 0)).withDensity fun l => mass γ .left * ENNReal.ofReal (l ^ (-1 - ix γ)) := by
      refine Measure.ext_of_lintegral _ fun F hF => ?_
      have mp : Measurable fun l : ℝ => ENNReal.ofReal (l ^ (-1 - ix γ)) := by fun_prop
      rw [lintegral_map hF (measurable_snd.fst.comp (measurable_co γ g)),
        lintegral_withDensity_eq_lintegral_mul _ (mp.const_mul _) hF]
      refine (lintegral_len hL hγ .left hF).trans ?_
      rw [← lintegral_const_mul' _ _ (mass_top hL hγ _)]
      exact lintegral_congr fun l => by simp only [Pi.mul_apply]; ring
    rw [e]
    exact SigmaFinite.withDensity_of_ne_top' fun l => ENNReal.mul_ne_top (mass_top hL hγ _) ENNReal.ofReal_ne_top
  have e : ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (beadWeight γ))).map (Prod.map id (co γ g)) =
      (drv P).map (Prod.map id (bd (2 / γ) (mass γ s).toReal (ix γ) ξ)) := by
    rw [drv, ← Measure.map_prod_map _ _ measurable_id (measurable_co γ g), ← Measure.map_prod_map _ _ measurable_id mb,
      map_co hL hγ g s hξ h]
  have i3 : SigmaFinite ((drv P).map (Prod.map id (bd (2 / γ) (mass γ s).toReal (ix γ) ξ))) := by
    rw [drv, ← Measure.map_prod_map _ _ measurable_id mb, Measure.map_id]; infer_instance
  rw [chainLaw_eq]
  exact integral_im (measurable_id.prodMap (measurable_co γ g)) (measurable_id.prodMap mb) e i3
    (measurable_Ph hf T (2 / γ) (ix γ) s t) (Ph_inv f T (2 / γ) (ix γ) s t)

end CriticalFK.P285
