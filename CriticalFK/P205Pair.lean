import CriticalFK.S10DefsField
import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N28_4Seeds
import IGBlueprint.Lib.N28_4FinFld

/-! U6.1e, part 2: the plane field modulo the period as `X + Y`, with `X` the zero-boundary field
of `U` and `Y` independent and harmonic on `U`; the field `X - Y + 2c` has the same law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P205
open S10 IGBlueprint.Lib LQGMetric InteractingSLE.GFF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The character of a centred Gaussian variable is real. -/
theorem centred_char [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hm : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, cis (Z ω) ∂P = ((Real.exp (-(Var[Z; P] / 2)) : ℝ) : ℂ) := by
  have e1 : ∫ ω, cis (Z ω) ∂P = charFun (P.map Z) 1 := by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    simp [cis]
  rw [e1, hZ.map_eq_gaussianReal, charFun_gaussianReal, hm,
    Real.coe_toNNReal _ (variance_nonneg _ _), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem conj_cis (x : ℝ) : (starRingEnd ℂ) (cis x) = cis (-x) := by
  unfold cis
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem measurable_add_plane {X Y : Ω → PlaneField} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => X ω + Y ω := measurable_distOn_iff.2 fun φ =>
  ((measurable_distOn_apply φ).comp hX).add ((measurable_distOn_apply φ).comp hY)

theorem measurable_sub_plane {X Y : Ω → PlaneField} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => X ω - Y ω := measurable_distOn_iff.2 fun φ =>
  ((measurable_distOn_apply φ).comp hX).sub ((measurable_distOn_apply φ).comp hY)

theorem measurable_shift_plane (c : ℝ) : Measurable fun g : PlaneField => shift g c :=
  N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)

/-- Reflection of the independent part. -/
theorem reflected_law [IsProbabilityMeasure P] {X Y : Ω → PlaneField} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y P)
    (hG : ∀ φ : PlaneTest, HasGaussianLaw (fun ω => X ω φ) P)
    (h0 : ∀ φ : PlaneTest, ∫ ω, X ω φ ∂P = 0) {r : ℝ} (hr : 0 < r)
    (hl : IsWPField (P.map fun ω => reduceField r (X ω + Y ω))) (c : ℝ) :
    IsWPField (P.map fun ω => reduceField r (shift (X ω - Y ω) (2 * c))) := by
  have hm1 : Measurable fun ω => reduceField r (X ω + Y ω) :=
    (N21_2.measurable_reduce r).comp (measurable_add_plane hX hY)
  have hm2 : Measurable fun ω => reduceField r (shift (X ω - Y ω) (2 * c)) :=
    (N21_2.measurable_reduce r).comp
      ((measurable_shift_plane _).comp (measurable_sub_plane hX hY))
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).2 inferInstance, fun φ hφ => ?_⟩
  have h := hl.2 φ hφ
  rw [integral_map hm1.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable] at h
  rw [integral_map hm2.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  simp only [N21_2.character_reduce hr hφ] at h ⊢
  have hcm : Measurable cis := N21_2.continuous_cis.measurable
  have hXφ : Measurable fun ω => X ω φ := (measurable_distOn_apply φ).comp hX
  have hYφ : Measurable fun ω => Y ω φ := (measurable_distOn_apply φ).comp hY
  have hi : IndepFun (fun ω => X ω φ) (fun ω => Y ω φ) P :=
    hXY.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)
  have e1 : ∫ ω, cis ((X ω + Y ω) φ) ∂P = (∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (Y ω φ) ∂P := by
    have := (hi.comp hcm hcm).integral_mul_eq_mul_integral
      (hcm.comp hXφ).aestronglyMeasurable (hcm.comp hYφ).aestronglyMeasurable
    refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) this
    show cis (X ω φ + Y ω φ) = _
    rw [N21_2.cis_add]; rfl
  have e2 : ∫ ω, cis ((shift (X ω - Y ω) (2 * c)) φ) ∂P =
      cis (2 * c * mass φ) * ((∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (-(Y ω φ)) ∂P) := by
    have hn : Measurable fun x : ℝ => cis (-x) := hcm.comp measurable_neg
    have := (hi.comp hcm hn).integral_mul_eq_mul_integral
      (hcm.comp hXφ).aestronglyMeasurable (hn.comp hYφ).aestronglyMeasurable
    refine Eq.trans ?_ (congrArg (cis (2 * c * mass φ) * ·) this)
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    show cis (shift (X ω - Y ω) (2 * c) φ) = _
    rw [N21_2.shift_apply, N21_2.cis_add, mul_comm]
    congr 1
    show cis (X ω φ - Y ω φ) = _
    rw [sub_eq_add_neg, N21_2.cis_add]; rfl
  have e3 : ∫ ω, cis (-(Y ω φ)) ∂P = (starRingEnd ℂ) (∫ ω, cis (Y ω φ) ∂P) := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => (conj_cis _).symm)
  have e4 := centred_char (hG φ) (h0 φ)
  rw [e1] at h
  have e5 : (∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (-(Y ω φ)) ∂P =
      (starRingEnd ℂ) ((∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (Y ω φ) ∂P) := by
    rw [map_mul, e3, e4, Complex.conj_ofReal]
  rw [e2, e5, h]
  split_ifs with hm
  · rw [hm, mul_zero]
    have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofReal 2
    simp [cis, charGaussian, ← Complex.exp_conj, h2]
  · simp

/-- The split of the plane field modulo the period, along an admissible open set. -/
theorem exists_split {U : Window} (hU : LQGMetric.ZBAdmissible U) :
    ∃ (X Y : AuxiliaryField → PlaneField), Measurable X ∧ Measurable Y ∧
      IsZBGFFExtOn U ⊤ X auxiliaryLaw ∧ IndepFun X Y auxiliaryLaw ∧
      (∀ᵐ J ∂auxiliaryLaw, HarmonicDist (Y J) (points U)) ∧
      auxiliaryLaw.map (fun J => reduceField commonPeriod (X J + Y J)) = auxiliaryLaw := by
  obtain ⟨G, hG, -, h⟩ := N25_1.exists_plane_markovMap U hU
  have hr := commonPeriod_pos
  have hh : HasLawOn auxiliaryLaw (fun J : AuxiliaryField => J.rep)
      ((Gauge.turns commonPeriod).planeLaw ⊤) :=
    ⟨(N21_2.measurable_rep hr).aemeasurable, (N28_4.plane_law_eq hr).symm⟩
  obtain ⟨h1, -, h3, h4⟩ := h hr hh
  set h' := hh.1.mk _ with hh'
  have hm' : Measurable h' := hh.1.measurable_mk
  have hne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hXm : Measurable fun J => G (h' J) := hG.comp hm'
  have hYm : Measurable fun J => (Gauge.turns commonPeriod).pin (h' J - G (h' J)) :=
    (N25_2Pin.measurable_pin_turns hne hr).comp (measurable_sub_plane hm' hXm)
  have hs (J) : ∃ j : ℤ, (Gauge.turns commonPeriod).pin (h' J - G (h' J)) =
      shift (h' J - G (h' J)) (j * commonPeriod) := by
    rw [N25_2Pin.pin_turns hne hr]
    exact ⟨_, rfl⟩
  refine ⟨_, _, hXm, hYm, h1, h3, ?_, ?_⟩
  · filter_upwards [h4] with J hJ
    obtain ⟨g, hg, hr⟩ := hJ
    obtain ⟨j, hj⟩ := hs J
    rw [hj]
    refine ⟨fun z => g z + j * commonPeriod,
      fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const _), fun φ hφ => ?_⟩
    have hi : Integrable (fun z => g z * φ z) :=
      N25_2.integrable_mul_test (W := U) (N25_2.continuousOn_of_harmonic hg)
        ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    rw [N21_2.shift_apply, hr φ hφ]
    unfold mass
    rw [← integral_const_mul, ← integral_add hi
      ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)]
    exact integral_congr_ae (.of_forall fun z => by ring)
  · have e : (fun J => reduceField commonPeriod
        (G (h' J) + (Gauge.turns commonPeriod).pin (h' J - G (h' J)))) =ᵐ[auxiliaryLaw] id := by
      filter_upwards [hh.1.ae_eq_mk] with J hJ
      obtain ⟨j, hj⟩ := hs J
      have : G (h' J) + (Gauge.turns commonPeriod).pin (h' J - G (h' J)) =
          shift (h' J) (j * commonPeriod) := by
        rw [hj]
        unfold shift
        abel
      have hJ' : h' J = J.rep := hJ.symm
      rw [this, N28_4Fin.reduce_shift_int, hJ']
      exact N21_2.reduce_rep hr J
    rw [Measure.map_congr e, Measure.map_id]

end CriticalFK.P205
