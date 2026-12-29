import CriticalFK.P105Gauge
import CriticalFK.P105Arc
import CriticalFK.P105Scale
import MoT.S33P1

/-! P105: the exact split density of the disk quotient, from `MoT.S33P1.disk_open`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6 MoT.Pf.S24_N7
open scoped NNReal ENNReal Real

namespace CriticalFK.P105
open CriticalFK.S05

theorem sub04 {γ : ℝ} (h : S05.Subcritical γ) : S04.Subcritical γ :=
  ⟨(Real.sqrt_lt' h.1).2 h.2.1, h.2.2⟩

theorem zip_range {γ : ℝ} (h : S05.Subcritical γ) : MoT.Zip.Range γ := P90.subcritical_two (sub04 h)

/-! ## The half-plane field of the disk quotient -/

/-- The half-plane field of a lift. -/
def halfOf (γ : ℝ) (l : Lift) : HField := chg γ hWin Complex.log (liftField l)

theorem meas_halfOf (γ : ℝ) : Measurable (halfOf γ) := (measurable_chg γ S06P9.conf_log).comp meas_liftField

theorem halfOf_rad (γ : ℝ) (X : C(ℝ, ℝ)) (Y : HField) : halfOf γ (X, Y) = radField γ X Y := by
  unfold halfOf
  rw [← chg_rad γ X Y]
  exact S06P9.ofStrip_toStrip γ _

theorem beadRad_map {a : ℝ} (ha : 0 < a) : beadRad a = (twoSided.prod (maxInt 2 a)).map (beadPath a) :=
  Measure.map_congr (ae_beadPath ha)

theorem disk_eq {γ : ℝ} (hγ : S05.Subcritical γ) :
    ((beadRad (S05.drift γ)).prod latLaw).map (halfOf γ) = diskField γ 2 := by
  set a := S05.drift γ with haa
  have ha : 0 < a := drift_pos hγ
  have hw : wedgeDrift γ 2 = a := wedge_drift hγ.1
  have h1 : MeasurePreserving (beadPath a) (twoSided.prod (maxInt 2 a)) (beadRad a) := ⟨meas_beadPath a, (beadRad_map ha).symm⟩
  have hs : SFinite (beadRad a) := by rw [beadRad_map ha]; infer_instance
  have h2 := (h1.prod (MeasurePreserving.id latLaw)).comp (S04B2.mp_rearr twoSided latLaw (maxInt 2 a))
  unfold diskField beadMeasure
  rw [hw, ← h2.map_eq, Measure.map_map (meas_halfOf γ) h2.measurable]
  refine Measure.map_congr ?_
  have h3 : ∀ᵐ q ∂(fieldSample hWin latH).prod (maxInt 2 a), S04B2.cp 2 a q.1.1.2.1 0 = 0 ∧ S04B2.cp 2 a q.1.1.2.2 0 = 0 := by
    have h4 : ∀ᵐ b ∂twoSided, S04B2.cp 2 a b.2.1 0 = 0 ∧ S04B2.cp 2 a b.2.2 0 = 0 :=
      (S04B2.ae_twoSided (v := 2) two_pos ha).mono fun b hb => ⟨hb.2.2.1, hb.2.2.2⟩
    have h5 : ∀ᵐ q ∂fieldSample hWin latH, S04B2.cp 2 a q.1.2.1 0 = 0 ∧ S04B2.cp 2 a q.1.2.2 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae h4
    exact Measure.quasiMeasurePreserving_fst.ae h5
  filter_upwards [h3] with q hq
  show halfOf γ (beadPath a (q.1.1, q.2), q.1.2) = radField γ (fun x => q.2 + hat 2 a q.1.1 x) q.1.2
  rw [halfOf_rad]
  have h : (fun x => q.2 + hat 2 a q.1.1 x) = beadPath a (q.1.1, q.2) := S04B2.exc_eq (b := q.1.1) (m := q.2) hq.1 hq.2
  rw [h]

theorem quotient_half {γ : ℝ} (hγ : S05.Subcritical γ) :
    (S05.diskQuotient γ).map (halfOf γ) = ENNReal.ofReal (S05.drift γ) • diskField γ 2 := by
  have hs : SFinite (beadRad (S05.drift γ)) := by rw [beadRad_map (drift_pos hγ)]; infer_instance
  rw [diskQuotient_eq hγ, argLaw_radD (drift_pos hγ), Measure.prod_smul_left, Measure.map_smul _ (meas_halfOf γ).aemeasurable, disk_eq hγ]

/-! ## The bank lengths -/

/-- The law of the pair (right bank, left bank) of the weight-two disk. -/
theorem banks {γ : ℝ} (hγ : S05.Subcritical γ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ g, f ((bankTotal γ g .right).toReal, (bankTotal γ g .left).toReal) ∂diskField γ 2 =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C * (x + y) ^ (-1 - S05.index γ)) * f (x, y) := by
  obtain ⟨C, hC, H⟩ := MoT.S33P1.disk_open (zip_range hγ)
  refine ⟨C, hC, fun f hf => ?_⟩
  have h := H .left (fun q => f (q.1, q.2.1)) (hf.comp (measurable_fst.prodMk measurable_snd.fst))
  refine h.trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hp : IsProbabilityMeasure (diskAt γ 2 (x + y)) :=
    (MoT.GEN.diskAt_spec (P90.sub_mem (sub04 hγ)) (P90.weight_lower (P90.sub_mem (sub04 hγ)))
      (by nlinarith [hγ.2.1]) (add_pos hx hy)).1
  simp only [lintegral_const, measure_univ, mul_one]
  rfl

theorem ae_banks {γ : ℝ} (hγ : S05.Subcritical γ) :
    ∀ᵐ g ∂diskField γ 2, bankTotal γ g .left ≠ ⊤ ∧ bankTotal γ g .right ≠ ⊤ := by
  obtain ⟨C, -, H⟩ := banks hγ
  have hm : MeasurableSet {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} :=
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)).compl
  have h := H (indicator {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} 1) (measurable_one.indicator hm)
  have h0 : ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C * (x + y) ^ (-1 - S05.index γ)) *
      indicator {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} 1 (x, y) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun x hx => ?_, lintegral_zero]
    dsimp only
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun y hy => ?_, lintegral_zero]
    dsimp only
    have hn : ((x, y) : ℝ × ℝ) ∉ {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} := fun h => h ⟨hx, hy⟩
    rw [indicator_of_notMem hn, mul_zero]
  rw [h0] at h
  have mb (s : Side) : Measurable fun g : HField => (bankTotal γ g s).toReal := (S04C1.measurable_bank γ s).ennreal_toReal
  have h1 := (lintegral_eq_zero_iff ((measurable_one.indicator hm).comp ((mb .right).prodMk (mb .left)))).1 h
  filter_upwards [h1] with g hg
  have h2 : 0 < (bankTotal γ g .right).toReal ∧ 0 < (bankTotal γ g .left).toReal := by
    by_contra hn
    have : indicator {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} (1 : ℝ × ℝ → ℝ≥0∞)
        ((bankTotal γ g .right).toReal, (bankTotal γ g .left).toReal) = 0 := hg
    rw [indicator_of_mem (show _ ∈ {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)} from hn)] at this
    exact one_ne_zero this
  exact ⟨(ENNReal.toReal_pos_iff.1 h2.2).2.ne, (ENNReal.toReal_pos_iff.1 h2.1).2.ne⟩

/-! ## The split density -/

/-- The pair of bank lengths in the units of Section 4. -/
def bankPair (γ : ℝ) (g : HField) : ℝ × ℝ :=
  (lenUnit γ * (bankTotal γ g .right).toReal, lenUnit γ * (bankTotal γ g .left).toReal)

theorem meas_bankPair (γ : ℝ) : Measurable (bankPair γ) := by
  have mb (s : Side) : Measurable fun g : HField => (bankTotal γ g s).toReal := (S04C1.measurable_bank γ s).ennreal_toReal
  exact ((mb .right).const_mul _).prodMk ((mb .left).const_mul _)

theorem split_ae {γ : ℝ} (hγ : S05.Subcritical γ) : splitOfLift γ =ᵐ[S05.diskQuotient γ] bankPair γ ∘ halfOf γ := by
  have hb : ∀ᵐ l ∂S05.diskQuotient γ, bankTotal γ (halfOf γ l) .left ≠ ⊤ ∧ bankTotal γ (halfOf γ l) .right ≠ ⊤ := by
    refine ae_of_ae_map (f := halfOf γ) (p := fun g => bankTotal γ g .left ≠ ⊤ ∧ bankTotal γ g .right ≠ ⊤) (meas_halfOf γ).aemeasurable ?_
    rw [quotient_half hγ]
    exact Measure.ae_smul_measure (ae_banks hγ) _
  filter_upwards [hb] with l hl
  exact split_banks (sub04 hγ) hl.1 hl.2

theorem split_map {γ : ℝ} (hγ : S05.Subcritical γ) :
    (S05.diskQuotient γ).map (splitOfLift γ) = ENNReal.ofReal (S05.drift γ) • (diskField γ 2).map (bankPair γ) := by
  rw [Measure.map_congr (split_ae hγ), ← Measure.map_map (meas_bankPair γ) (meas_halfOf γ), quotient_half hγ,
    Measure.map_smul _ (meas_bankPair γ).aemeasurable]

theorem bankPair_law {γ : ℝ} (hγ : S05.Subcritical γ) :
    ∃ C : ℝ, 0 < C ∧ (diskField γ 2).map (bankPair γ) = splitIntensity γ C := by
  obtain ⟨C, hC, H⟩ := banks hγ
  have hc : 0 < lenUnit γ := lenUnit_pos (sub04 hγ)
  obtain ⟨C', hC', H'⟩ := scale_density hc hC γ
  refine ⟨C', hC', Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf (meas_bankPair γ)]
  have h1 := H (fun q => f (lenUnit γ * q.1, lenUnit γ * q.2))
    (hf.comp ((measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _)))
  exact h1.trans (H' f hf)

theorem split_exists {γ : ℝ} (hγ : S05.Subcritical γ) :
    ∃ C : ℝ, 0 < C ∧ (S05.diskQuotient γ).map (splitOfLift γ) = splitIntensity γ C := by
  obtain ⟨C, hC, H⟩ := bankPair_law hγ
  have ha : 0 < S05.drift γ := drift_pos hγ
  refine ⟨S05.drift γ * C, mul_pos ha hC, ?_⟩
  rw [split_map hγ, H]
  unfold splitIntensity
  refine (withDensity_smul _ (meas_dens C (-1 - S05.index γ))).symm.trans ?_
  congr 1
  funext z
  show ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul ha.le, mul_assoc]
  rfl

theorem split_law {γ : ℝ} (hγ : S05.Subcritical γ) :
    0 < diskConstant γ ∧ (S05.diskQuotient γ).map (splitOfLift γ) = splitIntensity γ (diskConstant γ) := by
  have h := split_exists hγ
  unfold diskConstant
  rw [dite_eq_left h]
  exact h.choose_spec

end CriticalFK.P105
