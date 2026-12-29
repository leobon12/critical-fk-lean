import CriticalFK.F12Killing

/-! The reversed segment is the restriction of MoT's last-passage coupling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.F12
open S04L2

def survives (a K T : ℝ) : Set MoT.HalfPath :=
  {b | ENNReal.ofReal T < S01.killingTime a K b ∧ S01.killingTime a K b < ⊤}

theorem measurableSet_survives (a K T : ℝ) : MeasurableSet (survives a K T) :=
  (measurableSet_lt measurable_const (measurable_killingTime a K)).inter
    (measurableSet_lt (measurable_killingTime a K) measurable_const)

def reverseCoupling (a : ℝ) : Measure (MoT.HalfPath × MoT.HalfPath) :=
  MoT.wiener.prod (Lev.condPosLaw 1 a)

instance (a : ℝ) : IsProbabilityMeasure (reverseCoupling a) := by
  unfold reverseCoupling
  infer_instance

def gluedHorizon (a K T : ℝ) (p : MoT.HalfPath × MoT.HalfPath) : C(Icc (0 : ℝ) T, ℝ) :=
  horizon T (glueP (downwardPath a K p.1, p.2))

theorem measurable_gluedHorizon (a K T : ℝ) : Measurable (gluedHorizon a K T) :=
  (continuous_horizon T).measurable.comp (measurable_glueP.comp
    (((measurable_downwardPath a K).comp measurable_fst).prodMk measurable_snd))

theorem gluedHorizon_law {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (T : ℝ) :
    (reverseCoupling a).map (gluedHorizon a K T) =
      S01.vectorWiener.map (S01.radialPath a T) := by
  have hd : (MoT.wiener.map (downwardPath a K)) = Lev.driftLaw 1 (-a) K := by
    rw [S04L1.wiener_eq, driftLaw_eq]
    rfl
  have h₁ : (reverseCoupling a).map (fun p => glueP (downwardPath a K p.1, p.2)) =
      Lev.condPosLaw 1 a := by
    rw [← map_glueP zero_lt_one ha hK, ← hd,
      ← Measure.map_id (μ := Lev.condPosLaw 1 a),
      Measure.map_prod_map _ _ (measurable_downwardPath a K) measurable_id,
      Measure.map_map measurable_glueP ((measurable_downwardPath a K).prodMap measurable_id)]
    rfl
  have hm : Measurable (fun b : S01.VectorPath =>
      (⟨condPos 1 a b, continuous_condPos 1 a b⟩ : MoT.HalfPath)) :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      (MoT.measurable_condPos 1 a).comp (measurable_id.prodMk measurable_const)
  have hg : Measurable (fun p : MoT.HalfPath × MoT.HalfPath => glueP (downwardPath a K p.1, p.2)) :=
    measurable_glueP.comp (((measurable_downwardPath a K).comp measurable_fst).prodMk measurable_snd)
  calc
    _ = (Lev.condPosLaw 1 a).map (horizon T) := by
      rw [← h₁, Measure.map_map (continuous_horizon T).measurable hg]
      rfl
    _ = _ := by
      rw [← S04L1.map_condPos 1 a, Measure.map_map (continuous_horizon T).measurable hm]
      rfl

theorem gluedHorizon_eq_reversed {a K T : ℝ} {b r : MoT.HalfPath}
    (hb : b ∈ survives a K T) (hr : r 0 = 0) :
    gluedHorizon a K T (b, r) = S01.reversedKilled a K T b := by
  change ENNReal.ofReal T < S01.killingTime a K b ∧ S01.killingTime a K b < ⊤ at hb
  have hh : ∃ t : ℝ≥0, downwardPath a K b t = 0 := by
    by_contra hn
    rw [killingTime_eq, if_neg hn] at hb
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hb.2
  have ht := killingTime_eq_hit hh
  ext s
  have hs : (s : ℝ) ≤ (Lev.hitZero (downwardPath a K b) : ℝ) := by
    have hh := hb.1
    rw [ht] at hh
    exact s.property.2.trans (((ENNReal.ofReal_lt_coe_iff (s.property.1.trans s.property.2)).1 hh).le)
  have hs' : (s : ℝ).toNNReal ≤ Lev.hitZero (downwardPath a K b) :=
    Real.toNNReal_le_iff_le_coe.2 hs
  change downwardPath a K b (Lev.hitZero (downwardPath a K b) - s.val.toNNReal) +
    r (s.val.toNNReal - Lev.hitZero (downwardPath a K b)) = _
  rw [tsub_eq_zero_of_le hs', hr, add_zero, downwardPath_apply]
  change _ = K + b ((S01.killingTime a K b).toReal - s.val).toNNReal -
    a * ((S01.killingTime a K b).toReal - s.val)
  rw [ht, ENNReal.coe_toReal, NNReal.coe_sub hs', Real.coe_toNNReal _ s.property.1]
  congr 2
  apply congrArg b
  apply NNReal.coe_injective
  rw [NNReal.coe_sub hs', Real.coe_toNNReal _ s.property.1, Real.coe_toNNReal _ (sub_nonneg.2 hs)]

theorem reversedLaw_restrict {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (T : ℝ) :
    S01.reversedLaw a K T =
      ((reverseCoupling a).restrict (survives a K T ×ˢ univ)).map (gluedHorizon a K T) := by
  have hr : ∀ᵐ p ∂reverseCoupling a, p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := MoT.wiener) (ν := Lev.condPosLaw 1 a)).ae ((ae_condPosLaw zero_lt_one ha).mono (fun _ h => h.1))
  have hf : (((reverseCoupling a).restrict (survives a K T ×ˢ univ)).map Prod.fst) =
      MoT.wiener.restrict (survives a K T) := by
    rw [reverseCoupling, ← Measure.restrict_prod_eq_prod_univ, Measure.map_fst_prod,
      measure_univ, one_smul]
  change (MoT.wiener.restrict (survives a K T)).map (S01.reversedKilled a K T) = _
  rw [← hf,
    Measure.map_map (measurable_reversedKilled a K T) measurable_fst]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem ((measurableSet_survives a K T).prod MeasurableSet.univ),
    ae_restrict_of_ae hr] with p hp hr
  exact (gluedHorizon_eq_reversed hp.1 hr).symm

theorem variationDistance_restrict {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) {f : Ω → X} (hf : Measurable f) :
    S01.variationDistance ((P.restrict s).map f) (P.map f) ≤ P sᶜ := by
  have he := congrArg (fun μ : Measure Ω => μ.map f) (Measure.restrict_add_restrict_compl (μ := P) hs)
  rw [Measure.map_add _ _ hf] at he
  unfold S01.variationDistance
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  rw [← he, Measure.add_apply]
  apply (ENNReal.edist_le_iff_le_add_right _ _ _).2
  constructor
  · exact le_self_add.trans le_self_add
  · apply add_le_add le_rfl
    rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA)]
    exact measure_mono inter_subset_right

theorem reversal_variation_bound {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (T : ℝ) :
    S01.variationDistance (S01.reversedLaw a K T)
      (S01.vectorWiener.map (S01.radialPath a T)) ≤ MoT.wiener (survives a K T)ᶜ := by
  rw [reversedLaw_restrict ha hK T, ← gluedHorizon_law ha hK T]
  convert variationDistance_restrict (reverseCoupling a)
    ((measurableSet_survives a K T).prod MeasurableSet.univ) (measurable_gluedHorizon a K T) using 1
  rw [show (survives a K T ×ˢ (univ : Set MoT.HalfPath))ᶜ = (survives a K T)ᶜ ×ˢ univ by ext p; simp]
  rw [reverseCoupling, Measure.prod_prod, measure_univ, mul_one]

end CriticalFK.F12
