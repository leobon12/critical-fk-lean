import CriticalFK.P100Product

/-! The projected law of the valid product outputs, from the law of the split of the field in
the gauge window. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05 CriticalFK.P102

def cutPath (γ : ℝ) (t : ℝ≥0) (C : CutConfiguration) : RawPath := changes γ t (C.map forget)

theorem measurable_cutPath (γ : ℝ) (t : ℝ≥0) : Measurable (cutPath γ t) :=
  (measurable_changes γ t).comp (Measure.measurable_map _ measurable_forget)

def below (t : ℝ≥0) (u : RawPath) : RawPath := fun s => u s - u t

theorem measurable_below (t : ℝ≥0) : Measurable (below t) :=
  measurable_pi_iff.2 fun s => (measurable_pi_apply s).sub (measurable_pi_apply t)

theorem changes_min (γ : ℝ) (t : ℝ≥0) (N : Measure Q) (s : ℝ≥0) :
    changes γ t N (min s t) = changes γ t N s := by simp [changes]

theorem increments_path (γ : ℝ) (o : StripOutput) {s t : ℝ≥0} (h : s ≤ t) :
    outputIncrements γ o s = cutPath γ t o.1 s := by
  have := increments_forget γ o t s
  rwa [min_eq_left h] at this

theorem valid_iff (γ : ℝ) (t : ℝ≥0) (o : StripOutput) :
    o ∈ validOutput γ t ↔ Pos t (splitOfField γ o.2) (below t (cutPath γ t o.1)) := by
  refine forall₂_congr fun s hs => ?_
  rw [backtracked, increments_path γ o le_rfl, increments_path γ o hs.2]
  have : splitOfField γ o.2 - cutPath γ t o.1 t + cutPath γ t o.1 s =
      splitOfField γ o.2 + below t (cutPath γ t o.1) s := by simp only [below]; abel
  rw [this]

def back (t : ℝ≥0) (p : Split × RawPath) : LengthProjection := (p.1 - p.2 t + p.2 0, p.2)

theorem measurable_back (t : ℝ≥0) : Measurable (back t) :=
  have a : Measurable fun p : Split × RawPath => p.2 t := (measurable_pi_apply t).comp measurable_snd
  have b : Measurable fun p : Split × RawPath => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have c : Measurable fun p : Split × RawPath => p.1 - p.2 t + p.2 0 := (measurable_fst.sub a).add b
  c.prodMk measurable_snd

def readPair (γ : ℝ) (t : ℝ≥0) (o : StripOutput) : Split × RawPath :=
  (splitOfField γ o.2, cutPath γ t o.1)

theorem projection_back (γ : ℝ) (t : ℝ≥0) (o : StripOutput) :
    outputProjection γ t o = back t (readPair γ t o) := by
  refine Prod.ext ?_ (funext fun s => increments_forget γ o t s)
  change backtracked γ t o 0 = _
  rw [backtracked, increments_path γ o le_rfl, increments_path γ o (zero_le (a := t))]
  rfl

theorem ae_right {γ : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0) :
    ∀ᵐ C ∂poissonCuts γ t, C.map forget ∈ RegSet γ t := by
  have m : Measurable fun C : CutConfiguration => C.map forget :=
    Measure.measurable_map _ measurable_forget
  refine ae_of_ae_map m.aemeasurable (p := (· ∈ RegSet γ t)) ?_
  rw [(forget_law h hK h1 t).2]
  refine (ae_map_iff (measurable_joint t).aemeasurable (measurableSet_regSet γ t)).2 ?_
  filter_upwards [ae_regular_pair h] with j hj using joint_mem t hj.1 hj.2

theorem below_right {γ : ℝ} {t : ℝ≥0} {C : CutConfiguration} (h : C.map forget ∈ RegSet γ t)
    (s : ℝ≥0) : ContinuousWithinAt (fun s => below t (cutPath γ t C) (min s t)) (Ioi s) s := by
  have : (fun s => below t (cutPath γ t C) (min s t)) = fun s => cutPath γ t C s - cutPath γ t C t := by
    funext s
    simp only [below, cutPath, changes_min]
  rw [this]
  exact (changes_right h s).sub continuousWithinAt_const

theorem splitIntensity_ac (γ c : ℝ) : splitIntensity γ c ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

instance (γ c : ℝ) : SFinite (splitIntensity γ c) := by unfold splitIntensity; infer_instance
instance (γ : ℝ) (d : Bool) : SFinite (liftSeedLaw γ d) := by unfold liftSeedLaw; infer_instance
instance (γ : ℝ) : SFinite (sigmaD γ) := by unfold sigmaD; infer_instance

def density (γ c : ℝ) (z : Split) : ℝ≥0∞ :=
  positiveSplits.indicator (fun z => ENNReal.ofReal (c * total z ^ (-1 - index γ))) z

theorem measurableSet_pos : MeasurableSet positiveSplits :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem measurable_density (γ c : ℝ) : Measurable (density γ c) := by
  refine Measurable.indicator ?_ measurableSet_pos
  exact ((((measurable_fst.add measurable_snd).pow_const _).const_mul _)).ennreal_ofReal

theorem splitIntensity_eq (γ c : ℝ) : splitIntensity γ c = volume.withDensity (density γ c) := by
  unfold splitIntensity density
  rw [← withDensity_indicator measurableSet_pos]

theorem lintegral_shear (S : Measure LengthPath) [SFinite S] (t : ℝ≥0)
    {F : Split × LengthPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1 + p.2.val t, p.2) ∂(volume : Measure Split).prod S =
      ∫⁻ p, F p ∂(volume : Measure Split).prod S := by
  have mt : Measurable fun w : LengthPath => w.val t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have mT : Measurable fun p : Split × LengthPath => (p.1 + p.2.val t, p.2) :=
    (measurable_fst.add (mt.comp measurable_snd)).prodMk measurable_snd
  have mFT : Measurable fun p : Split × LengthPath => F (p.1 + p.2.val t, p.2) := hF.comp mT
  refine (lintegral_prod_symm _ mFT.aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod_symm _ hF.aemeasurable).symm
  refine lintegral_congr fun w => ?_
  exact lintegral_add_right_eq_self (μ := (volume : Measure Split)) (fun z => F (z, w)) (w.val t)

theorem posRat_shift (t : ℝ≥0) (z : Split) (w : LengthPath) :
    PosRat t (z + w.val t) (below t (stoppedPath w t)) ↔ PosRat t z (stoppedPath w t) := by
  unfold PosRat
  have : ∀ s, z + w.val t + below t (stoppedPath w t) s = z + stoppedPath w t s := by
    intro s
    simp only [below, stoppedPath, min_self]; abel
  simp only [this]

theorem pos_stopped (t : ℝ≥0) (z : Split) (w : LengthPath) :
    Pos t z (stoppedPath w t) ↔ positiveThrough z t w := by
  refine forall₂_congr fun s hs => ?_
  rw [stoppedPath, min_eq_left hs.2]

theorem stopped_right (t : ℝ≥0) (w : LengthPath) (s : ℝ≥0) :
    ContinuousWithinAt (fun s => stoppedPath w t (min s t)) (Ioi s) s := by
  have e : (fun s => stoppedPath w t (min s t)) = fun s => w.val (min s t) := by
    funext s; simp [stoppedPath]
  rw [e]
  rcases lt_or_ge s t with h | h
  · refine ((w.2.isRightContinuous s).congr_of_eventuallyEq ?_ (by rw [min_eq_left h.le]))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with u hu
    rw [min_eq_left (le_of_lt hu)]
  · refine (continuousWithinAt_const (b := w.val t)).congr (fun u hu => ?_) ?_
    · rw [min_eq_right (h.trans (le_of_lt hu))]
    · rw [min_eq_right h]

theorem window_product (γ : ℝ) (t : ℝ≥0) [SFinite (poissonCuts γ t)] :
    (productOutputMeasure γ t).restrict outputGaugeWindow = (poissonCuts γ t).prod
      (((sigmaD γ).map liftField).restrict {h | fieldGauge h ∈ Ico 0 1}) := by
  have : outputGaugeWindow = (univ : Set CutConfiguration) ×ˢ {h | fieldGauge h ∈ Ico 0 1} := by
    ext o; simp [outputGaugeWindow]
  rw [this, productOutputMeasure, ← Measure.prod_restrict, Measure.restrict_univ]

theorem pair_law {γ c : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0)
    (hS : (((sigmaD γ).map liftField).restrict {h | fieldGauge h ∈ Ico 0 1}).map (splitOfField γ) =
      splitIntensity γ c) :
    ((productOutputMeasure γ t).restrict outputGaugeWindow).map
      (fun o => (splitOfField γ o.2, o.1)) = (splitIntensity γ c).prod (poissonCuts γ t) := by
  haveI := (forget_law h hK h1 t).1
  have ms := measurable_splitOfField (γ := γ) h.2.2.ne
  have e : (fun o : StripOutput => (splitOfField γ o.2, o.1)) =
      Prod.map (splitOfField γ) id ∘ Prod.swap := rfl
  rw [window_product, e, ← Measure.map_map (ms.prodMap measurable_id) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ ms measurable_id, hS, Measure.map_id]

/-- In the gauge window, positivity at all times is positivity at rational times. -/
theorem valid_ae {γ c : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0)
    (hS : (((sigmaD γ).map liftField).restrict {h | fieldGauge h ∈ Ico 0 1}).map (splitOfField γ) =
      splitIntensity γ c) :
    ∀ᵐ o ∂(productOutputMeasure γ t).restrict outputGaugeWindow,
      o ∈ validOutput γ t ↔ PosRat t (splitOfField γ o.2) (below t (cutPath γ t o.1)) := by
  haveI := (forget_law h hK h1 t).1
  have mW : Measurable fun o : StripOutput => (splitOfField γ o.2, o.1) :=
    ((measurable_splitOfField h.2.2.ne).comp measurable_snd).prodMk measurable_fst
  have a := pos_ae (P := poissonCuts γ t) (splitIntensity_ac γ c) t
    ((measurable_below t).comp (measurable_cutPath γ t)) (by
      filter_upwards [ae_right h hK h1 t] with C hC s using below_right hC s)
  rw [← pair_law h hK h1 t hS] at a
  filter_upwards [ae_of_ae_map mW.aemeasurable a] with o ho using (valid_iff γ t o).trans ho

/-- **The projected law of the valid product outputs.** `hS` is the law of the split of the
field in the unit window of its gauge. -/
theorem product_projection {γ c : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0)
    (hP : IsProbabilityMeasure (stableLaw γ)) (h0 : ∀ᵐ w ∂stableLaw γ, w.val 0 = 0)
    (hS : (((sigmaD γ).map liftField).restrict {h | fieldGauge h ∈ Ico 0 1}).map (splitOfField γ) =
      splitIntensity γ c) :
    (gaugedValidProduct γ t).map (outputProjection γ t) = referenceWith γ c t := by
  haveI := (forget_law h hK h1 t).1
  set N : Measure StripOutput := (productOutputMeasure γ t).restrict outputGaugeWindow with hN
  have ms := measurable_splitOfField (γ := γ) h.2.2.ne
  have mU := measurable_cutPath γ t
  have mW : Measurable fun o : StripOutput => (splitOfField γ o.2, o.1) :=
    (ms.comp measurable_snd).prodMk measurable_fst
  have lawW := pair_law h hK h1 t hS
  rw [← hN] at lawW
  set V1 : Set (Split × RawPath) := {p | PosRat t p.1 (below t p.2)}
  have mV1 : MeasurableSet V1 :=
    (measurable_fst.prodMk ((measurable_below t).comp measurable_snd)) (measurableSet_posRat t)
  have mY : Measurable (readPair γ t) := (ms.comp measurable_snd).prodMk (mU.comp measurable_fst)
  have hV : validOutput γ t =ᵐ[N] readPair γ t ⁻¹' V1 := by
    filter_upwards [valid_ae h hK h1 t hS] with o ho using propext ho
  have nV : NullMeasurableSet (validOutput γ t) N := (mY mV1).nullMeasurableSet.congr hV.symm
  -- transport to the space of splits and stable paths
  set S := stableLaw γ
  set Z : Split × LengthPath → Split × RawPath := fun p => (p.1, stoppedPath p.2 t)
  have mZ : Measurable Z := measurable_project t
  have lawY : N.map (readPair γ t) = ((splitIntensity γ c).prod S).map Z := by
    have e : readPair γ t = Prod.map id (cutPath γ t) ∘ fun o => (splitOfField γ o.2, o.1) := rfl
    have e' : Z = Prod.map id (fun w : LengthPath => stoppedPath w t) := rfl
    rw [e, ← Measure.map_map (measurable_id.prodMap mU) mW, lawW, e',
      ← Measure.map_prod_map _ _ measurable_id mU,
      ← Measure.map_prod_map _ _ measurable_id (measurable_stopped t)]
    congr 1
    exact cuts_law h hK h1 t
  have lhs : (gaugedValidProduct γ t).map (outputProjection γ t) =
      (((splitIntensity γ c).prod S).restrict (Z ⁻¹' V1)).map (back t ∘ Z) := by
    have e1 : gaugedValidProduct γ t = N.restrict (readPair γ t ⁻¹' V1) := by
      rw [gaugedValidProduct, inter_comm, ← Measure.restrict_restrict₀ nV]
      exact Measure.restrict_congr_set hV
    have e2 : outputProjection γ t = back t ∘ readPair γ t := funext (projection_back γ t)
    rw [e1, e2, ← Measure.map_map (measurable_back t) mY, ← Measure.restrict_map mY mV1, lawY,
      Measure.restrict_map mZ mV1, Measure.map_map (measurable_back t) mZ]
  rw [lhs]
  ext B hB
  have mR := measurable_project t
  have mZV := mZ mV1
  have mBZ := ((measurable_back t).comp mZ) hB
  unfold referenceWith
  rw [Measure.map_apply mR hB, withDensity_apply _ (mR hB),
    Measure.map_apply ((measurable_back t).comp mZ) hB, Measure.restrict_apply mBZ,
    splitIntensity_eq, prod_withDensity_left (measurable_density γ c),
    withDensity_apply _ (mBZ.inter mZV), ← lintegral_indicator (mBZ.inter mZV),
    ← lintegral_indicator (mR hB)]
  have mD : Measurable fun p : Split × LengthPath => density γ c p.1 :=
    (measurable_density γ c).comp measurable_fst
  refine (lintegral_shear S t (mD.indicator (mBZ.inter mZV))).symm.trans ?_
  have a := pos_ae (ν := (volume : Measure Split)) (P := S) Measure.AbsolutelyContinuous.rfl t
    (measurable_stopped t) (Eventually.of_forall fun w s => stopped_right t w s)
  refine lintegral_congr_ae ?_
  filter_upwards [a, Measure.quasiMeasurePreserving_snd.ae h0] with p hp hp0
  obtain ⟨z, w⟩ := p
  have hp' : positiveThrough z t w ↔ PosRat t z (stoppedPath w t) := (pos_stopped t z w).symm.trans hp
  have hv : (z + w.val t, w) ∈ Z ⁻¹' V1 ↔ positiveThrough z t w :=
    (posRat_shift t z w).trans hp'.symm
  have hb : (z + w.val t, w) ∈ (back t ∘ Z) ⁻¹' B ↔ (z, stoppedPath w t) ∈ B := by
    have e : back t (Z (z + w.val t, w)) = (z, stoppedPath w t) := by
      have h00 : w.val 0 = 0 := hp0
      simp only [back, Z, stoppedPath, min_self]
      refine Prod.ext ?_ rfl
      simp [h00]
    rw [mem_preimage, Function.comp, e]
  by_cases h3 : (z, stoppedPath w t) ∈ B
  · have i2 : (z, w) ∈ (fun p : Split × LengthPath => (p.1, stoppedPath p.2 t)) ⁻¹' B := h3
    by_cases h4 : positiveThrough z t w
    · have i1 : (z + w.val t, w) ∈ (back t ∘ Z) ⁻¹' B ∩ Z ⁻¹' V1 := ⟨hb.2 h3, hv.2 h4⟩
      have h5 : z + w.val t ∈ positiveSplits := h4 t ⟨zero_le (a := t), le_rfl⟩
      refine (indicator_of_mem i1 _).trans (Eq.trans ?_ (indicator_of_mem i2 _).symm)
      simp only [refDens, h4, ite_true, density, indicator_of_mem h5]
    · have i1 : (z + w.val t, w) ∉ (back t ∘ Z) ⁻¹' B ∩ Z ⁻¹' V1 := fun hm => h4 (hv.1 hm.2)
      refine (indicator_of_notMem i1 _).trans (Eq.trans ?_ (indicator_of_mem i2 _).symm)
      simp only [refDens, h4, ite_false]
  · have i2 : (z, w) ∉ (fun p : Split × LengthPath => (p.1, stoppedPath p.2 t)) ⁻¹' B := h3
    have i1 : (z + w.val t, w) ∉ (back t ∘ Z) ⁻¹' B ∩ Z ⁻¹' V1 := fun hm => h3 (hb.1 hm.1)
    exact (indicator_of_notMem i1 _).trans (indicator_of_notMem i2 _).symm

end CriticalFK.P100
#print axioms CriticalFK.P100.product_projection
