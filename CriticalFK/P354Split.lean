import CriticalFK.P35SlabNull
import CriticalFK.P354Path
import CriticalFK.P354Potential

/-! P354: the slab field is the field of the tails and of the affine mean plus the independent centered field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354
open CriticalFK.P35

/-- End points and noise of the two tails. -/
abbrev Rest := (ℝ × ℝ) × (S01.VectorPath × S01.VectorPath)

def restNoise (e : Rest) : (ℝ × ℝ) × S16.SlabNoise := (e.1, (0, (e.2.1, (e.2.2, 0))))

theorem measurable_insert {α β γ δ ε : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSpace ε] (w : β) (y : ε) : Measurable fun e : α × (γ × δ) => (e.1, (w, (e.2.1, (e.2.2, y)))) :=
  measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)))

theorem measurable_restNoise : Measurable restNoise := measurable_insert (0 : MoT.HalfPath) (0 : PlaneField)

theorem measurable_left {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (Function.uncurry F)) {X : α → β} (hX : Measurable X) (y : γ) : Measurable fun e => F (X e) y :=
  hF.comp (hX.prodMk measurable_const)

/-- The part of the field without the centered bridge and without the lateral field. -/
def restField (K : ℝ) (T : ℝ≥0) (e : Rest) : S01.CylinderField := P50.fieldOf (slabPath K T (restNoise e)) 0

theorem measurable_restField (K : ℝ) (T : ℝ≥0) : Measurable (restField K T) :=
  measurable_left (F := P50.fieldOf) P50.measurable_fieldOf (X := fun e => slabPath K T (restNoise e))
    ((measurable_slabPath K T).comp measurable_restNoise) (0 : PlaneField)

theorem fieldOf_add (X X' : C(ℝ, ℝ)) (Y : PlaneField) : P50.fieldOf (X + X') Y = P50.fieldOf X 0 + P50.fieldOf X' Y := by
  have h0 : restrictField deletedPlane (0 : PlaneField) = 0 := MoT.S03S2.fext fun φ => by
    rw [MoT.S03F1.restrict_eval le_top]; rfl
  have h1 : MoT.S03F3.radFld deletedPlane (X + X') = MoT.S03F3.radFld deletedPlane X + MoT.S03F3.radFld deletedPlane X' :=
    MoT.S03S2.reg_add (MoT.S03S2.loc_cont (P50.log_cont_deleted X)) (MoT.S03S2.loc_cont (P50.log_cont_deleted X'))
  unfold P50.fieldOf
  rw [h0, h1, zero_add]; abel

theorem slabPath_split (K : ℝ) {T : ℝ≥0} (hT : 0 < T) (xy : ℝ × ℝ) (w : S16.SlabNoise) (w0 : w.1 0 = 0) :
    slabPath K T (xy, w) = slabPath K T (restNoise (xy, (w.2.1, w.2.2.1))) + noisePath T w.1 := by
  have hT2 : 0 < 2 * T := by positivity
  ext t
  rw [ContinuousMap.add_apply, noisePath_apply]
  unfold slabPath glued restNoise
  simp only [glue_apply, brid_zero _ _ _ w0, brid_end hT2, brid_zero (2 * T) xy.1 xy.2 (w := 0) rfl]
  have e : ∀ (v : MoT.HalfPath) (s : ℝ≥0), brid (2 * T) xy.1 xy.2 v s = (1 - (s : ℝ) / ((2 * T : ℝ≥0) : ℝ)) * xy.1 +
      (s : ℝ) / ((2 * T : ℝ≥0) : ℝ) * xy.2 + v s - (s : ℝ) / ((2 * T : ℝ≥0) : ℝ) * v (2 * T) := fun v s => rfl
  have z : ∀ s : ℝ≥0, (0 : MoT.HalfPath) s = 0 := fun s => rfl
  rw [e, e, z, z]
  unfold clk
  ring

/-- **The mean gives no term**: the bridge mean is affine in the height, and the tails are outside the support. -/
theorem restField_dir (K : ℝ) {T : ℝ≥0} (hT : 0 < T) (f : Test deletedPlane) (hs : ∀ w ∈ tsupport f, |Real.log ‖w‖| ≤ T)
    (e : Rest) : restField K T e (dirTest f) = 0 := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have h0 : restrictField deletedPlane (0 : PlaneField) = 0 := MoT.S03S2.fext fun φ => by
    rw [MoT.S03F1.restrict_eval le_top]; rfl
  unfold restField P50.fieldOf
  rw [h0, zero_add]
  refine (MoT.S03F4.regular_eval (MoT.S03S2.loc_cont (P50.log_cont_deleted _)) _).trans ?_
  refine Eq.trans ?_ (int_affine f ((e.1.1 + e.1.2) / 2) ((e.1.2 - e.1.1) / (2 * T))).2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport f
  · have h1 := abs_le.1 (hs z hz)
    have h2 : slabPath K T (restNoise e) (Real.log ‖z‖) =
        (e.1.1 + e.1.2) / 2 + (e.1.2 - e.1.1) / (2 * T) * Real.log ‖z‖ := by
      unfold slabPath glued
      rw [glue_mid T _ h1.1 h1.2]
      change (1 - ((Real.log ‖z‖ + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ)) * e.1.1 +
        ((Real.log ‖z‖ + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ) * e.1.2 + 0 -
        ((Real.log ‖z‖ + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ) * 0 = _
      rw [Real.coe_toNNReal _ (by linarith)]
      push_cast
      field_simp
      ring
    simp only [h2]
  · simp only [dirTest_off f hz, mul_zero]

/-- The coordinates of the slab noise in the order of the splitting. -/
def order (q : Rest × (MoT.HalfPath × PlaneField)) : (ℝ × ℝ) × S16.SlabNoise :=
  (q.1.1, (q.2.1, (q.1.2.1, (q.1.2.2, q.2.2))))

theorem mp_order (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends] :
    MeasurePreserving order ((ends.prod (S01.vectorWiener.prod S01.vectorWiener)).prod (MoT.wiener.prod S01.lateralLaw))
      (ends.prod S16.slabNoiseLaw) := by
  have a1 := measurePreserving_prodAssoc ends (S01.vectorWiener.prod S01.vectorWiener) (MoT.wiener.prod S01.lateralLaw)
  have b1 := (measurePreserving_prodAssoc (S01.vectorWiener.prod S01.vectorWiener) MoT.wiener S01.lateralLaw).symm
    MeasurableEquiv.prodAssoc
  have b2 := (Measure.measurePreserving_swap (μ := S01.vectorWiener.prod S01.vectorWiener) (ν := MoT.wiener)).prod
    (MeasurePreserving.id S01.lateralLaw)
  have b3 := measurePreserving_prodAssoc MoT.wiener (S01.vectorWiener.prod S01.vectorWiener) S01.lateralLaw
  have b4 := (MeasurePreserving.id MoT.wiener).prod (measurePreserving_prodAssoc S01.vectorWiener S01.vectorWiener S01.lateralLaw)
  exact ((MeasurePreserving.id ends).prod (b4.comp (b3.comp (b2.comp b1)))).comp a1

end CriticalFK.P354
