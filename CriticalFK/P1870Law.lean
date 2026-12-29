import CriticalFK.P1870Field
import CriticalFK.P1870Place

/-! P1870: the free sampler read on the shapes, and the area seen from its places: a place in the ring chosen by the area,
moved to 1, gives the shape with a point of its normalized area and the height e^{2c} dc. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 P35 MoT MoT.S04L1 MoT.S03S2 MoT.Pf.S24_N7 P54 P1433

/-- The area moves by a density for almost every field of a slab sampler. -/
theorem pin_chaotic (K : ℝ) (T : ℝ≥0) (p : ℝ × ℝ) : ∀ᵐ k ∂pin K T p, Chaotic (chargedCylinder 2 k) := by
  let u : S16.SlabNoise → ℂ → ℝ := fun w z => slabPath K T (p, w) (Real.log ‖z‖) + -(2 * Real.log ‖z‖)
  have mlat : S16.slabNoiseLaw.map (fun w => w.2.2.2) = lateralLaw := by
    have h : MeasurePreserving (fun w : S16.SlabNoise => w.2.2.2) S16.slabNoiseLaw lateralLaw :=
      measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
    exact h.map_eq
  have mr : Measurable (restrictField (U := ⊤) deletedPlane) := Lib.N2_3R.measurable_restrictField le_top
  have m3 : Measurable fun w : S16.SlabNoise => w.2.2.2 := measurable_snd.snd.snd
  have l0 : MoT.Anc.LocGFF deletedPlane (S16.slabNoiseLaw.map fun w => restrictField deletedPlane w.2.2.2) := by
    have e : S16.slabNoiseLaw.map (fun w => restrictField deletedPlane w.2.2.2) = lateralLaw.map (restrictField deletedPlane) := by
      rw [← mlat, Measure.map_map mr m3]; rfl
    rw [e]; exact MoT.S08K.lat_loc
  have mu : ∀ z : ℂ, Measurable fun w => u w z := fun z => by
    have h : Measurable fun w : S16.SlabNoise => slabPath K T (p, w) (Real.log ‖z‖) :=
      (continuous_eval_const (Real.log ‖z‖)).measurable.comp ((measurable_slabPath K T).comp measurable_prodMk_left)
    exact h.add_const _
  have cu : ∀ w, ContinuousOn (u w) (points deletedPlane) := fun w =>
    ((slabPath K T (p, w)).continuous.comp_continuousOn continuousOn_lognorm).add (continuousOn_const.mul continuousOn_lognorm).neg
  have l1 := locGFF_add' (mr.comp m3).aemeasurable mu cu l0
  have g1 := P47.criticalGood_locGFF (reference_limits_of_local l22) l1
  have e2 : (fun w : S16.SlabNoise => restrictField deletedPlane w.2.2.2 + regular deletedPlane (u w)) =
      fun w => chargedCylinder 2 (slabMap K T (p, w)) := by
    funext w
    have c1 : LocallyIntegrableOn (fun z : ℂ => slabPath K T (p, w) (Real.log ‖z‖)) (points deletedPlane) :=
      loc_cont ((slabPath K T (p, w)).continuous.comp_continuousOn continuousOn_lognorm)
    have c2 : LocallyIntegrableOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) :=
      loc_cont (continuousOn_const.mul continuousOn_lognorm)
    unfold chargedCylinder slabMap P50.fieldOf S03F3.radFld
    have h1 := reg_neg c2
    have h2 := reg_add c1 (g := fun z : ℂ => -(2 * Real.log ‖z‖)) c2.neg
    change _ + regular deletedPlane (fun z : ℂ => slabPath K T (p, w) (Real.log ‖z‖) + -(2 * Real.log ‖z‖)) = _
    rw [h2, h1, sub_eq_add_neg, add_assoc]
  have mc : Measurable fun k : CylinderField => chargedCylinder 2 k := by
    have e : (fun k : CylinderField => chargedCylinder 2 k) = fun k => k + -regular deletedPlane fun z => 2 * Real.log ‖z‖ := by
      funext k; rw [chargedCylinder, sub_eq_add_neg]
    rw [e]; exact Lib.N25_2.measurable_add_fld _
  have g2 : ∀ᵐ k ∂(pin K T p).map (fun k => chargedCylinder 2 k), P47.CriticalGood k := by
    unfold pin
    rw [Measure.map_map mc (measurable_pinned K T p)]
    have g3 : ∀ᵐ k ∂S16.slabNoiseLaw.map (fun w => restrictField deletedPlane w.2.2.2 + regular deletedPlane (u w)),
        P47.CriticalGood k := g1
    rw [e2] at g3
    exact g3
  exact (ae_of_ae_map mc.aemeasurable g2).mono fun k hk => ⟨hk.1, hk.2.2⟩

theorem lat_dil (s : ℝ) : MeasurePreserving (S04L4.dil ⊤ s) lateralLaw lateralLaw := S04L4.mp_dil .cylinder s

/-- The lateral average of a moved path. -/
theorem lat_moved {G : CylinderField → ℝ≥0∞} (hG : Measurable G) (X : C(ℝ, ℝ)) (s m : ℝ) :
    lat G (shiftC s (X + ContinuousMap.const ℝ m)) =
      ∫⁻ Y, G (mulField (shift (P50.fieldOf X Y) m, (Real.exp s : ℂ))) ∂lateralLaw := by
  unfold lat
  have m1 : Measurable fun Y : PlaneField => G (P50.fieldOf (shiftC s (X + ContinuousMap.const ℝ m)) Y) :=
    hG.comp (P50.measurable_fieldOf.comp measurable_prodMk_left)
  rw [← (lat_dil s).lintegral_comp m1]
  refine lintegral_congr fun Y => congrArg G ?_
  have h := P50.translate_fieldOf (-s) (X + ContinuousMap.const ℝ m) Y
  rw [neg_neg] at h
  rw [← h, P50.fieldOf_add_const, P1433.translate_mul, neg_neg]

/-- The order of the integrals. -/
theorem order {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {F : (α × β) × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, (∫⁻ m : ℝ, (∫⁻ s : ℝ, F (a, (m, s)))) ∂μ.prod ν =
      ∫⁻ q : ℝ × ℝ, (∫⁻ a, (∫⁻ b, F ((a, b), q) ∂ν) ∂μ) := by
  have e1 : ∀ a, ∫⁻ m : ℝ, (∫⁻ s : ℝ, F (a, (m, s))) = ∫⁻ r : ℝ × ℝ, F (a, r) := fun a =>
    (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
  simp only [e1]
  refine (lintegral_prod F hF.aemeasurable).symm.trans ((lintegral_prod_symm F hF.aemeasurable).trans ?_)
  refine lintegral_congr fun q => ?_
  have m2 : Measurable fun r : α × β => F (r, q) := hF.comp measurable_prodMk_right
  exact lintegral_prod _ m2.aemeasurable

/-- The field with height m and position s. -/
def placed (h : CylinderField) (q : ℝ × ℝ) : CylinderField := mulField (shift h q.1, (Real.exp q.2 : ℂ))

theorem measurable_placed : Measurable fun p : CylinderField × (ℝ × ℝ) => placed p.1 p.2 := by
  have h1 : Measurable fun p : CylinderField × (ℝ × ℝ) => shift p.1 p.2.1 :=
    P1433.measurable_shift2 measurable_fst measurable_snd.fst
  have h2 : Measurable fun p : CylinderField × (ℝ × ℝ) => (Real.exp p.2.2 : ℂ) := by fun_prop
  exact measurable_mulField.comp (h1.prodMk h2)

theorem measurable_base : Measurable fun q : TwoSided × PlaneField => P50.fieldOf (P50.shapePath 0 q.1) q.2 :=
  P50.measurable_fieldOf.comp (((P50.measurable_shapePath 0).comp measurable_fst).prodMk measurable_snd)

theorem free_noise {G : CylinderField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ k, G k ∂free = ∫⁻ a, (∫⁻ m : ℝ, (∫⁻ s : ℝ, G (placed (P50.fieldOf (P50.shapePath 0 a.1) a.2) (m, s)))) ∂twoSided.prod lateralLaw := by
  have mF : Measurable fun q : (TwoSided × PlaneField) × (ℝ × ℝ) => G (placed (P50.fieldOf (P50.shapePath 0 q.1.1) q.1.2) q.2) :=
    hG.comp (measurable_placed.comp ((measurable_base.comp measurable_fst).prodMk measurable_snd))
  have mL := measurable_lat hG
  have mA : Measurable fun q : (ℝ × ℝ) × TwoSided => lat G (shiftC q.1.2 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1)) :=
    mL.comp measurable_pathArg
  refine Eq.trans ?_ (order twoSided lateralLaw mF).symm
  rw [free_int hG]
  unfold pathOn
  rw [lintegral_map mL measurable_pathArg, Measure.restrict_univ, lintegral_prod _ mA.aemeasurable]
  exact lintegral_congr fun q => lintegral_congr fun b => lat_moved hG _ _ _

/-- The free sampler on the shapes. -/
theorem free_shape {G : CylinderField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ k, G k ∂free = ∫⁻ ω, (∫⁻ m : ℝ, (∫⁻ s : ℝ, G (placed (cylinderShape 0 ω) (m, s)))) ∂shapeLaw := by
  have mF : Measurable fun q : (ShapeSample × ℝ) × ℝ => G (placed (cylinderShape 0 q.1.1) (q.1.2, q.2)) :=
    hG.comp (measurable_placed.comp (((CriticalFK.P44.measurable_cylinderShape_fixed 0).comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  have mI : Measurable fun ω : ShapeSample => ∫⁻ m : ℝ, (∫⁻ s : ℝ, G (placed (cylinderShape 0 ω) (m, s))) :=
    (mF.lintegral_prod_right').lintegral_prod_right'
  rw [free_noise hG, ← P50.mp_sampleOf.lintegral_comp mI]
  refine lintegral_congr_ae ((P50.shape_fieldOf_ae 0).mono fun q hq => ?_)
  refine lintegral_congr fun m => lintegral_congr fun s => ?_
  rw [hq]

/-- The free sampler: the rescaled critical field with Lebesgue height and Lebesgue scale. -/
theorem free_rescaled {G : CylinderField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ k, G k ∂free = ∫⁻ ω, (∫⁻ c : ℝ, (∫⁻ s : ℝ, G (rescaled (Real.exp s : ℂ) (ω, c)))) ∂shapeLaw := by
  rw [free_shape hG]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_add_right_eq_self _ (-Real.log (criticalTotal ω).toReal / 2)]
  refine lintegral_congr fun c => lintegral_congr fun s => congrArg G ?_
  have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  change _ = shift (mulField (shift (cylinderShape 0 ω) _, _)) c
  rw [← P1433.mul_shift _ _ hs, P1433.shift_shift, add_comm c]
  rfl

theorem free_finite : ∀ᵐ k ∂free, chaosOf k univ ≠ ∞ := by
  have mN : MeasurableSet {k : CylinderField | chaosOf k univ = ∞} := measurable_mass MeasurableSet.univ (measurableSet_singleton ∞)
  have mG : Measurable ({k : CylinderField | chaosOf k univ = ∞}.indicator (1 : CylinderField → ℝ≥0∞)) := measurable_one.indicator mN
  change free {k | ¬ chaosOf k univ ≠ ∞} = 0
  simp only [not_not]
  rw [← lintegral_indicator_one mN, free_rescaled mG]
  refine (lintegral_congr_ae (good_shape.mono fun ω hω => ?_)).trans lintegral_zero
  have h : ∀ c s : ℝ, {k : CylinderField | chaosOf k univ = ∞}.indicator (1 : CylinderField → ℝ≥0∞)
      (rescaled (Real.exp s : ℂ) (ω, c)) = 0 := fun c s => by
    have h1 := (good_rescaled hω (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s)) c).2.1
    exact indicator_of_notMem (s := {k : CylinderField | chaosOf k univ = ∞}) h1 _
  simp only [h, lintegral_zero]

/-- **The slab samplers have tame areas.** -/
theorem pin_tame {T : ℝ≥0} (hT : 0 < T) (K : ℝ) : ∀ᵐ q : ℝ × ℝ, q.1 < K → q.2 < K → ∀ᵐ k ∂pin K T q, Tame k :=
  (null hT free_finite K).mono fun q hq h1 h2 => (pin_chaotic K T q).and (hq h1 h2)

end CriticalFK.P1870
