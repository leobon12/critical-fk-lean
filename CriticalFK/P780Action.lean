import CriticalFK.P513Action
import CriticalFK.P793Cut
import CriticalFK.S49Statements1
import CriticalFK.P38CollectionAction
import CriticalFK.P38NearIdentity

/-! P780: multiplication by a sampled number acts measurably on loops, and the law of the
whole-plane collection with a counted loop around 0 is invariant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P780
open S49 ST3

/-- Multiplication by `a` on the sphere; the identity for `a = 0`. -/
def dil (a : ℂ) : ST3.Sphere ≃ₜ ST3.Sphere :=
  if h : a ≠ 0 then P38.affineSphere a 0 h else Homeomorph.refl _

theorem dil_pt {a : ℂ} (h : a ≠ 0) (z : ℂ) : dil a (pt z) = pt (a * z) := by
  rw [dil, dite_eq_left h]
  change P38.affineSphere a 0 h (OnePoint.some z) = _
  rw [P38.affineSphere_some, add_zero]; rfl

theorem dil_pole (a : ℂ) : dil a pole = pole := by
  unfold dil
  split_ifs
  · exact P38.affineSphere_infty _ _ _
  · rfl

theorem dil_zero (a : ℂ) : dil a (pt 0) = pt 0 := by
  by_cases h : a ≠ 0
  · rw [dil_pt h, mul_zero]
  · rw [dil, dite_eq_right h]; rfl

theorem back_pole (a : ℂ) : (dil a).symm pole = pole := by
  rw [Homeomorph.symm_apply_eq, dil_pole]
theorem back_zero (a : ℂ) : (dil a).symm (pt 0) = pt 0 := by
  rw [Homeomorph.symm_apply_eq, dil_zero]
theorem back_pt {a : ℂ} (h : a ≠ 0) (z : ℂ) : (dil a).symm (pt z) = pt (a⁻¹ * z) := by
  rw [Homeomorph.symm_apply_eq, dil_pt h, mul_inv_cancel_left₀ h]

/-- The inverse of `dil a` as a point of the space of homeomorphisms. -/
def back (a : ℂ) : P513.HomeoMap :=
  ⟨⟨(dil a).symm, (dil a).symm.continuous⟩, (dil a).symm, fun _ => rfl⟩

theorem toHomeo_back (a : ℂ) : P513.toHomeo (back a) = (dil a).symm :=
  Homeomorph.ext fun z => P513.toHomeo_apply (back a) z

theorem measurable_back : Measurable back := by
  refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun z => ?_)
  change Measurable fun a => (dil a).symm z
  induction z using OnePoint.rec with
  | infty =>
    have e : (fun a => (dil a).symm (OnePoint.infty : ST3.Sphere)) = fun _ => pole :=
      funext back_pole
    rw [e]; exact measurable_const
  | coe z =>
    have e : (fun a => (dil a).symm (z : ST3.Sphere)) = fun a => if a ≠ 0 then pt (a⁻¹ * z) else pt z := by
      funext a
      split_ifs with h
      · exact back_pt h z
      · rw [dil, dite_eq_right h]; rfl
    rw [e]
    refine Measurable.ite (measurableSet_singleton (0 : ℂ)).compl ?_ measurable_const
    exact OnePoint.continuous_coe.measurable.comp (measurable_inv.mul_const z)

/-- The transported collection, jointly measurable. -/
theorem measurable_loops : Measurable fun p : ℂ × LoopCollection => mapCollection (dil p.1).symm p.2 := by
  have h := P513.measurable_action.comp
    ((measurable_back.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : ℂ × LoopCollection → _)))
  simpa only [Function.comp_def, toHomeo_back] using h

theorem loop_dist {f g : ST3.Sphere ≃ₜ ST3.Sphere} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, dist (f x) (g x) ≤ δ) (L : Loop) : dist (L.map f) (L.map g) ≤ δ := by
  have he : L.map g = (L.map f).map (f.symm.trans g) := by
    rw [← P38.loop_map_trans]
    congr 1
    ext x; simp
  rw [he]
  exact P38.loop_map_dist_le _ hδ (fun x => by simpa using h (f.symm x)) _

theorem continuous_loopAction (L : Loop) :
    Continuous fun f : P513.HomeoMap => L.map (P513.toHomeo f) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε / 2, half_pos hε, fun g hg => ?_⟩
  refine (loop_dist (half_pos hε).le (fun x => ?_) L).trans_lt (half_lt_self hε)
  rw [P513.toHomeo_apply, P513.toHomeo_apply]
  exact (ContinuousMap.dist_apply_le_dist x).trans (le_of_lt hg)

theorem measurable_loopMap (f : ST3.Sphere ≃ₜ ST3.Sphere) : Measurable fun L : Loop => L.map f := by
  have h : Continuous fun L : Loop => L.map f :=
    (P12.Curve.map_uniformContinuous (X := LoopCircle) f).continuous
  exact h.measurable

local instance : PolishSpace Loop := loop_polish

theorem measurable_loop : Measurable fun p : ℂ × Loop => p.2.map (dil p.1).symm := by
  have h := (measurable_uncurry_of_continuous_of_measurable
    (u := fun (f : P513.HomeoMap) (L : Loop) => L.map (P513.toHomeo f)) continuous_loopAction
    fun f => measurable_loopMap _).comp
    ((measurable_back.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : ℂ × Loop → _)))
  simpa only [Function.comp_def, Function.uncurry, toHomeo_back] using h

/-- Collections with a counted loop around 0. -/
def countedLaw : Measure (LoopCollection × Loop) :=
  S49.whole ⊗ₘ P612.countKernel P613.measurable_counting_around

instance : SFinite countedLaw := by unfold countedLaw; infer_instance

theorem counted_lintegral {g : LoopCollection × Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂countedLaw = ∫⁻ Γ, ∫⁻ L, g (Γ, L) ∂counting S49.around Γ ∂S49.whole :=
  Measure.lintegral_compProd hg

theorem counting_lintegral (Γ : LoopCollection) {g : Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ L, g L ∂counting S49.around Γ =
      ∑' i : Occurrence Γ, {L | S08.surroundsZero L}.indicator g (occurrenceLoop i) := by
  have hm : MeasurableSet {L : Loop | S08.surroundsZero L} := P170.measurableSet_surrounds
  change ∫⁻ L, g L ∂(S08.loopCounting Γ).restrict {L | S08.surroundsZero L} = _
  rw [← lintegral_indicator hm, P170.count_sum (hg.indicator hm)]

theorem surrounds_map {f : ST3.Sphere ≃ₜ ST3.Sphere} (hp : f pole = pole) (h0 : f (pt 0) = pt 0)
    (L : Loop) : S08.surroundsZero (L.map f) ↔ S08.surroundsZero L := by
  change pt 0 ∈ loopInterior (L.map f) ↔ pt 0 ∈ loopInterior L
  rw [P170.inner_map hp, ← f.injective.mem_set_image (s := loopInterior L), h0]

theorem counted_invariant {f : ST3.Sphere ≃ₜ ST3.Sphere} (hp : f pole = pole) (h0 : f (pt 0) = pt 0)
    (hw : S49.whole.map (mapCollection f) = S49.whole)
    {g : LoopCollection × Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (mapCollection f p.1, p.2.map f) ∂countedLaw = ∫⁻ p, g p ∂countedLaw := by
  have mc := (mapCollection_continuous f).measurable
  have ml := measurable_loopMap f
  have hc : Measurable fun p : LoopCollection × Loop => g (mapCollection f p.1, p.2.map f) :=
    hg.comp ((mc.comp measurable_fst).prodMk (ml.comp measurable_snd))
  rw [counted_lintegral hg, counted_lintegral hc]
  conv_rhs => rw [← hw]
  have hm : Measurable fun Γ : LoopCollection => ∫⁻ L, g (Γ, L) ∂counting S49.around Γ :=
    hg.lintegral_kernel_prod_right' (κ := P612.countKernel P613.measurable_counting_around)
  rw [lintegral_map hm mc]
  refine lintegral_congr fun Γ => ?_
  have g1 : Measurable fun L : Loop => g (mapCollection f Γ, L) := hg.comp measurable_prodMk_left
  have g2 : Measurable fun L : Loop => g (mapCollection f Γ, L.map f) := g1.comp ml
  rw [counting_lintegral _ g1, counting_lintegral _ g2]
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [he i]
  by_cases h : S08.surroundsZero (occurrenceLoop i)
  · rw [indicator_of_mem (show _ ∈ {L | S08.surroundsZero L} from h),
      indicator_of_mem (show _ ∈ {L | S08.surroundsZero L} from (surrounds_map hp h0 _).2 h)]
  · rw [indicator_of_notMem (show _ ∉ {L | S08.surroundsZero L} from h),
      indicator_of_notMem (show _ ∉ {L | S08.surroundsZero L} from fun k => h ((surrounds_map hp h0 _).1 k))]

/-- Every affine map preserves the law of the whole-plane collection. -/
theorem whole_affine (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) (a b : ℂ) (ha : a ≠ 0) :
    S49.whole.map (mapCollection (P38.affineSphere a b ha)) = S49.whole := by
  have h := hM wholeP hN.2.1 a b 0 1 (by simpa using ha) (P38.affineSphere a b ha) (fun w _ => by
    rw [P38.affineSphere_some]; simp)
  exact congrArg (fun P : ProbabilityMeasure LoopCollection => (P : Measure LoopCollection)) h

theorem whole_back (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) (a : ℂ) :
    S49.whole.map (mapCollection (dil a).symm) = S49.whole := by
  by_cases h : a ≠ 0
  · have e : (dil a).symm = P38.affineSphere a⁻¹ 0 (inv_ne_zero h) := by
      ext z
      induction z using OnePoint.rec with
      | infty => exact (back_pole a).trans (P38.affineSphere_infty _ _ _).symm
      | coe z =>
        refine (back_pt h z).trans ?_
        rw [P38.affineSphere_some, add_zero]; rfl
    rw [e]; exact whole_affine hM hN _ _ _
  · have e : (dil a).symm = Homeomorph.refl _ := by rw [dil, dite_eq_right h]; rfl
    have e2 : mapCollection (Homeomorph.refl ST3.Sphere) = id := funext P38.mapCollection_refl
    rw [e, e2, Measure.map_id]

end CriticalFK.P780
