import CriticalFK.P612InnerRotation
import CriticalFK.P723Scale
import CriticalFK.P513Action
import CriticalFK.P38RoundDisks
import CriticalFK.P626PlanDefs
import CriticalFK.S49Statements1
import MoT.S05M6
import MoT.S15O3A

/-! P723 (6): the loop law of a disk under multiplication by a constant, and the full event
of the rooted disk law transferred to the disk turned by a uniform angle. The
predicate is not assumed to be measurable. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open SupercriticalConformalCovariance
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

local instance : PolishSpace LoopCollection := collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

theorem mul_bijection {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    IsConformalBijection (fun z : ℂ => c * z) (P38.roundWindow r) (P38.roundWindow (‖c‖ * r)) := by
  have hp : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine ⟨(differentiable_id.const_mul c).differentiableOn, ?_, ?_, ?_⟩
  · intro z hz
    change c * z ∈ Metric.ball 0 (‖c‖ * r)
    change z ∈ Metric.ball 0 r at hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left hz hp
  · exact (mul_right_injective₀ hc).injOn
  · intro z hz
    change z ∈ Metric.ball 0 (‖c‖ * r) at hz
    refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc z⟩
    change c⁻¹ * z ∈ Metric.ball 0 r
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hp]
    exact hz

theorem mul_uniformization {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) :
    IsUniformization (mulS c hc) (onSphere (P38.roundWindow r))
      (onSphere (P38.roundWindow (‖c‖ * r))) := by
  have he : (fun x : Sph => atInfinity (fun z : ℂ => c * z) x) = mulS c hc := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact (mulS_pt (hc := hc) z).symm
  rw [← he]
  exact P38.sphereUniformization_of_plane (P38.isRegion_roundWindow hr) (mul_bijection hc r)

theorem nested_mul (hN : S43.NestedDisk) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsNestedCLE4In (S43.disk r) ν) :
    S43.IsNestedCLE4In (S43.disk (‖c‖ * r)) (ν.map (mapCollection (mulS c hc))) :=
  hN.2 _ _ (P38.roundWindow_boundedDisk hr)
    (P38.roundWindow_boundedDisk (mul_pos (norm_pos_iff.2 hc) hr)) _ (mul_uniformization hc hr) ν hν

theorem nest_spec (hN : S43.NestedDisk) : S43.IsNestedCLE4In (S43.disk 1) nestP :=
  Classical.epsilon_spec (hN.1 _ (P38.roundWindow_boundedDisk one_pos)).exists

theorem disk_law_mul (hN : S43.NestedDisk) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hcr : ‖c‖ * r = 1) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk r) ν) :
    MeasurePreserving (mapCollection (mulS c hc)) (ν : Measure LoopCollection) nest := by
  have h := nested_mul hN hc hr hν
  rw [hcr] at h
  exact ⟨(mapCollection_continuous _).measurable,
    congrArg (fun m : ProbabilityMeasure LoopCollection => (m : Measure LoopCollection))
      (P38.s43_disk_law_unique h (nest_spec hN))⟩

/-! ## Rotations by a random angle -/

def turnC (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem turnC_norm (θ : ℝ) : ‖turnC θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem turnC_ne (θ : ℝ) : turnC θ ≠ 0 := Complex.exp_ne_zero _
def turnL (θ : ℝ) : LoopCollection → LoopCollection := mapCollection (mulS (turnC θ) (turnC_ne θ))

def turnH (θ : ℝ) : P513.HomeoMap :=
  ⟨⟨mulS (turnC θ) (turnC_ne θ), (mulS (turnC θ) (turnC_ne θ)).continuous⟩,
    mulS (turnC θ) (turnC_ne θ), fun _ => rfl⟩

theorem turnH_eq (θ : ℝ) : P513.toHomeo (turnH θ) = mulS (turnC θ) (turnC_ne θ) :=
  Homeomorph.ext fun z => P513.toHomeo_apply (turnH θ) z

theorem turnH_meas : Measurable turnH := by
  refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun z => ?_)
  change Measurable fun θ : ℝ => mulS (turnC θ) (turnC_ne θ) z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe w =>
    have : (fun θ : ℝ => mulS (turnC θ) (turnC_ne θ) (pt w)) = fun θ => pt (turnC θ * w) :=
      funext fun θ => mulS_pt w
    change Measurable fun θ : ℝ => mulS (turnC θ) (turnC_ne θ) (pt w)
    rw [this]
    refine (OnePoint.continuous_coe.comp ?_).measurable
    unfold turnC
    fun_prop

theorem turnL_meas : Measurable fun p : ℝ × LoopCollection => turnL p.1 p.2 := by
  have h := P513.measurable_action.comp ((turnH_meas.comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : ℝ × LoopCollection → _)))
  simpa only [Function.comp_def, turnH_eq, turnL] using h

theorem turnBy_meas : Measurable fun p : ℝ × PField => turnBy 2 p.1 p.2 := by
  have h := S05M6.measurable_chg_family (Ω := ℝ) (U := pWin) (V := pWin)
    (F := fun θ u => turnC θ * u) 2 (fun θ => P612.rotation_conf (turnC_norm θ))
    (fun z _ => by unfold turnC; fun_prop)
  have hs : Measurable fun p : ℝ × PField => (p.2, p.1) :=
    measurable_snd.prodMk measurable_fst
  have h2 := h.comp hs
  simp only [Function.comp_def] at h2
  unfold turnBy
  exact h2

/-- All loops around 0 in the punctured disk. -/
def AllIn (P : PField → Loop → Prop) (h : PField) (Γ : LoopCollection) : Prop :=
  ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple → (occurrenceLoop i).trace ⊆ pt '' points pWin →
    S08.surroundsZero (occurrenceLoop i) → P h (occurrenceLoop i)

def RotOK (P : PField → Loop → Prop) : Prop := ∀ (c : ℂ) (hc : c ≠ 0), ‖c‖ = 1 →
  ∀ (h : PField) (L : Loop), L.IsSimple → L.trace ⊆ pt '' points pWin →
    P h (L.map (mulS c hc)) → P (chg 2 pWin (fun z => c * z) h) L

theorem allIn_turn {P : PField → Loop → Prop} (hP : RotOK P) {θ : ℝ} {h : PField}
    {Γ : LoopCollection} (H : AllIn P h (turnL θ Γ)) : AllIn P (turnBy 2 θ h) Γ := by
  intro i hs hsub h0
  obtain ⟨e, he⟩ := mapCollection_spec (mulS (turnC θ) (turnC_ne θ)) Γ
  have hh := H (e i)
  change ∀ (_ : (occurrenceLoop (e i)).IsSimple) (_ : (occurrenceLoop (e i)).trace ⊆ _)
    (_ : S08.surroundsZero (occurrenceLoop (e i))), P h (occurrenceLoop (e i)) at hh
  rw [he i] at hh
  refine hP _ (turnC_ne θ) (turnC_norm θ) h _ hs hsub (hh (mul_simple hs) ?_
    (mul_around hs (pole_of_sub hsub) h0))
  rw [← mul_points (turnC_norm θ) (turnC_ne θ)]
  exact mul_sub_iff.2 hsub

theorem turnL_law (hN : S43.NestedDisk) (θ : ℝ) : MeasurePreserving (turnL θ) nest nest :=
  disk_law_mul hN (turnC_ne θ) one_pos (by rw [turnC_norm, one_mul]) (nest_spec hN)

/-- Angle, field, loops: the loops are turned. -/
def turnMap (x : (ℝ × PField) × LoopCollection) : PField × LoopCollection :=
  (x.1.2, turnL x.1.1 x.2)

theorem turnMap_meas : Measurable turnMap := by
  have h1 : Measurable fun x : (ℝ × PField) × LoopCollection => x.1.2 :=
    measurable_snd.comp measurable_fst
  have h2 : Measurable fun x : (ℝ × PField) × LoopCollection => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h3 := turnL_meas.comp h2
  have h4 := h1.prodMk h3
  simp only [Function.comp_def] at h4
  unfold turnMap
  exact h4

theorem turnMap_section (hN : S43.NestedDisk) {N : Set (PField × LoopCollection)}
    (hN' : MeasurableSet N) (p : ℝ × PField) :
    nest (Prod.mk p ⁻¹' (turnMap ⁻¹' N)) = nest (Prod.mk p.2 ⁻¹' N) := by
  have h : Prod.mk p ⁻¹' (turnMap ⁻¹' N) = turnL p.1 ⁻¹' (Prod.mk p.2 ⁻¹' N) := by
    ext Γ; rfl
  rw [h]
  exact (turnL_law hN p.1).measure_preimage (measurable_prodMk_left hN').nullMeasurableSet

/-- The full event passes to independent turning; the null sets are controlled by Fubini. -/
theorem turned_ae (hN : S43.NestedDisk) {M : Measure PField} [SFinite M]
    {Q : PField → LoopCollection → Prop} (H : ∀ᵐ x ∂M.prod nest, Q x.1 x.2) :
    ∀ᵐ x ∂(angleLaw.prod M).prod nest, Q x.1.2 (turnL x.1.1 x.2) := by
  obtain ⟨N, hN1, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 H)
  refine measure_mono_null (t := turnMap ⁻¹' N) (fun x hx => hN1 hx) ?_
  rw [Measure.measure_prod_null (turnMap_meas hNm)]
  have h0 := (Measure.measure_prod_null hNm).1 hN0
  have h1 : ∀ᵐ p ∂angleLaw.prod M, nest (Prod.mk p.2 ⁻¹' N) = 0 :=
    Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [h1] with p hp
  exact (turnMap_section hN hNm p).trans hp

theorem map_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [SFinite μ] [SFinite ν] {f : X → Y} (hf : AEMeasurable f μ) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) ∧
      AEMeasurable (Prod.map f (id : Z → Z)) (μ.prod ν) := by
  have hm : AEMeasurable (Prod.map f (id : Z → Z)) (μ.prod ν) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  refine ⟨?_, hm⟩
  have he : Prod.map f (id : Z → Z) =ᵐ[μ.prod ν] Prod.map (hf.mk f) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq hf.ae_eq_mk] with p hp
    exact Prod.ext hp rfl
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr he,
    ← Measure.map_prod_map _ _ hf.measurable_mk measurable_id, Measure.map_id]

theorem spun_ae (hN : S43.NestedDisk) {P : PField → Loop → Prop} (hP : RotOK P)
    (H : DiskAE P) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x ∂(spunLaw 2 l).prod nest, AllIn P x.1 x.2 := by
  haveI := markedDisk_sfinite l
  haveI : SFinite (discLaw 2 l) := by unfold discLaw; infer_instance
  haveI : SFinite angleLaw := by unfold angleLaw; infer_instance
  obtain ⟨he, hm⟩ := map_left (μ := angleLaw.prod (discLaw 2 l)) (ν := nest)
    turnBy_meas.aemeasurable
  rw [spunLaw, he]
  haveI : Nonempty LoopCollection := nonempty_of_isProbabilityMeasure nest
  apply S15O3.ae_map_law hm
  filter_upwards [turned_ae hN (Q := AllIn P) (H l hl)] with x hx
  exact allIn_turn hP hx

end CriticalFK.P723
#print axioms CriticalFK.P723.spun_ae
