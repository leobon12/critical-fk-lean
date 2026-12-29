import CriticalFK.P1018Plan
import CriticalFK.P1063Field
import CriticalFK.P1063Walls
import CriticalFK.P200Removal
import CriticalFK.P204OffWall
import CriticalFK.P206Product

/-! The field on the punctured plane determines the whole field, almost
surely (points are removable). Hence the pair law of P1018 is the image of a
conditional product over the WHOLE auxiliary field, and its null sets can be
tested there. This is what makes one real lift available on both sides,
also for the inversion. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1065
open S10 P801 P1018

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace ChartField := chartField_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩

local instance leftLaw_probability (Q : ProbabilityMeasure WallSample) :
    IsProbabilityMeasure (leftLaw Q) :=
  inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))

local instance rightLaw_probability (Q : ProbabilityMeasure WallSample) (g : Generator) :
    IsProbabilityMeasure (rightLaw Q g) :=
  inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))

theorem condKernel_congr {ρ σ : Measure ChartSample} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ρ = σ) : ρ.condKernel = σ.condKernel := by
  subst h; rfl

theorem smallCarpet_zero : SmallCarpet ⊤ ({0} : Set ℂ) := by
  intro K _ _
  refine ⟨Real.pi, 2, Real.pi_pos, two_pos, 0, fun n _ => ?_⟩
  have hsub : {z : ℂ | ∃ w ∈ ({0} : Set ℂ) ∩ K, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ⊆
      Metric.ball 0 ((2 : ℝ) ^ (-(n : ℤ))) := by
    rintro z ⟨w, ⟨hw, _⟩, hz⟩
    rw [mem_singleton_iff.1 hw] at hz
    exact hz
  refine (measure_mono hsub).trans ?_
  rw [Complex.volume_ball]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have he : Real.rpow 2 (-(n : ℝ) * 2) = ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
    change (2 : ℝ) ^ (-(n : ℝ) * 2) = _
    rw [Real.rpow_mul (by norm_num), show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast]
    exact_mod_cast Real.rpow_natCast _ 2
  rw [he, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h2.le]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

/-- One integer shift relates two lifts on every test away from `0`. -/
theorem aligned_apply {h k : PlaneField} {j : ℤ} (hj : ChartAligned h k j) (φ : PlaneTest)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ points deletedPlane) :
    k φ = h φ + (j : ℝ) * commonPeriod * mass φ := by
  have e := congrArg (fun T : Fld deletedPlane => T (P209.testIn _ φ hs)) hj
  have hi : InteractingSLE.GFF.testIncl deletedPlane ⊤ (P209.testIn _ φ hs) = φ := by
    ext z
    rw [InteractingSLE.GFF.coe_testIncl le_top]
    rfl
  simp only [P38.fieldHeightEquiv_apply, Lib.N25_2.restrictField_eq le_top,
    InteractingSLE.GFF.restrictDist_apply, hi] at e
  exact e

/-- Every lift is regular: an almost sure property of the auxiliary field. -/
def Regular (J : AuxiliaryField) : Prop := ∀ k : PlaneField, IsRealLift J k → NegativeRegularity k

theorem eq_of_chart_eq {J J' : AuxiliaryField} (hJ : Regular J) (hJ' : Regular J')
    (he : chartPart J = chartPart J') : J = J' := by
  have h1 : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  have h2 : IsRealLift J' J'.rep := Lib.N21_2.reduce_rep commonPeriod_pos J'
  obtain ⟨j, hj⟩ := chart_aligned_of_lifts (u := chartPart J) (h := J.rep) (k := J'.rep) rfl he.symm
  have h3 : IsRealLift J (shift J.rep ((j : ℝ) * commonPeriod)) :=
    (Lib.N21_2.reduce_eq_iff.2 ⟨j, rfl⟩ : reduceField commonPeriod J.rep = _).symm.trans h1
  have h4 : shift J.rep ((j : ℝ) * commonPeriod) = J'.rep := by
    apply P200.U6_1c_removal_of ⊤ {0} isClosed_singleton smallCarpet_zero _ _ (hJ _ h3) (hJ' _ h2)
    intro φ hφ
    have hs : tsupport (φ : ℂ → ℝ) ⊆ points deletedPlane := by
      rw [Lib.N35_1.points_deletedPlane]
      exact fun z hz h0 => disjoint_left.1 hφ hz h0
    rw [Lib.N21_2.shift_apply, aligned_apply hj φ hs]
  rw [← h3, h4, h2]

theorem measurableEmbedding_of_injOn {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y} (hf : Measurable f)
    {T : Set X} (hT : MeasurableSet T) (hi : InjOn f T) :
    ∃ E : Y → X, Measurable E ∧ ∀ x ∈ T, E (f x) = x := by
  have : StandardBorelSpace T := hT.standardBorel
  have he : MeasurableEmbedding (fun x : T => f x) :=
    (hf.comp measurable_subtype_coe).measurableEmbedding (fun a b h => Subtype.ext (hi a.2 b.2 h))
  obtain ⟨E, hE, h⟩ := he.exists_measurable_extend measurable_subtype_coe (fun _ => inferInstance)
  exact ⟨E, hE, fun x hx => congrFun h ⟨x, hx⟩⟩

/-- A measurable recovery of the whole field from the punctured one. -/
theorem exists_full : ∃ E : ChartField → AuxiliaryField, Measurable E ∧
    ∀ᵐ J ∂auxiliaryLaw, E (chartPart J) = J := by
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 P202.ae_lift_regular)
  obtain ⟨E, hE, h⟩ := measurableEmbedding_of_injOn P1063.measurable_chartPart hTm.compl
    (fun x hx y hy hxy => eq_of_chart_eq (not_not.1 fun hp => hx (hT hp))
      (not_not.1 fun hp => hy (hT hp)) hxy)
  exact ⟨E, hE, (measure_eq_zero_iff_ae_notMem.1 hT0).mono h⟩

def full : ChartField → AuxiliaryField := Classical.choose exists_full
theorem measurable_full : Measurable full := (Classical.choose_spec exists_full).1
theorem full_chartPart : ∀ᵐ J ∂auxiliaryLaw, full (chartPart J) = J :=
  (Classical.choose_spec exists_full).2

theorem map_full : chartLaw.map full = auxiliaryLaw := by
  unfold chartLaw
  rw [Measure.map_map measurable_full P1063.measurable_chartPart,
    Measure.map_congr (f := full ∘ chartPart) (g := id) full_chartPart, Measure.map_id]

theorem chartPart_full : ∀ᵐ u ∂chartLaw, chartPart (full u) = u := by
  unfold chartLaw
  apply P202.ae_map_of P1063.measurable_chartPart
  filter_upwards [full_chartPart] with J hJ
  rw [hJ]

/-- The wall sample moved by a generator, with its field on the WHOLE plane. -/
def moveSample (g : Generator) (x : WallSample) : WallSample :=
  (full (chartTransport g x.1), mapSystem g.homeo x.2)

theorem measurable_moveSample (g : Generator) : Measurable (moveSample g) :=
  (measurable_full.comp ((P1063.measurable_chartTransport g).comp measurable_fst)).prodMk
    ((P1063.measurable_mapSystem g.homeo).comp measurable_snd)

def movedLaw (Q : Measure WallSample) (g : Generator) : Measure WallSample :=
  Q.map (moveSample g)

/-- The product of two disintegrations over the whole auxiliary field. -/
def fullPair (ρ σ : Measure WallSample) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    Measure (AuxiliaryField × (WallSystem × WallSystem)) :=
  auxiliaryLaw.compProd (ρ.condKernel.prod σ.condKernel)

def chartRead (x : WallSample) : ChartSample := (chartPart x.1, x.2)
theorem measurable_chartRead : Measurable chartRead :=
  (P1063.measurable_chartPart.comp measurable_fst).prodMk measurable_snd

theorem map_compProd_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} [SFinite μ] {f : A → B} (hf : Measurable f)
    (κ : Kernel B C) [IsSFiniteKernel κ] :
    (μ.compProd (κ.comap f hf)).map (fun x => (f x.1, x.2)) = (μ.map f).compProd κ := by
  have hm : Measurable (fun x : A × C => (f x.1, x.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- Reading the field in the punctured plane does not change the kernel. -/
theorem condKernel_chartRead (ρ : Measure WallSample) [IsProbabilityMeasure ρ]
    (hρ : ρ.map Prod.fst = auxiliaryLaw) [IsFiniteMeasure (ρ.map chartRead)] :
    (ρ.map chartRead).condKernel =ᵐ[chartLaw] ρ.condKernel.comap full measurable_full := by
  have h1 : ρ = auxiliaryLaw.compProd ρ.condKernel := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [show ρ.fst = auxiliaryLaw from hρ]
  have h2 : auxiliaryLaw.compProd ρ.condKernel = auxiliaryLaw.compProd
      ((ρ.condKernel.comap full measurable_full).comap chartPart P1063.measurable_chartPart) := by
    apply Measure.compProd_congr
    filter_upwards [full_chartPart] with J hJ
    rw [Kernel.comap_apply, Kernel.comap_apply, hJ]
  have h3 : ρ.map chartRead = chartLaw.compProd (ρ.condKernel.comap full measurable_full) := by
    conv_lhs => rw [h1, h2]
    exact map_compProd_comap P1063.measurable_chartPart _
  have : IsProbabilityMeasure chartLaw :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.map chartPart))
  have h4 : (ρ.map chartRead).fst = chartLaw := by rw [h3, Measure.fst_compProd]
  have h5 := eq_condKernel_of_measure_eq_compProd (ρ := ρ.map chartRead)
    (ρ.condKernel.comap full measurable_full) (by rw [h4]; exact h3)
  rw [h4] at h5
  filter_upwards [h5] with u hu using hu.symm

theorem movedLaw_fst (Q : Measure WallSample) (hQ : Q.map Prod.fst = auxiliaryLaw)
    (g : Generator) : (movedLaw Q g).map Prod.fst = auxiliaryLaw := by
  unfold movedLaw
  rw [Measure.map_map measurable_fst (measurable_moveSample g)]
  have : (Prod.fst ∘ moveSample g) = (full ∘ chartTransport g) ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_full.comp (P1063.measurable_chartTransport g))
    measurable_fst, hQ, ← Measure.map_map measurable_full (P1063.measurable_chartTransport g),
    P1063.map_chartTransport, map_full]

theorem movedLaw_chartRead (Q : ProbabilityMeasure WallSample)
    (hQ : (Q : Measure WallSample).map Prod.fst = auxiliaryLaw) (g : Generator) :
    (movedLaw Q g).map chartRead = rightLaw Q g := by
  unfold movedLaw rightLaw
  rw [Measure.map_map measurable_chartRead (measurable_moveSample g)]
  apply Measure.map_congr
  have h : ∀ᵐ J ∂auxiliaryLaw, chartPart (full (chartTransport g J)) = chartTransport g J := by
    have := chartPart_full
    rw [← P1063.map_chartTransport g] at this
    exact ae_of_ae_map (P1063.measurable_chartTransport g).aemeasurable this
  rw [← hQ] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with x hx
  exact Prod.ext hx rfl

/-- **Null sets of the pair law are tested over the whole field.** The
predicate is arbitrary. -/
theorem ae_pairLaw_of (Q : ProbabilityMeasure WallSample)
    (hQ : (Q : Measure WallSample).map Prod.fst = auxiliaryLaw) (g : Generator)
    [IsProbabilityMeasure (movedLaw Q g)]
    {A : AuxiliaryField × (WallSystem × WallSystem) → Prop}
    (h : ∀ᵐ y ∂fullPair (Q : Measure WallSample) (movedLaw Q g), A y) :
    ∀ᵐ x ∂pairLaw Q g, ∃ J, chartPart J = x.1 ∧ A (J, x.2) := by
  have : IsProbabilityMeasure ((Q : Measure WallSample).map chartRead) := inferInstance
  have : IsProbabilityMeasure ((movedLaw Q g).map chartRead) := inferInstance
  have h1 := condKernel_chartRead (Q : Measure WallSample) hQ
  have h2 := condKernel_chartRead (movedLaw Q g) (movedLaw_fst _ hQ g)
  have : IsProbabilityMeasure chartLaw :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.map chartPart))
  have he : pairLaw Q g = chartLaw.compProd
      (((Q : Measure WallSample).condKernel.prod (movedLaw Q g).condKernel).comap
        full measurable_full) := by
    unfold pairLaw
    apply Measure.compProd_congr
    have hr : (rightLaw Q g).condKernel = ((movedLaw Q g).map chartRead).condKernel :=
      condKernel_congr (movedLaw_chartRead Q hQ g).symm
    have hl : (leftLaw Q).condKernel = ((Q : Measure WallSample).map chartRead).condKernel := rfl
    filter_upwards [h1, h2] with u hu hv
    rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.prod_apply, hr, hv, hl, hu,
      Kernel.comap_apply, Kernel.comap_apply]
  have hc : auxiliaryLaw.compProd (((((Q : Measure WallSample).condKernel.prod
      (movedLaw Q g).condKernel).comap full measurable_full)).comap chartPart
        P1063.measurable_chartPart) = fullPair (Q : Measure WallSample) (movedLaw Q g) := by
    unfold fullPair
    apply Measure.compProd_congr
    filter_upwards [full_chartPart] with J hJ
    rw [Kernel.comap_apply, Kernel.comap_apply, hJ]
  rw [he]
  unfold chartLaw
  rw [← map_compProd_comap P1063.measurable_chartPart, hc]
  have : IsProbabilityMeasure (fullPair (Q : Measure WallSample) (movedLaw Q g)) :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.compProd _))
  apply P202.ae_map_of ((P1063.measurable_chartPart.comp measurable_fst).prodMk measurable_snd)
  filter_upwards [h] with y hy
  exact ⟨y.1, rfl, hy⟩

#print axioms ae_pairLaw_of

end CriticalFK.P1065
