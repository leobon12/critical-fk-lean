import CriticalFK.P1065Plan
import CriticalFK.P1187Records
import CriticalFK.P1187Value
import CriticalFK.P201Window
import CriticalFK.P206SideFullKernel

/-! P1209: scalar laws of one plane field on tests inside the two sides, for three
nested records: the wall alone, the other wall with the success event, and the
joint record. Clause (2) of the mean bounds: a contained other side has its height. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1209
open S10 P801 P1018 P1065 P1074

/-- Quadratic scaling of the variance, for tests inside a valid side. -/
theorem green_sq {W : S10.Wall} (hW : W.Valid) (s : Side) {A : Window} (hA : A ≤ sideWindow W s)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points (sideWindow W s)) (t : ℝ) :
    greenCov (points A) (t • φ : PlaneTest) (t • φ : PlaneTest) =
      t ^ 2 * greenCov (points A) φ φ := by
  have hc : ⇑(asTest (sideWindow W s) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφ
  have h := P1131.greenCov_smul (P206.side_admissible hW s) hA t (asTest (sideWindow W s) φ)
  have e : ⇑(t • asTest (sideWindow W s) φ) = ⇑(t • φ) := by
    funext z
    show t * asTest (sideWindow W s) φ z = t * φ z
    rw [hc]
  rwa [e, hc] at h

theorem green_nonneg {W : S10.Wall} (hW : W.Valid) (s : Side) {A : Window}
    (hA : A ≤ sideWindow W s) (φ : PlaneTest) (hφ : tsupport φ ⊆ points (sideWindow W s)) :
    0 ≤ greenCov (points A) φ φ := by
  have hc : ⇑(asTest (sideWindow W s) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφ
  have h := Lib.N26_1Fin.greenCov_nonneg (P206.side_admissible hW s) hA (asTest (sideWindow W s) φ)
  rwa [hc] at h

theorem measurable_inf {Ω : Type} {𝒜 : MeasurableSpace Ω} {O O' : Ω → Window}
    (h : Measurable O) (h' : Measurable O') : Measurable fun ω => O ω ⊓ O' ω :=
  P201.meas_inf.comp (h.prodMk h')

theorem measurable_le {Ω : Type} {𝒜 : MeasurableSpace Ω} {O O' : Ω → Window}
    (h : Measurable O) (h' : Measurable O') : MeasurableSet {ω | O ω ≤ O' ω} :=
  (h.prodMk h') Lib.N46_2Fin.meas_lew

theorem rec_success {Ω : Type} {𝒜 mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : Set Ω}
    {h g : Ω → PlaneField} {O : Ω → Window} (hr : FullRecordOn 𝒜 P ⊤ G h g O) :
    MeasurableSet[𝒜] G := hr.success

theorem rec_hm {Ω : Type} {𝒜 mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : Set Ω}
    {h g : Ω → PlaneField} {O : Ω → Window} (hr : FullRecordOn 𝒜 P ⊤ G h g O) :
    Measurable h := hr.hm

theorem measurable_green {Ω : Type} {𝒜 : MeasurableSpace Ω} {O : Ω → Window} (hO : Measurable O)
    (f : ℂ → ℝ) : Measurable fun ω => greenCov (points (O ω)) f f :=
  Lib.N21_2Fin.measurable_greenCov_open (fun ω => (O ω).isOpen)
    (fun _ hK => hO (Lib.N2_3.measurableSet_subset_window hK)) f f

/-- A smaller record, and a smaller event, keep the scalar law. -/
theorem scalar_mono {Ω : Type} {𝒜 ℬ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A B : Set Ω} {X m v : Ω → ℝ} (h : ScalarLawOn ℬ P B X m v) (hle : 𝒜 ≤ ℬ) (hAB : A ⊆ B) :
    ScalarLawOn 𝒜 P A X m v := fun E hE hEA t => h E (hle _ hE) (hEA.trans hAB) t

/-- One test of a full record on the whole plane, on an event where it lies in a valid side
which contains the open set of the record. -/
theorem scalar_of_record {Ω : Type} {ℬ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G C : Set Ω} {h g : Ω → PlaneField} {O : Ω → Window}
    (hr : FullRecordOn ℬ P ⊤ G h g O) (hCG : C ⊆ G) (φ : PlaneTest) {W : Ω → S10.Wall} {s : Side}
    {m q : Ω → ℝ}
    (hq : ∀ᵐ ω ∂P, ω ∈ C → (W ω).Valid ∧ O ω ≤ sideWindow (W ω) s ∧
      tsupport φ ⊆ points (sideWindow (W ω) s) ∧ g ω φ = m ω ∧
        greenCov (points (O ω)) φ φ = q ω) :
    ScalarLawOn ℬ P C (fun ω => h ω φ) m q := by
  intro E hE hEC t
  have e1 : ∀ T : PlaneField, T (t • φ) = t * T φ := fun T => by rw [map_smul]; rfl
  have h1 := hr.cond E hE (hEC.trans hCG) (t • φ)
  simp only [e1] at h1
  rw [h1]
  refine setIntegral_congr_ae (hr.le _ hE) ?_
  filter_upwards [hq] with ω hq hω
  obtain ⟨a, b, c, e, f⟩ := hq (hEC hω)
  rw [green_sq a s b φ c, e, f]

/-- `ScalarLawOn` on the sample space of an experiment. -/
def SLaw (d : Overlap) (P : Measure d.Ω) (𝒜 : MeasurableSpace d.Ω) (A : Set d.Ω)
    (X m v : d.Ω → ℝ) : Prop := @ScalarLawOn d.Ω 𝒜 d.mΩ P A X m v

section Basic
variable {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω} {g : d.Ω → PlaneField}
  {v : d.Ω → ℂ → ℝ}

theorem joint_le (hm : IsMeeting d P ℛ g v) : ℛ ≤ d.mΩ :=
  @FullRecordOn.le _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_hm (hm : IsMeeting d P ℛ g v) : Measurable[d.mΩ] d.K :=
  @FullRecordOn.hm _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_gm (hm : IsMeeting d P ℛ g v) : Measurable[ℛ] g :=
  @FullRecordOn.gm _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_success (hm : IsMeeting d P ℛ g v) : MeasurableSet[ℛ] d.G :=
  @FullRecordOn.success _ ℛ d.mΩ _ _ _ _ _ _ hm.full

/-- The base wall alone. -/
@[instance_reducible] def recU (d : Overlap) : MeasurableSpace d.Ω := MeasurableSpace.comap d.wall inferInstance

/-- The other wall and the success event. -/
@[instance_reducible] def recV (d : Overlap) : MeasurableSpace d.Ω :=
  MeasurableSpace.comap d.other inferInstance ⊔ MeasurableSpace.generateFrom {d.G}

theorem wall_meas (d : Overlap) : Measurable[recU d] d.wall := comap_measurable _

theorem other_meas (d : Overlap) : Measurable[recV d] d.other :=
  (comap_measurable d.other).mono le_sup_left le_rfl

theorem success_meas (d : Overlap) : MeasurableSet[recV d] d.G :=
  (le_sup_right : _ ≤ recV d) _ (MeasurableSpace.measurableSet_generateFrom rfl)

theorem recV_le {𝒜 : MeasurableSpace d.Ω} (h : Measurable[𝒜] d.other) (hG : MeasurableSet[𝒜] d.G) :
    recV d ≤ 𝒜 := by
  refine sup_le h.comap_le (MeasurableSpace.generateFrom_le ?_)
  rintro _ rfl
  exact hG

theorem recU_le_joint (hm : IsMeeting d P ℛ g v) : recU d ≤ ℛ :=
  (hm.isBase.measurable_wall.mono hm.base_le le_rfl).comap_le

theorem recV_le_joint (hm : IsMeeting d P ℛ g v) : recV d ≤ ℛ :=
  recV_le hm.measurable_other (joint_success hm)

theorem ae_wall_valid (hb : IsBase d P) : ∀ᵐ ω ∂P, (d.wall ω).Valid :=
  hb.valid.mono fun _ h => (h.1.1 _ h.2).1

theorem measurable_window {𝒜 : MeasurableSpace d.Ω} {W : d.Ω → S10.Wall} (h : Measurable[𝒜] W)
    (s : Side) : Measurable[𝒜] fun ω => sideWindow (W ω) s :=
  (P206.measurable_sideWindow s).comp h

theorem measurable_inter (hm : IsMeeting d P ℛ g v) : Measurable[ℛ] fun ω => d.U ω ⊓ d.V ω :=
  measurable_inf (measurable_window (hm.isBase.measurable_wall.mono hm.base_le le_rfl) d.side)
    (measurable_window hm.measurable_other d.oside)

theorem support_meas {𝒜 : MeasurableSpace d.Ω} {O : d.Ω → Window} (h : Measurable[𝒜] O)
    (φ : PlaneTest) : MeasurableSet[𝒜] {ω | tsupport φ ⊆ points (O ω)} :=
  h (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact)

/-- The field in the base side, given the base record. -/
theorem law_base (hb : IsBase d P) (φ : PlaneTest) :
    SLaw d P d.base {ω | tsupport φ ⊆ points (d.U ω)} (fun ω => d.K ω φ)
      (fun ω => (d.wall ω).datum d.side * mass φ) (fun ω => greenCov (points (d.U ω)) φ φ) := by
  have hf := hb.full_base
  have hr : FullRecordOn d.base P ⊤ univ d.K d.baseMean d.U :=
    ⟨hf.le, hf.hm, hf.gm, hf.om, MeasurableSet.univ, hf.sub.mono fun _ h _ => h,
      fun E hE _ φ => hf.cond E hE φ⟩
  refine scalar_of_record hr (subset_univ _) φ (W := d.wall) (s := d.side) ?_
  filter_upwards [ae_wall_valid hb, hb.mean] with ω h1 h2 hω
  exact ⟨h1, le_rfl, hω, (h2 φ hω).1, rfl⟩

/-- The field in the base side, given the base wall alone. -/
theorem law_U (hb : IsBase d P) (φ : PlaneTest) :
    SLaw d P (recU d) {ω | tsupport φ ⊆ points (d.U ω)} (fun ω => d.K ω φ)
      (fun ω => (d.wall ω).datum d.side * mass φ) (fun ω => greenCov (points (d.U ω)) φ φ) :=
  scalar_mono (law_base hb φ) hb.measurable_wall.comap_le subset_rfl

end Basic

section Conditioning
variable {d : Overlap} {P P₀ : Measure d.Ω} {B : Set d.Ω}

/-- Almost sure statements before and after conditioning. -/
theorem ae_cond {Ω : Type} {mΩ : MeasurableSpace Ω} {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {B : Set Ω} (hB : MeasurableSet B) {p : Ω → Prop} :
    (∀ᵐ ω ∂ProbabilityTheory.cond P₀ B, p ω) ↔ ∀ᵐ ω ∂P₀, ω ∈ B → p ω := by
  rw [ProbabilityTheory.cond,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top P₀ B)),
    ae_restrict_iff' hB]

/-- A scalar law after conditioning is a scalar law on the smaller event before it. -/
theorem scalar_uncond {Ω : Type} {𝒜 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {B : Set Ω} (hle : 𝒜 ≤ mΩ) (h0 : P₀ B ≠ 0)
    {A : Set Ω} {X m v : Ω → ℝ} (h : ScalarLawOn 𝒜 (ProbabilityTheory.cond P₀ B) A X m v) :
    ScalarLawOn 𝒜 P₀ (A ∩ B) X m v := by
  intro E hE hEA t
  have h1 := h E hE (hEA.trans inter_subset_left) t
  have e : (ProbabilityTheory.cond P₀ B).restrict E = (P₀ B)⁻¹ • P₀.restrict E := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hle _ hE),
      inter_eq_left.2 (hEA.trans inter_subset_right)]
  rw [e, integral_smul_measure, integral_smul_measure] at h1
  exact smul_right_injective ℂ (ENNReal.toReal_ne_zero.2
    ⟨ENNReal.inv_ne_zero.2 (measure_ne_top P₀ B), ENNReal.inv_ne_top.2 h0⟩) h1

/-- What is used of the other half: a law `P₀` before conditioning on an event `B` of the
base record; the other side is fresh given its own wall under `P₀`, not under `P`. -/
structure Before (d : Overlap) (P P₀ : Measure d.Ω) (B : Set d.Ω) : Prop where
  prob : IsProbabilityMeasure P₀
  event : MeasurableSet[d.base] B
  event' : MeasurableSet[d.mΩ] B
  pos : P₀ B ≠ 0
  eq : P = ProbabilityTheory.cond P₀ B
  lift : ∀ᵐ ω ∂P₀, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)
  mK' : Measurable[d.mΩ] d.K'
  valid : ∀ᵐ ω ∂P₀, ω ∈ d.G → (d.other ω).Valid
  own : ∀ φ : PlaneTest, SLaw d P₀ (recV d) (d.G ∩ {ω | tsupport φ ⊆ points (d.V ω)})
    (fun ω => d.K' ω φ) (fun ω => (d.other ω).datum d.oside * mass φ)
    (fun ω => greenCov (points (d.V ω)) φ φ)

theorem exists_before (hd : IsOverlap d P) : ∃ (P₀ : Measure d.Ω) (B : Set d.Ω),
    Before d P P₀ B := by
  obtain ⟨P₀, B, hP₀, mB, hPB, -, hl, 𝒪, g', -, ho, hf, -, hv, -⟩ := hd.other
  refine ⟨P₀, B, hP₀, mB, @FullRecord.le _ d.base d.mΩ _ _ _ _ _ hd.isBase.full_base _ mB, fun h0 => ?_, hPB, hl, rec_hm hf,
    hv.mono fun ω h hG => (h hG).1, fun φ => ?_⟩
  · have hP := hd.isBase.probability
    rw [hPB, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0] at hP
    exact hP.ne_zero _ rfl
  · refine scalar_mono (scalar_of_record hf inter_subset_left φ (W := d.other) (s := d.oside) ?_)
      (recV_le ho (rec_success hf)) subset_rfl
    filter_upwards [hv] with ω h hω
    exact ⟨(h hω.1).1, le_rfl, hω.2, (h hω.1).2 φ hω.2, rfl⟩

theorem Before.ae_iff (b : Before d P P₀ B) {p : d.Ω → Prop} :
    (∀ᵐ ω ∂P, p ω) ↔ ∀ᵐ ω ∂P₀, ω ∈ B → p ω := by
  have := b.prob
  rw [b.eq]; exact ae_cond b.event'

theorem Before.ae_mem (b : Before d P P₀ B) :
    ∀ᵐ ω ∂P, ω ∈ B := b.ae_iff.2 (ae_of_all _ fun _ h => h)

/-- Every almost sure statement before conditioning holds after it. -/
theorem Before.ae (b : Before d P P₀ B) {p : d.Ω → Prop}
    (h : ∀ᵐ ω ∂P₀, p ω) : ∀ᵐ ω ∂P, p ω := b.ae_iff.2 (h.mono fun _ h _ => h)

theorem Before.law (b : Before d P P₀ B)
    {𝒜 : MeasurableSpace d.Ω} (hle : 𝒜 ≤ d.mΩ) {A : Set d.Ω} {X m q : d.Ω → ℝ}
    (h : SLaw d P 𝒜 A X m q) : SLaw d P₀ 𝒜 (A ∩ B) X m q := by
  have := b.prob
  unfold SLaw at h ⊢
  rw [b.eq] at h
  exact scalar_uncond hle b.pos h

/-- The field in the other side, given the other wall alone, under the law `P₀` before
conditioning. This is not true under `P`. -/
theorem law_V (b : Before d P P₀ B) (φ : PlaneTest) :
    SLaw d P₀ (recV d) (d.G ∩ {ω | tsupport φ ⊆ points (d.V ω)}) (fun ω => d.K' ω φ)
      (fun ω => (d.other ω).datum d.oside * mass φ) (fun ω => greenCov (points (d.V ω)) φ φ) :=
  b.own φ

end Conditioning

section Main
variable {d : Overlap} {P P₀ : Measure d.Ω} {B : Set d.Ω} {ℛ : MeasurableSpace d.Ω}
  {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ}

/-- The field in the intersection, given the joint record. -/
theorem law_J (hm : IsMeeting d P ℛ g v) (φ : PlaneTest) :
    SLaw d P ℛ (d.G ∩ {ω | tsupport φ ⊆ points (d.U ω ⊓ d.V ω)}) (fun ω => d.K ω φ)
      (fun ω => g ω φ) (fun ω => greenCov (points (d.U ω ⊓ d.V ω)) φ φ) := by
  refine scalar_of_record hm.full inter_subset_left φ (W := d.other) (s := d.oside) ?_
  filter_upwards [hm.valid] with ω h hω
  exact ⟨h hω.1, inf_le_right, hω.2.trans fun _ k => k.2, rfl, rfl⟩

/-- The joint law of the lift which is normalized at the other wall. -/
theorem law_J' (hP : IsProbabilityMeasure P) (hm : IsMeeting d P ℛ g v) (φ : PlaneTest) :
    SLaw d P ℛ (d.G ∩ {ω | tsupport φ ⊆ points (d.U ω ⊓ d.V ω)})
      (fun ω => d.K ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun ω => g ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun ω => greenCov (points (d.U ω ⊓ d.V ω)) φ φ) := by
  have e := LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have h := @P1131.scalarLaw_shift _ ℛ d.mΩ P hP (joint_le hm) _ _ _ _ d.shifts
    (e.comp (joint_hm hm)) (e.comp ((joint_gm hm).mono (joint_le hm) le_rfl))
    ((measurable_green (measurable_inter hm) φ).mono (joint_le hm) le_rfl) hm.measurable_shifts
    (by
      filter_upwards [hm.valid] with ω h hω
      exact green_nonneg (h hω.1) d.oside inf_le_right φ (hω.2.trans fun _ k => k.2))
    (law_J hm φ) (-(commonPeriod * mass φ))
  unfold SLaw
  simpa only [mul_neg, ← sub_eq_add_neg, Function.comp_def] using h

theorem lift_test
    (hl : ∀ᵐ ω ∂P₀, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)) :
    ∀ᵐ ω ∂P₀, ∀ φ : PlaneTest,
    d.K ω φ - d.shifts ω * (commonPeriod * mass φ) = d.K' ω φ := by
  filter_upwards [hl] with ω h φ
  rw [h, Lib.N25_2Pin.shift_apply]
  show _ + _ * mass φ - _ = _
  ring

theorem shifts_real {𝒜 : MeasurableSpace d.Ω} (h : Measurable[𝒜] d.shifts) :
    Measurable[𝒜] fun ω => (d.shifts ω : ℝ) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h

theorem gap_eq (d : Overlap) (ω : d.Ω) : (d.wall ω).datum d.side + d.gap ω =
    (d.other ω).datum d.oside + d.shifts ω * commonPeriod := by
  rw [Overlap.gap]; ring

/-- **Clause (2).** On a contained other side the joint mean is its height. -/
theorem contained (hd : IsOverlap d P) (hm : IsMeeting d P ℛ g v) :
    ∀ᵐ ω ∂P, ω ∈ d.G → d.V ω ≤ d.U ω → ∀ z ∈ points (d.V ω),
      v ω z = (d.wall ω).datum d.side + d.gap ω := by
  have hP := hd.isBase.probability
  obtain ⟨P₀, B, b⟩ := exists_before hd
  have hP₀ := b.prob
  have hVm := measurable_window (other_meas d) d.oside
  have hle := recV_le_joint hm
  have hR := joint_le hm
  have key : ∀ φ : PlaneTest, ∀ᵐ ω ∂P, ω ∈ d.G → d.V ω ≤ d.U ω → tsupport φ ⊆ points (d.V ω) →
      g ω φ = ((d.wall ω).datum d.side + d.gap ω) * mass φ := by
    intro φ
    have e := LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
    set A : Set d.Ω := d.G ∩ {ω | tsupport φ ⊆ points (d.V ω)} with hA
    set C : Set d.Ω := A ∩ {ω | d.V ω ≤ d.U ω} with hC
    have mA : MeasurableSet[recV d] A := (success_meas d).inter (support_meas hVm φ)
    have mle : MeasurableSet[ℛ] {ω | d.V ω ≤ d.U ω} :=
      measurable_le (measurable_window hm.measurable_other d.oside)
        (measurable_window (hm.isBase.measurable_wall.mono hm.base_le le_rfl) d.side)
    have mC : MeasurableSet[ℛ] C := (hle _ mA).inter mle
    have hsC : C ⊆ d.G ∩ {ω | tsupport φ ⊆ points (d.U ω ⊓ d.V ω)} := fun ω h =>
      ⟨h.1.1, by
        rw [mem_ofPred, inf_eq_right.2 h.2]
        exact h.1.2⟩
    have l0 : SLaw d P ℛ C (fun ω => d.K ω φ - d.shifts ω * (commonPeriod * mass φ))
        (fun ω => g ω φ - d.shifts ω * (commonPeriod * mass φ))
        (fun ω => greenCov (points (d.V ω)) φ φ) := by
      intro E hE hEC t
      rw [law_J' hP hm φ E hE (hEC.trans hsC) t]
      refine setIntegral_congr_fun (hR _ hE) fun ω hω => ?_
      simp only
      rw [inf_eq_right.2 (hEC hω).2]
    have nm := (shifts_real hm.measurable_shifts).mul_const (commonPeriod * mass φ)
    have mB : MeasurableSet[ℛ] B := hm.base_le _ b.event
    have h := @P1129.Gap2_of d.Ω (recV d) ℛ d.mΩ P₀ hP₀ hle hR A (C ∩ B) (fun ω => d.K' ω φ)
      (fun ω => d.K ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun ω => (d.other ω).datum d.oside * mass φ)
      (fun ω => g ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun ω => greenCov (points (d.V ω)) φ φ) mA (mC.inter mB)
      (fun _ h => h.1.1) (e.comp b.mK')
      ((e.comp (joint_hm hm)).sub (nm.mono hR le_rfl))
      (((P202.measurable_datum d.oside).comp (other_meas d)).mul_const _)
      ((e.comp (joint_gm hm)).sub nm) (measurable_green hVm φ) ?_ (law_V b φ)
      (b.law hR l0)
      ((lift_test b.lift).mono fun ω h _ => (h φ).symm)
    · refine b.ae_iff.2 ?_
      filter_upwards [h] with ω h hB h1 h2 h3
      have := h ⟨⟨⟨h1, h3⟩, h2⟩, hB⟩
      rw [gap_eq]
      linear_combination -this
    · filter_upwards [b.valid] with ω h hω
      exact green_nonneg (h hω.1) d.oside le_rfl φ hω.2
  filter_upwards [hm.mean, ae_all_iff.2 fun i => ae_all_iff.2 fun n => key (probe ⊤ i n)]
    with ω h1 h2 hG hVU
  obtain ⟨a, b⟩ := h1 hG
  rw [inf_eq_right.2 hVU] at a b
  exact harmonic_eq_of_probes le_top a b fun i n hs => h2 i n hG hVU hs

end Main
end CriticalFK.P1209
